open BatPervasives
open Syntax

include Log.Make(struct let name = "srk.skolemizedTransition" end)

module Make
    (C : sig
       type t
       val context : t context
     end)
    (Var : sig
       type t
       val show : t -> string
       val typ : t -> typ_fo
       val symbol_of : t -> symbol
       val is_global : t -> bool
       val compare : t -> t -> int
     end)
    (T : sig
       type t
       type var = Var.t
       val construct : C.t formula -> (var * C.t term) list -> t
       val guard : t -> C.t formula
       val mem_transform : var -> t -> bool
       val get_transform : var -> t -> (C.t, typ_fo) expr
       val defines : t -> var list
       val uses : t -> var list
       val zero : t
       val one : t
       val exists : (Var.t -> bool) -> t -> t
       val domain : (C.t Iteration.exp_op) ref
     end)
= struct
  
  module VarMap = BatMap.Make(Var)
  module VarSet = BatSet.Make(Var)

  module IntPair = struct
    type t = int * int [@@deriving ord]
    let equal (x,y) (x',y') = (x=x' && y=y')
    let hash = Hashtbl.hash
  end
  module CallTable = BatHashtbl.Make(IntPair)
  module CallSet = BatSet.Make(IntPair)

  let srk = C.context

  (* Canonical name for the ith version of a variable *)
  let (var_i_symbol, _get_var_i) =
    let module HT = BatHashtbl.Make(Int) in
    let var_i = HT.create 991 in
    (Memo.memo (fun (v, i) ->
         let sym = 
           if i = 0 then Var.symbol_of v
           else
             mk_symbol srk
               ~name:(Var.show v ^ string_of_int i)
               (Var.typ v :> typ)
         in
         HT.add var_i (int_of_symbol sym) (v, i) ;
         sym),
     (fun s -> HT.find_opt var_i (int_of_symbol s)))
  let ith_copy i v = mk_const srk (var_i_symbol (v, i))

  (* Signature for an abstract formula *)
  module type Formula = sig
    type context
    type t

    val mk_context : C.t Syntax.context -> context
    val of_concrete : context -> C.t formula -> t
    val to_concrete : context -> t -> C.t formula
    val mk_and : context -> t list -> t
    val mk_or : context -> t list -> t
    val star : context -> t -> (symbol * symbol) list -> C.t formula
    val check : context -> t -> [ `Sat | `Unsat | `Unknown ]
  end

  (* Default formula implementation *)
  module ConcreteFormula : Formula = struct
    type context = C.t Syntax.context
    type t = C.t formula
    
    let mk_context srk = srk
    let of_concrete _ f = f
    let to_concrete _ f = f
    let mk_and srk l = mk_and srk l
    let mk_or srk l = mk_or srk l
    let star srk f symbols =
      let symbol_set =
        List.fold_left
          (fun set (pre, post) ->
            set |> Symbol.Set.add pre |> Symbol.Set.add post)
          Symbol.Set.empty
          symbols
      in
      let exists sym = Symbol.Set.mem sym symbol_set in
      (* Filter out symbols with same pre/post value *)
      let symbols = List.filter (fun (l, u) -> l <> u) symbols in
      logf ~level:`warn "Approximating transitive closure:@.  @[<v 0>%a@]" (Formula.pp srk) f;
      let tf = TransitionFormula.make ~exists f symbols in
      let closure = Iteration.closure !(T.domain) (Iteration.Solver.make srk tf) in
      logf ~level:`warn "Approx TC:@.  @[<v 0>%a@]" (Formula.pp srk) closure;
      closure
    let check = Smt.is_sat
  end

  (* Assumption literal implementation *)
  module AssumptionLiteralFormula : Formula = struct
    module A = BatDynArray

    type t = {
        (* the assumption literal associated with this formula *)
        b : symbol;
        (* an explicit formula (smaller than whole clause database) *)
        f : C.t formula;
        (* the immediate child clauses (if applicable) *)
        children : t list
      }

    type context = { srk: C.t Syntax.context ;
                     solver: C.t Iteration.Solver.t ;
                     bs: symbol A.t }

    let mk_context srk =
      let tru = TransitionFormula.identity srk [] in
      { srk; solver = Iteration.Solver.make srk tru; bs = A.make 100 }

    let add_clause ctxt f =
      let b = mk_symbol ctxt.srk ~name:"b" `TyBool in
      let imp = mk_if ctxt.srk (mk_const ctxt.srk b) f in
      Iteration.Solver.add ctxt.solver [imp] ;
      A.add ctxt.bs b ;
      b

    let of_concrete ctxt f =
      let b = add_clause ctxt f in
      {b; f; children = []}

    let to_concrete _ {f;_} = f

    let split_list ctxt l = 
      List.fold_left (fun (bs,fs) {b;f;_} ->
          ((mk_const ctxt.srk b)::bs,f::fs))
        ([], [])
        l

    let mk_and ctxt l =
      let (bs, fs) = split_list ctxt l in
      let f = mk_and ctxt.srk fs in
      let b = mk_and ctxt.srk bs |> add_clause ctxt in
      {b; f; children = l}

    let mk_or ctxt l =
      let (bs, fs) = split_list ctxt l in
      let f = mk_or ctxt.srk fs in
      let b = mk_or ctxt.srk bs |> add_clause ctxt in
      {b; f; children = l}

    let generate_assumptions ctxt clause =
      (* Figure out which clauses could possibly be entailed. *)
      let module HT = BatHashtbl.Make(Int) in
      let possibly_entailed = HT.create 991 in
      let rec add_clauses clause =
        let i = int_of_symbol clause.b in
        if HT.mem possibly_entailed i then ()
        else
          let () = HT.add possibly_entailed i () in
          List.iter add_clauses clause.children
      in
      add_clauses clause;
      (* For all clauses that could not possibly be entailed, add
         their negation as an assumption literal. *)
      A.fold_left (fun acc b ->
          if HT.mem possibly_entailed (int_of_symbol b) then acc
          else (mk_not ctxt.srk (mk_const ctxt.srk b)) :: acc)
        [mk_const ctxt.srk clause.b]
        ctxt.bs

    let star ctxt clause symbols =
      let symbol_set =
        List.fold_left
          (fun set (pre, post) ->
            set |> Symbol.Set.add pre |> Symbol.Set.add post)
          Symbol.Set.empty
          symbols
      in
      let exists sym = Symbol.Set.mem sym symbol_set in
      (* Filter out symbols with same pre/post value *)
      let symbols = List.filter (fun (l, u) -> l <> u) symbols in

      (* Add the assumption literals for this formula and set the
         correct symbols. *)
      let bs = generate_assumptions ctxt clause in
      let solver = Iteration.Solver.with_added_assumptions ctxt.solver bs in
      let solver = Iteration.Solver.with_symbols solver ~exists symbols in

      (* Compute the closure *)
      logf ~level:`warn
        "Approximating transitive closure of %s:%d:@.  @[<v 0>%a@]"
        (show_symbol ctxt.srk clause.b) (int_of_symbol clause.b)
        (Formula.pp srk) (Iteration.Solver.get_formula ctxt.solver);
      let closure = Iteration.closure !(T.domain) solver in
      logf ~level:`warn "Approx TC:@.  @[<v 0>%a@]" (Formula.pp srk) closure;
      closure

    let check ctxt clause =
      let bs = generate_assumptions ctxt clause in
      Iteration.Solver.check ~assumptions:bs ctxt.solver
  end

  (* module F = ConcreteFormula *)
  module F = AssumptionLiteralFormula

  type edge_weight =
    | Transition of T.t
    | Call of int * int

  type query =
    { weight    : int -> int -> edge_weight;
      length    : Pathexpr.nested Pathexpr.t -> int VarMap.t;
      length_to : int -> int VarMap.t;
      table     : (F.t * (int * int) VarMap.t) Pathexpr.Table.t;
      summaries : T.t CallTable.t;
      query     : WeightedGraph.RecGraph.query;
      ctxt      : F.context }

  let mk_query ~weight rg v =
    let query = WeightedGraph.RecGraph.mk_query rg v in
    (* Compute the `length` of a path expression. This is simply
       the number of times that each variable is defined in the
       expression *)
    let length_algebra =
      let union f = VarMap.union (fun _ a b -> Some (f a b)) in
      function
      | `Edge (u, v) ->
         begin match weight u v with
         | Transition tr ->
            List.fold_left (fun m v ->
                if not (VarMap.mem v m) then VarMap.add v 0 m
                else m)
              (List.fold_left (fun m v -> VarMap.add v 1 m)
                 VarMap.empty
                 (T.defines tr))
              (T.uses tr)
         | Call _ -> assert false
         end
      | `Mul (l1, l2) -> union (+) l1 l2
      | `Add (l1, l2) -> union Stdlib.Int.max l1 l2
      | `Star l -> VarMap.map (fun d -> if d = 0 then 0 else 1) l
      | `Segment l ->
         VarMap.filter_map (fun v d ->
             if Var.is_global v then
               if d = 0 then Some 0 else Some 1
             else None) l
      | `One | `Zero -> VarMap.empty
    in
    let module LengthAbstractWeight = struct
        type weight = int VarMap.t
        type abstract_weight = VarSet.t

        let abstract map = VarMap.keys map |> VarSet.of_enum
        let concretize set = VarSet.fold (fun v -> VarMap.add v 1) set VarMap.empty
        let equal = VarSet.equal
        let widen = VarSet.union
      end
    in
    let length_query =
      WeightedGraph.RecGraph.summarize_iterative query
        length_algebra
        ~delay:0
        (module LengthAbstractWeight)
    in
    { weight; query; ctxt = F.mk_context srk;
      length = WeightedGraph.RecGraph.expr_weight length_query;
      length_to = WeightedGraph.RecGraph.path_weight length_query;
      summaries = CallTable.create 991;
      table = Pathexpr.Table.create 991; }

  let of_tr vars tr =
    let subst =
      VarMap.fold (fun var (l, _) ->
          Symbol.Map.add (Var.symbol_of var) (ith_copy l var))
        vars
        Symbol.Map.empty
    in
    let fresh_skolem =
      Memo.memo (fun sym ->
          let name = show_symbol srk sym in
          let typ = typ_symbol srk sym in
          mk_const srk (mk_symbol srk ~name typ))
    in
    let sigma s =
      match Symbol.Map.find_opt s subst with
      | Some t -> t
      | None -> fresh_skolem s
    in
    let post_defs =
      VarMap.fold (fun var (l, u) post_defs ->
          (* We need to include a set expression if this variable is
             transformed, or otherwise if l and u are different (to
             make sure that x_l = x_u) *)
          if T.mem_transform var tr then
            (mk_eq srk (ith_copy u var)
               (substitute_const srk sigma (T.get_transform var tr))
            )::post_defs
          else if l <> u then
            (mk_eq srk (ith_copy u var) (ith_copy l var))::post_defs
          else post_defs)
        vars
        []
    in
    mk_and srk ((substitute_const srk sigma (T.guard tr))::post_defs)
    |> rewrite srk ~up:(SrkSimplify.simplify_terms_rewriter srk % Nonlinear.simplify_terms_rewriter srk)
  
  let to_tr vars phi =
    let (transform, subst) =
      VarMap.fold (fun v (l, u) (transform, subst) ->
          ((if l = u then transform else (v, (ith_copy u v))::transform),
           Symbol.Map.add (var_i_symbol (v, l)) (mk_const srk (Var.symbol_of v)) subst))
        vars
        ([], Symbol.Map.empty)
    in
    T.construct (substitute_map srk subst phi) transform

  let rec f q pe vars =
    if Pathexpr.Table.mem q.table pe then
      let (phi, vars') = Pathexpr.Table.find q.table pe in
      (* Check if the variables disgree in any place. It's alright if
         some variable appears in one but not the other --- that means
         it's irrelevant to the transition. *)
      let disagreements =
        VarMap.merge (fun _ lu lu' ->
            match lu, lu' with
            | Some (l, u), Some (l', u') ->
               if l = l' && u = u' then None
               else Some ((l, u), (l', u'))
            | _ -> None)
          vars vars'
      in
      if VarMap.is_empty disagreements then phi
      else
        let _ = logf ~level:`warn "Irreducible program flow" in
        F.to_concrete q.ctxt phi |> to_tr vars' |> of_tr vars |> F.of_concrete q.ctxt
    else
      let res =
        match Pathexpr.destruct pe with
        | `Edge (u, v) ->
           begin match q.weight u v with
           | Transition tr -> tr
           | Call (en,ex) -> CallTable.find q.summaries (en,ex)
           end
           |> of_tr vars |> F.of_concrete q.ctxt
        | `Mul (left, right) ->
           let left_vars =
             VarMap.merge (fun _ lu d ->
                 match lu, d with
                 | Some (l, _), Some d -> Some (l, l+d)
                 | _ -> None)
               vars (q.length left)
           in
           let right_vars =
             VarMap.merge (fun _ lu d ->
                 match lu, d with
                 | Some (l, u), Some d -> Some (l+d, u)
                 | Some (l, u), None -> Some (l, u)
                 | _ -> None)
               vars (q.length left)
           in
           F.mk_and q.ctxt [f q left left_vars ; f q right right_vars]
        | `Add (left, right) ->
           F.mk_or q.ctxt [f q left vars ; f q right vars]
        | `Star pe' ->
           let len = q.length pe' in
           let (vars', prepost, subst) =
             VarMap.fold (fun v (l, u) (vars', prepost, subst) ->
                 logf ~level:`warn "%s: (%d, %d)" (Var.show v) l u ;
                 let d = VarMap.find_default 0 v len in
                 let (l', u') = if d = 0 then (l, u) else (l+1, l+1+d) in
                 (VarMap.add v (l', u') vars',
                  ((var_i_symbol (v, l')), (var_i_symbol (v, u'))) :: prepost,
                  Symbol.Map.add (var_i_symbol (v, l')) (ith_copy l v) subst
                  |> Symbol.Map.add (var_i_symbol (v, u')) (ith_copy u v))
               )
               vars
               (VarMap.empty, [], Symbol.Map.empty)
           in
           let phi = f q pe' vars' in
           let fresh_skolem =
             Memo.memo (fun sym ->
                 let name = show_symbol srk sym in
                 let typ = typ_symbol srk sym in
                 mk_const srk (mk_symbol srk ~name typ))
           in
           let sigma s =
             match Symbol.Map.find_opt s subst with
             | Some t -> t
             | None -> fresh_skolem s
           in
           Log.time "stf:star" (fun () -> 
               F.star q.ctxt phi prepost
               |> substitute_const srk sigma
               |> F.of_concrete q.ctxt) ()
        | `Segment pe' ->
           let vars' =
             VarMap.merge (fun _ lu d ->
                 match lu, d with
                 | Some (l, u), _ -> Some (l, u)
                 | None, Some d -> Some (0, d)
                 | _ -> assert false)
               vars
               (q.length pe')
           in
           (* We can just return the formula as-is. Non-global
              variables are implicitly left out by `length'. *)
           f q pe' vars'
        | `One ->
           VarMap.fold (fun var (l, u) lst ->
               if l <> u then
                 (mk_eq srk (ith_copy l var) (ith_copy u var)
                  |> F.of_concrete q.ctxt)::lst
               else lst)
             vars []
           |> F.mk_and q.ctxt
        | `Zero -> F.of_concrete q.ctxt (mk_false srk)
      in
      Pathexpr.Table.add q.table pe (res, vars) ;
      res

  let src =
    let algebra = function
      | `Edge (s, _) -> Some s
      | `Star s | `Segment s
        | `Mul (s, _) | `Add (s, _) -> s
      | `One | `Zero -> None
    in
    let table = Pathexpr.mk_table () in
    Pathexpr.eval_nested ~table ~algebra

  (* Guess which variables to use (this is always correct on
     reducible flow graphs!) *)
  let guess_vars q pe =
    let pre = match src pe with
      | Some s -> q.length_to s
      | None -> VarMap.empty
    in
    VarMap.merge (fun _ l d ->
        let l = Option.value ~default:0 l in
        let d = Option.value ~default:0 d in
        Some (l, l + d))
      pre (q.length pe)

  let transition q pe =
    match Pathexpr.destruct pe with
    | `Zero -> T.zero
    | `One -> T.one
    | _ ->
       let vars = guess_vars q pe in
       f q pe vars
       |> F.to_concrete q.ctxt
       |> to_tr vars

  let summarize_iterative
        ~weight rg v
        ?(delay=1)
        (module A : WeightedGraph.AbstractWeight with type weight = T.t) =
    let query = mk_query ~weight rg v in
    (* Machinery copied over from weightedGraph.ml. *)
    let module RG = WeightedGraph.RecGraph in
    let changed = ref CallSet.empty in
    let set_summary call weight =
      changed := CallSet.add call !changed;
      CallTable.replace query.summaries call weight
    in
    let summarize call =
      let pe = RG.call_pathexpr query.query call
               |> Pathexpr.promote in
      if not (CallSet.is_empty !changed) then
        Pathexpr.Table.forget query.table (fun u v ->
            match query.weight u v with
            | Transition _ -> true
            | Call (en,ex) ->
               not (CallSet.mem (en,ex) !changed)) ;
      changed := CallSet.empty ;
      transition query pe
      |> T.exists Var.is_global
    in
    let callgraph = RG.mk_callgraph query.query in
    let abstract_summaries = CallTable.create 991 in
    (* stabilize summaries within a WTO component, and add to unstable
       all calls whose summary (may have) changed as a result. *)
    let rec fix = function
      | `Vertex call ->
         summarize call
         |> set_summary call
      | `Loop loop ->
         let header = RG.CallGraphLoop.header loop in
         let rec fix_component delay =
           let old_abs_weight = CallTable.find abstract_summaries header in
           let (new_abs_weight, new_weight) =
             let new_weight = summarize header in
             let new_abs_weight = A.abstract new_weight in
             if delay > 0 then
               (new_abs_weight, new_weight)
             else
               let new_abs_weight = A.widen old_abs_weight new_abs_weight in
               let new_weight = A.concretize new_abs_weight in
               (new_abs_weight, new_weight)
           in
           CallTable.replace abstract_summaries header new_abs_weight;
           set_summary header new_weight;
           List.iter fix (RG.CallGraphLoop.children loop);
           if not (A.equal old_abs_weight new_abs_weight)
           then fix_component (delay - 1)
         in
         fix_component delay
    in
    let abstract_zero = A.abstract T.zero in
    callgraph
    |> RG.CallGraph.iter_vertex (fun call ->
           set_summary call T.zero;
           CallTable.add abstract_summaries call abstract_zero);
    List.iter fix (RG.CallGraphLoop.loop_nest callgraph);
    query

  let path_weight query tgt =
    WeightedGraph.RecGraph.pathexpr query.query tgt
    |> transition query

  let check_reachability query tgt =
    let pe = WeightedGraph.RecGraph.pathexpr query.query tgt in
    match Pathexpr.destruct pe with
    | `Zero -> `Unsat
    | `One -> `Sat
    | _ ->
       guess_vars query pe
       |> f query pe
       |> F.check query.ctxt

  let call_weight query call =
    WeightedGraph.RecGraph.call_pathexpr query.query call
    |> Pathexpr.promote
    |> transition query

  let omega_path_weight query omega_algebra =
    let omega_table = Pathexpr.OmegaTable.create 991 in
    let paths = WeightedGraph.RecGraph.omega_pathexpr query.query in
    let rec f_omega oe =
      if Pathexpr.OmegaTable.mem omega_table oe then
        Pathexpr.OmegaTable.find omega_table oe
      else
        let res =
          begin match Pathexpr.destruct_omega oe with
          | `Omega pe -> `Omega (transition query pe)
          | `Mul (pe, oe') -> `Mul (transition query pe, f_omega oe')
          | `Add (oe1, oe2) -> `Add (f_omega oe1, f_omega oe2)
          end |> omega_algebra
        in
        Pathexpr.OmegaTable.add omega_table oe res ;
        res
    in
    f_omega paths

end
