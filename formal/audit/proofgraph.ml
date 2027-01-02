(* Load only in a separate Rocq process, after kernel checking the .vo files.
   Record constants used by the type and the body separately. Reading a
   Qed proof requires Rocq's opaque accessor, not textual tactic names. *)
module S = Set.Make(String)
let inductive_name m name =
  Names.ModPath.to_string (Names.MutInd.modpath m) ^ "." ^ Names.Id.to_string name

let packet m i = (Environ.lookup_mind m (Global.env ())).Declarations.mind_packets.(i)
let refs ?(body=false) c =
  let result = ref S.empty in
  let rec walk t =
    (match Constr.kind t with
     | Constr.Const (id,_) -> result := S.add (Names.Constant.to_string id) !result
     | Constr.Ind ((m,i),_) ->
         result := S.add (inductive_name m (packet m i).Declarations.mind_typename) !result
     | Constr.Construct (((m,i),j),_) ->
         result := S.add (inductive_name m (packet m i).Declarations.mind_consnames.(j-1)) !result
     | Constr.Case (ci,_,_,_,_,_,_) ->
         let m,i=ci.Constr.ci_ind in
         result := S.add (inductive_name m (packet m i).Declarations.mind_typename) !result
     | Constr.Proj (pr,_,_) ->
         let m,i=Names.Projection.inductive pr in
         result := S.add (inductive_name m (packet m i).Declarations.mind_typename) !result
     | _ -> ());
    match Constr.kind t with
    | Constr.LetIn (_,v,_,rest) when body ->
         (* A dead pose/let is not a proof dependency. Avoid substituting
            potentially enormous reflected constants just to find uses. *)
         if not (Vars.noccurn 1 rest) then walk v;
         walk rest
    | Constr.Lambda (_,_,rest) when body -> walk rest
    | Constr.Cast (v,_,_) when body -> walk v
    | _ -> Constr.iter walk t
  in walk c; String.concat "," (S.elements !result)

let clean s = String.map (function '\t' | '\n' | '\r' -> ' ' | c -> c) s
let show env t = clean (Pp.string_of_ppcmds (Printer.pr_lconstr_env env (Evd.from_env env) t))
let is_prop env t =
  match Constr.kind (Retyping.get_type_of_constr env t) with
  | Constr.Sort s -> Sorts.is_prop s || Sorts.is_sprop s
  | _ -> false

let rec statement env t =
  match Constr.kind t with
  | Constr.LetIn (_,v,_,body) -> statement env (Vars.subst1 v body)
  | Constr.Prod (name,ty,body) ->
      let open Context.Rel.Declaration in
      let ps,params,conclusion=statement (Environ.push_rel (LocalAssum (name,ty)) env) body in
      if is_prop env ty then show env ty::ps,params,conclusion
      else
        let id=match Context.binder_name name with
          | Names.Name.Name id -> Names.Id.to_string id
          | Names.Name.Anonymous -> "_" in
        ps,(id ^ " : " ^ show env ty)::params,conclusion
  | _ -> [],[],show env t

(* Traverse branches with their real dependent contexts, including
   fixpoints, lambda abstractions and the contexts of case alternatives. *)
let children env visit t =
  let evd = Evd.from_env env in
  let n = ref 0 in
  EConstr.iter_with_full_binders env evd EConstr.push_rel
    (fun local t -> incr n; visit !n local (EConstr.to_constr evd t))
    env (EConstr.of_constr t)

let ident name = match Context.binder_name name with
  | Names.Name.Name id -> Names.Id.to_string id
  | Names.Name.Anonymous -> "_"

let role env ty =
  if is_prop env ty then "premise" else
  match Constr.kind_nocast ty with
  | Constr.Prod _ -> "function"
  | Constr.Sort s when Sorts.is_prop s || Sorts.is_sprop s -> "proposition"
  | Constr.Sort _ -> "sort"
  | _ -> "input"

let visibility alternatives i =
  let implicit (_,args) = match List.nth_opt args i with
    | Some arg -> Impargs.is_status_implicit arg
    | None -> false in
  if not (List.exists implicit alternatives) then "explicit"
  else if List.for_all implicit alternatives then "implicit" else "mixed"

(* Binder paths distinguish inner conditions from assumptions of the
   caller. A product nested in a hypothesis is part of its contract,
   not another unconditional obligation. *)
let binders out key env imps side term =
  let rec walk env context path pos t =
    match Constr.kind t with
    | Constr.LetIn (_,v,_,body) when context="outer" ->
        walk env context path pos (Vars.subst1 v body)
    | Constr.Prod (name,ty,rest) ->
        let path' = path ^ "." ^ string_of_int (pos+1) in
        let kind = role env ty in
        let mode = if context="outer" then visibility imps pos else "nested" in
        Printf.fprintf out "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n"
          key side context path' kind mode (ident name) (show env ty) (refs ty);
        walk env "domain" (path'^"/arg") 0 ty;
        let open Context.Rel.Declaration in
        walk (Environ.push_rel (LocalAssum (name,ty)) env) context path (pos+1) rest
    | _ ->
        let area = if context="outer" then "conclusion" else context in
        children env (fun i e -> walk e area
            (path ^ "/" ^ string_of_int i) 0) t
  in walk env (if side="type" then "outer" else "definition") "" 0 term

let free env t =
  let result = ref S.empty in
  let rec walk depth arg =
    match Constr.kind arg with
    | Constr.Rel i when i>depth ->
      let j=i-depth in
      let decl=Environ.lookup_rel j env in
      let id=match Context.Rel.Declaration.get_name decl with
        | Names.Name.Name n -> Names.Id.to_string n
        | Names.Name.Anonymous -> "_" in
      let label=string_of_int (Environ.nb_rel env - j + 1) ^ "=" ^ id in
      result := S.add label !result
    | _ -> Constr.iter_with_binders succ walk depth arg
  in walk 0 t; String.concat "," (S.elements !result)

(* Record one occurrence per application. A premise position greater
   than the supplied arity is an unapplied binder, not a discharged goal.
   Local terms may be induction hypotheses, equalities from a case split,
   or incoming assumptions. Never equate a local variable with an axiom. *)
let applications out forms owner env term =
  let record local path id args =
    let target = Names.Constant.to_string id in
    match Hashtbl.find_opt forms target with
    | None -> ()
    | Some slots ->
        List.iter (fun (i,kind) ->
          let form,actual,variables,deps =
            if i>=Array.length args then "pending","","","" else
            let arg=args.(i) in
            let form=match Constr.kind_nocast arg with
              | Constr.Rel _ -> "local"
              | Constr.Const _ -> "constant"
              | _ when Vars.closed0 arg -> "closed"
              | _ -> "dependent" in
            form,show local arg,free local arg,refs arg in
          Printf.fprintf out "%s\t%s\t%s\t%d\t%d\t%s\t%s\t%s\t%s\t%s\n"
            owner path target (Array.length args) (i+1) kind form actual variables deps)
          slots
  in
  let rec walk env path t =
    match Constr.kind t with
    | Constr.Const (c,_) -> record env path c [||]
    | Constr.App (hd,args) ->
        (match Constr.kind hd with
         | Constr.Const (c,_) -> record env path c args
         | _ -> walk env (path^"/0") hd);
        Array.iteri (fun i -> walk env (path ^ "/" ^ string_of_int (i+1))) args
    | _ -> children env (fun i local -> walk local (path ^ "/" ^ string_of_int i)) t
  in walk env "body" term

let slots env ty =
  let rec walk e i t =
    match Constr.kind t with
    | Constr.LetIn (_,v,_,body) -> walk e i (Vars.subst1 v body)
    | Constr.Prod (name,a,b) ->
        let open Context.Rel.Declaration in
        let rest=walk (Environ.push_rel (LocalAssum (name,a)) e) (i+1) b in
        (match role e a with
         | ("function" | "proposition" | "premise") as k -> (i,k)::rest
         | _ -> rest)
    | _ -> []
  in walk env 0 ty

let rec predicate t = match Constr.kind t with
  | Constr.Sort s -> Sorts.is_prop s || Sorts.is_sprop s
  | Constr.Prod (_,_,rest) | Constr.LetIn (_,_,_,rest) -> predicate rest
  | _ -> false

(* Only term shape determines this class. Neither the declaration name
   nor its use as a parameter is evidence of a production contract. *)
let rec abbreviation ty body =
  match Constr.kind ty,Constr.kind body with
  | Constr.Prod (_,_,rest),Constr.Lambda (_,_,inner) -> abbreviation rest inner
  | Constr.Sort _,Constr.Prod _ -> Some "function"
  | Constr.Sort _,(Constr.Const _ | Constr.App _ | Constr.Ind _) -> Some "alias"
  | _ -> None

let collect ~opaque_access =
  let modules = In_channel.with_open_text "modules.txt" In_channel.input_lines |> S.of_list in
  let env=Global.env () in
  let forms=Hashtbl.create 4096 in
  let project id = S.mem (List.hd (String.split_on_char '.' (Names.Constant.to_string id))) modules in
  Environ.fold_constants (fun id decl () ->
    if project id && is_prop env decl.Declarations.const_type then
      Hashtbl.add forms (Names.Constant.to_string id) (slots env decl.Declarations.const_type)) env ();
  Out_channel.with_open_text "binders.tsv" (fun params_out ->
  Out_channel.with_open_text "applications.tsv" (fun calls_out ->
  Out_channel.with_open_text "contracts.tsv" (fun contracts ->
  Out_channel.with_open_text "constants.tsv" (fun out ->
    (* A record can hide a proof obligation or a reader behind a
       single argument. Inspect constructor telescopes, not only projections. *)
    Environ.fold_inductives (fun m block () ->
      if S.mem (List.hd (String.split_on_char '.' (Names.MutInd.to_string m))) modules then
        Array.iteri (fun i item ->
          let key=inductive_name m item.Declarations.mind_typename in
          let emit name kind ty imps =
            binders params_out name env imps "type" ty;
            Printf.fprintf out "%s\tfalse\t%s\t%s\t\t%s\t\t\t\n"
              name kind (refs ty) (show env ty) in
          emit key "inductive" item.Declarations.mind_user_arity
            (Impargs.implicits_of_global (Names.GlobRef.IndRef (m,i)));
          Array.iteri (fun j ty ->
            let name=inductive_name m item.Declarations.mind_consnames.(j) in
            Printf.fprintf contracts "%s\tconstructor\t%s\t%s\n" name key (show env ty);
            emit name "constructor" ty
              (Impargs.implicits_of_global (Names.GlobRef.ConstructRef ((m,i),j+1))))
            item.Declarations.mind_user_lc)
          block.Declarations.mind_packets) env ();
    Environ.fold_constants (fun id decl () ->
      let name = Names.Constant.to_string id in
      if project id then (
        let ty=decl.Declarations.const_type in
        let prop=is_prop env ty in
        let ps,params,conclusion=if prop then statement env ty else [],[],"" in
        let imps=Impargs.implicits_of_global (Names.GlobRef.ConstRef id) in
        binders params_out name env imps "type" ty;
        let status,body=match Global.body_of_constant_body opaque_access decl with
          | None -> "missing",""
          | Some (term,_,_) ->
              let contract kind =
                 Printf.fprintf contracts "%s\t%s\t\t%s\n" name kind (show env term);
                 binders params_out name env [] kind term in
              (if predicate ty then contract "predicate"
               else Option.iter contract (abbreviation ty term));

              if prop then applications calls_out forms name env term;
              "body",refs ~body:true term in
        Printf.fprintf out "%s\t%b\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n" name prop status
          (refs ty) body (if prop then show env ty else "")
          (String.concat "\031" ps) conclusion (String.concat "\031" params)
      )) env ()))))

let () =
  let open Vernacextend in
  static_vernac_extend ~plugin:(Some "proofgraph") ~command:"GuidanceProofGraph"
    ~classifier:(fun ~atts:_ _ -> classify_as_query) ~ignore_kw:false ?entry:None
    [TyML (false,TyTerminal ("GuidanceProofGraph",TyNil),
       (fun ?loc:_ ~atts () ->
         Attributes.unsupported_attributes atts;
         Vernactypes.vtopaqueaccess collect),None)]
