(* Load only in a separate Rocq process, after kernel checking the .vo files.
   Record constants used by the type and the body separately. Reading a
   Qed proof requires Rocq's opaque accessor, not textual tactic names. *)
module S = Set.Make(String)
let refs c =
  let result = ref S.empty in
  let rec walk t =
    (match Constr.kind t with
     | Constr.Const (id,_) -> result := S.add (Names.Constant.to_string id) !result
     | _ -> ());
    Constr.iter walk t
  in walk c; String.concat "," (S.elements !result)

let clean s = String.map (function '\t' | '\n' | '\r' -> ' ' | c -> c) s
let show env t = clean (Pp.string_of_ppcmds (Printer.pr_lconstr_env env (Evd.from_env env) t))
let is_prop env t =
  match Constr.kind (Retyping.get_type_of_constr env t) with
  | Constr.Sort s -> Sorts.is_prop s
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

let collect ~opaque_access =
  let modules = In_channel.with_open_text "modules.txt" In_channel.input_lines |> S.of_list in
  let env=Global.env () in
  Out_channel.with_open_text "constants.tsv" (fun out ->
    Environ.fold_constants (fun id decl () ->
      let name = Names.Constant.to_string id in
      if S.mem (List.hd (String.split_on_char '.' name)) modules then (
        let ty=decl.Declarations.const_type in
        let prop=is_prop env ty in
        let ps,params,conclusion=if prop then statement env ty else [],[],"" in
        let status,body=match Global.body_of_constant_body opaque_access decl with
          | None -> "missing",""
          | Some (term,_,_) -> "body",refs term in
        Printf.fprintf out "%s\t%b\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n" name prop status
          (refs ty) body (if prop then show env ty else "")
          (String.concat "\031" ps) conclusion (String.concat "\031" params)
      )) env ())

let () =
  let open Vernacextend in
  static_vernac_extend ~plugin:(Some "proofgraph") ~command:"GuidanceProofGraph"
    ~classifier:(fun ~atts:_ _ -> classify_as_query) ~ignore_kw:false ?entry:None
    [TyML (false,TyTerminal ("GuidanceProofGraph",TyNil),
       (fun ?loc:_ ~atts () ->
         Attributes.unsupported_attributes atts;
         Vernactypes.vtopaqueaccess collect),None)]
