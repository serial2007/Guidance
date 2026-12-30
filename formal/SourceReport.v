(* Executable observations for comparing the closed reader with a native
   QTextDocument. This file supplies no premises to SourceDisplay. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex SourceMarkup SourceBlocks SourceLayers
  ScopeNative Scopes ScopeBoundaries SourceEffects SourceDisplay RawSource ContainerProgram
  ContainerRepairProgram.
Open Scope md_scope.

Definition Entry := (Site*list Run*Row)%type.
Definition siteOf e := fst (fst (e:Entry)).
Definition rns e := snd (fst (e:Entry)).
Definition error e := match role (snd (e:Entry)) with ErrorRow=>true | _=>false end.
Definition fenced e := match role (snd (e:Entry)) with Code=>true | _=>false end.
Definition isHead e := match siteOf e with Outer (Heading _) _ _=>negb (error e)| _=>false end.
Definition isRule e := match siteOf e with Outer Rule _ _=>true | _=>false end.
Definition hasParent p e :=
 match siteOf e with Outer _ _ path=>andb (negb (error e)) (any p path) | _=>false end.
Definition isTask e := match siteOf e with Outer (Task _) _ _=>negb (error e)| _=>false end.
Definition header e :=
 match siteOf e with Field true 0 0 _=>true | _=>false end.
Fixpoint gridSlots es :=
 match es with
 | []=>0
 | e::tail=>(match siteOf e with Field _ _ 0 _=>1 | Outer (TableFault a) _ _=>length a | _=>0 end)
             +gridSlots tail end.
Fixpoint count {A} (p:A->bool) xs :=
 match xs with []=>0 | x::rest=>if p x then S (count p rest) else count p rest end.
Definition hasKind (kind:Text) es :=
 any (fun e=>andb (negb (orb (fenced e) (orb (error e) (andb (isHead e) (same kind "strong")))))
    (any (fun r=>orb (textEffect kind r)
      (match object r with CodeRun _=>andb (negb (fenced e)) (same kind "code") | _=>false end))
     (rns e))) es.
Fixpoint codeLines es :=
 match es with
 | []=>0 | e::tail=>let n:=codeLines tail in
   if fenced e then S (breaks (flat_map content (rns e))+n) else n end.
Definition summary es :=
 count error es::count header es::gridSlots es::codeLines es::
 count isHead es::count isRule es::map (fun b=>if b:bool then 1 else 0)
   (any (hasParent (Nat.eqb 0)) es::any (hasParent (Nat.ltb 0)) es::any isTask es::
    map (fun x=>hasKind (rawASCII x) es)
      ("strong"::"em"::"del"::"u"::"code"::"ruby"::"sup"::"sub"::[])).
Definition targetText (s:Text) :=
 let value:=trim s in
 match value with
 | 60::rest=>prefixWhile (fun c=>negb (Nat.eqb 62 c)) rest
 | _=>prefixWhile (fun c=>negb (white c)) value end.
Definition linkTarget (f:Style) : list Text :=
 match f with
 | Hyperlink _ url=>[4::targetText url]
 | HtmlFace _ face attrs _=>if same face "a" then [4::getName "href" attrs] else []
 | _=>[] end.
Definition details r :=
 match object r with
 | Equation mode tex=>[(if mode then 2 else 1)::tex]
 | Picture path _ _=>[3::targetText path]
 | _=>[] end ++ flat_map linkTarget (marks r).
Definition perUnit (bits:nat) r :=
 flat_map (fun c=>if Nat.eqb c LF then [] else [bits]) (content r).
Definition flagsAt e language :=
 flat_map (fun r=>perUnit
   (fst (resolvedStyle (error e) (isHead e) (fenced e) language r)) r) (rns e).
Fixpoint diagnostics (entries:list Entry) lang :=
 match entries with
 | []=>[]
 | e::tail=>
   let next:=match role (snd e) with Opening=>original (snd e)
     | Code=>match siteOf e with Outer (Fenced Code) _ _=>lang | _=>[] end
     | _=>[] end in
   (6::flat_map content (rns e)) :: (7::flagsAt e next) ::
   (if error e then [5::original (snd e)] else flat_map details (rns e)) ++ diagnostics tail next
 end.
Definition signature (s:Text) :=
 let ps:=documentParts (decideRows horizontal beginScope (physical s)) in
 let result:=resolved ps (masks (parseUnits (map partUnit ps))) in
 summary result::diagnostics result [].
