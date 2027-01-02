(* Compare the actual cold, connected-scope decision, not the existence
   of a tokenization of the output. Preserve the ordered occurrences
   of diagnostics: repairing an old one is allowed, introducing a new
   site or changing its protected payload is not a body edit. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor NativeEdit Operations Rank Balance
 Restriction Damage Selection ScopeBoundaries.
Require ContainerProgram ContainerRepairProgram RawSource SourceLayers SourceDisplay
 Scopes SourceReport FencedCommand.
Definition Fault:=(SourceLayers.Site*Text)%type.
Definition same (a b:Fault):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition entries raw :=
 let syntax:=RawSource.referenceRows ContainerProgram.beginScope (physical raw) in
 let ps:=SourceLayers.documentParts syntax in
 SourceLayers.resolved ps (masks (Scopes.paintFirst false [] (Scopes.blocks 0 0 (map SourceLayers.partUnit ps)))).
Fixpoint faults (xs:list SourceReport.Entry):list Fault :=
 match xs with
 | []=>[]
 | x::rest=>if SourceReport.error x then
     (SourceReport.siteOf x,original (snd x))::faults rest else faults rest end.
Definition issues raw:=faults (entries raw).
Definition cold c s :=
 let f:=SourceDisplay.reopen c s in
 SourceLayers.resolved (SourceDisplay.sections f) (masks (SourceDisplay.decisions f)).
Lemma on_disk c raw:FencedCommand.encodable raw ->
 faults (cold c (asString raw))=issues raw.
Proof.
 intro H. unfold cold,SourceDisplay.reopen,RawSource.fromString. rewrite H. reflexivity.
Qed.
Inductive Survives:list Fault->list Fault->Prop:=
 | empty xs:Survives xs []
 | matched x xs ys:Survives xs ys->Survives (x::xs) (x::ys)
 | repaired x xs ys:Survives xs ys->Survives (x::xs) ys.
Fixpoint keep old fresh :=
 match fresh,old with
 | [],_=>true
 | _,[]=>false
 | a::ys,x::xs=>if same x a then keep xs ys else keep xs fresh
 end.
Lemma keep_sound old:forall fresh,keep old fresh=true ->Survives old fresh.
Proof.
 induction old as [|x xs IH];intros [|a ys] H;try apply empty;try discriminate.
 cbn [keep] in H. destruct (same x a) as [->|D];[apply matched|apply repaired];now apply IH.
Qed.
Lemma shrink x old fresh:Survives old (x::fresh)->Survives old fresh.
Proof.
 intro S. remember (x::fresh) as wanted.
 induction S;[discriminate|injection Heqwanted as -> ->;now apply repaired|now apply repaired,IHS].
Qed.
Lemma keep_complete old fresh:Survives old fresh ->keep old fresh=true.
Proof.
 revert fresh. induction old as [|x xs IH];intros [|a ys] H;try reflexivity;[inversion H|].
 cbn [keep]. destruct (same x a) as [->|D].
 - inversion H;subst;apply IH;[assumption|now apply (shrink a)].
 - inversion H;subst;[contradiction|now apply IH].
Qed.
Theorem keep_exact old fresh :keep old fresh=true <->Survives old fresh.
Proof. split;[apply keep_sound|apply keep_complete]. Qed.
Definition safe old raw:=keep (issues old) (issues raw).
Definition protected old raw:=
 Survives (issues old) (issues raw) /\
 (issues old=[]->issues raw=[]) /\
 (forall c,FencedCommand.encodable raw->
     Survives (issues old) (faults (cold c (asString raw)))).
Theorem after_edit old raw:safe old raw=true->protected old raw.
Proof.
 intro Q. apply keep_sound in Q. split;[exact Q|]. split.
 - intro H. rewrite H in Q. now inversion Q.
 - intros c E. now rewrite on_disk.
Qed.
Theorem no_new_E old raw c :
 issues old=[] ->safe old raw=true ->FencedCommand.encodable raw ->
 forall before row after,cold c (asString raw)=before++row::after ->
 SourceReport.error row=false.
Proof.
 intros O G B pre row tail R.
 assert (H:faults (pre++row::tail)=[]).
 { rewrite <-R,on_disk by exact B. exact (proj1 (proj2 (after_edit _ _ G)) O). }
 clear R. induction pre as [|h t IH];cbn [app faults] in H.
 - destruct (SourceReport.error row);[discriminate|reflexivity].
 - destruct (SourceReport.error h);[discriminate|now apply IH].
Qed.
Print Assumptions after_edit.
Print Assumptions no_new_E.
