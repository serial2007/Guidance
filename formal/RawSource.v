(* The cold structural reader consumes only the source string. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor ContainerProgram
  ContainerRepairProgram ContainerRepair.

Lemma fence_cover spaces xs : forall ctx,
 map original (decideRows spaces ctx xs)=xs.
Proof.
 induction xs as [|x xs IH];intro ctx;[reflexivity|].
 cbn [decideRows]. destruct (kind (ContainerProgram.scan ctx x));
 try destruct (fastClose _ _ _);cbn [map original];now rewrite IH.
Qed.
(* Reference parse: at every opener visit the actual remaining rows
   under their container prefixes. Do not use the suffix maximum or the
   editor's decision about whether a closing delimiter exists. *)
Fixpoint referenceRows ctx (xs:list Text) :=
 match xs with
 | []=>[]
 | x::tail=>
    let atRow:=ContainerProgram.scan ctx x in
    let out:=next atRow in
    match kind atRow with
    | Open=>
        let closes:=match active out with
          | Some m=>paired (parents out) m tail
          | None=>false end in
        if closes then row x Opening::referenceRows out tail
        else row x ErrorRow::referenceRows beginScope tail
    | Close=>row x Closing::referenceRows out tail
    | Payload=>row x Code::referenceRows out tail
    | Prose=>row x Body::referenceRows out tail
    end
 end.

Theorem raw_roles spaces xs : forall ctx,
 decideRows spaces ctx xs=referenceRows ctx xs.
Proof.
 induction xs as [|x tail IH];intro ctx;[reflexivity|].
 cbn [decideRows referenceRows].
 destruct (kind (ContainerProgram.scan ctx x)) eqn:K;
   try (rewrite IH;reflexivity).
 destruct (open_active ctx x K) as [levels [m [pad H]]].
 rewrite H,no_false_negative. cbn [active parents].
 destruct (paired levels m tail);now rewrite IH.
Qed.

Definition fromString (s:string) := referenceRows beginScope (physical (units s)).
Theorem fence_string_exact s : emit (fromString s)=units s.
Proof.
 unfold fromString,emit. rewrite <-(raw_roles ContainerProgram.horizontal),fence_cover.
 unfold physical. pose proof (every_unit_covered (units s)) as H.
 destruct (split (units s));exact H.
Qed.

Print Assumptions raw_roles.
Print Assumptions fence_string_exact.
