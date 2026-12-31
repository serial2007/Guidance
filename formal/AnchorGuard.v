(* Connect the actual QString::contains decisions to the character-level
   conditions used by the outer-link proof. Other guarding observations
   may independently request quoting. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex ObjectStream CodeStream AnchorFrame AnchorObjects
 AnchorStream AnchorGuardProgram.

Lemma occurs c s : any (fun x=>Nat.eqb x c) s=any (Nat.eqb c) s.
Proof.
 induction s as [|x s IH];[reflexivity|]. cbn [any]. rewrite IH.
 destruct (Nat.eqb x c) eqn:A,(Nat.eqb c x) eqn:B;try reflexivity;
 [apply eqb_true in A|apply eqb_true in B];subst;rewrite MathScope.eq_refl_nat in *;discriminate.
Qed.
Lemma union (f g:nat->bool) xs :
 any (fun c=>orb (f c) (g c)) xs=orb (any f xs) (any g xs).
Proof.
 induction xs as [|x t IH];[reflexivity|]. cbn [any]. rewrite IH.
 now destruct (f x),(g x),(any f t).
Qed.
Lemma found s :
 any labelRisk s=orb (orb (any (Nat.eqb 91) s) (any (Nat.eqb 93) s)) (any (Nat.eqb 92) s).
Proof.
 unfold labelRisk.
 rewrite (union (fun x=>orb (Nat.eqb x 91) (Nat.eqb x 93)) (fun x=>Nat.eqb x 92)).
 rewrite (union (fun x=>Nat.eqb x 91) (fun x=>Nat.eqb x 93)). now rewrite !occurs.
Qed.
Lemma code_choice extra s : codeInLabel extra s=codeGuard extra s.
Proof.
 unfold codeInLabel,codeGuard. rewrite <-found. now destruct extra,(any labelRisk s).
Qed.
Lemma math_choice extra s : mathInLabel extra s=mathGuard extra s.
Proof.
 unfold mathInLabel,mathGuard,mathRisk.
 rewrite (union (fun x=>orb (labelRisk x) (Nat.eqb x 36))
                (fun x=>orb (orb (Nat.eqb x 10) (Nat.eqb x 13)) (Nat.eqb x 96))).
 rewrite (union labelRisk (fun x=>Nat.eqb x 36)).
 rewrite (union (fun x=>orb (Nat.eqb x 10) (Nat.eqb x 13)) (fun x=>Nat.eqb x 96)).
 rewrite (union (fun x=>Nat.eqb x 10) (fun x=>Nat.eqb x 13)).
 rewrite !occurs,<-found.
 now destruct extra,(any labelRisk s),(any (Nat.eqb 36) s),(any (Nat.eqb 10) s),
    (any (Nat.eqb 13) s),(any (Nat.eqb 96) s).
Qed.

Definition guard p :=
 match p with
 | Snippet extra s=>Snippet (codeInLabel extra s) s
 | Embedded (Math m _ extra s)=>Embedded (Math m false (mathInLabel extra s) s)
 | Embedded (Image cell pure axes x y path alt title meta)=>
     Embedded (Image cell pure axes x y path alt title meta)
 end.
Lemma native_frame p : guard p=frame p.
Proof.
 destruct p as [[m separate extra s|]|extra s];[|reflexivity|].
 - cbn [guard frame]. now rewrite math_choice.
 - cbn [guard frame]. now rewrite code_choice.
Qed.
Fixpoint appendNative out es :=
 match es with
 | []=>out
 | e::rest=>let raw:=match e with Unit c=>AuthoringProgram.labelUnit c
                              | Inner p=>encode (guard p) end in
     appendNative (stitch out raw) rest
 end.
Theorem native_stream es : forall out,appendNative out es=appendAll out es.
Proof.
 induction es as [|[c|p] t IH];intro out;[reflexivity|apply IH|].
 cbn [appendNative appendAll piece]. now rewrite native_frame,IH.
Qed.
Theorem round_trip refs url title es :
 decode refs (AnchorWireProgram.wrapLink (appendNative [] es) url title)=
 Some (url,title,map expected es).
Proof. rewrite native_stream. apply complete_link. Qed.
Print Assumptions round_trip.
