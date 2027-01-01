(* The canonical writer never relies on the surrounding definition scope.
   Interpret the bracket pair structurally. The reader takes no decoded
   text, wrapping hint or desired label length. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender NativeEdit Damage AuthoringProgram LinkLabel LabelProgram.

Definition wrap (enclosed:bool) (core:Text) :=
 if enclosed then 91::(core++[93]) else core.
Definition readBounded (wire:Text) :=
 match wire with
 | c::tail=>if Nat.eqb c 91 then
   match toClose (length tail) tail with
   | Some (core,93::post)=>Some (wrap true core,post)
   | _=>None end
   else toClose (length wire) wire
 | []=>None end.
Lemma escaped s post :
 readBounded (writeLabel s++93::40::post)=Some (s,40::post).
Proof.
 pose proof (link_round_trip s post) as R. cbv zeta in R.
 pose proof (label_is_not_structure s) as E.
 destruct (writeLabel s) as [|c t];[exact R|].
 destruct E as [H _]. unfold unsafe in H.
 destruct (Nat.eqb c 91) eqn:L;[discriminate|].
 change (readBounded (c::(t++93::40::post))=Some (s,40::post)).
 unfold readBounded.
 rewrite L. exact R.
Qed.

Require Import Operations StringEditor Rank Balance Bridge.
Require AnchorGuard AnchorStream AnchorWireProgram.

(* Direct readability is a property of the exact character transducer.
   No QChar category oracle or global absence of definitions is needed. *)
Fixpoint readable (s:Text):Prop :=
 match s with []=>True | c::t=>labelUnit c=[c] /\ readable t end.
Lemma readable_size s:length s<=length (writeLabel s).
Proof.
 induction s as [|c t IH];[apply le_n|]. cbn [writeLabel length]. rewrite length_app.
 change (1+length t<=length (labelUnit c)+length (writeLabel t)).
 apply plus_both;[|exact IH]. pose proof (enough c) as N.
 destruct (labelUnit c);[contradiction|apply le_n_S,le_0_n].
Qed.
Theorem transparent s : plainLabel s=s <-> readable s.
Proof.
 unfold plainLabel. induction s as [|c t IH];[split;[intros;exact I|reflexivity]|].
 cbn [writeLabel readable]. split.
 - intro E. pose proof (readable_size t) as K.
   pose proof (enough c) as N. destruct (labelUnit c) as [|x [|y l]];[contradiction| |].
   + injection E as -> T. now split;[|apply IH].
   + apply (f_equal (@length nat)) in E. cbn [app length] in E. injection E as E.
     rewrite length_app in E. exfalso. apply (@no_cycle (length t)).
     rewrite (comm (length l)) in E. rewrite <-E at 2. apply le_n_S. exact (trans K (plus_left _ _)).
 - intros [H T]. rewrite H. cbn [app]. f_equal. now apply IH.
Qed.
Theorem choice s post :
 readBounded (plainLabel s++93::40::post)=Some (s,40::post).
Proof. apply escaped. Qed.
Lemma as_units s : forall pre,AnchorGuard.appendNative pre (map AnchorStream.Unit s)=pre++plainLabel s.
Proof.
 unfold plainLabel. induction s as [|c t IH];intro pre.
 - symmetry. apply ScopeBoundaries.append_nil.
 - cbn [map AnchorGuard.appendNative writeLabel]. rewrite IH. unfold CodeStream.stitch.
   assert (J:CodeSpanProgram.joins pre (labelUnit c)=false).
   { rewrite CodeStream.join_edges. unfold CodePayload.begins.
     destruct (AnchorUnit.unit_frame c) as [_ N]. destruct (labelUnit c) as [|x xs];[now destruct (CodePayload.ends pre)|].
     cbn [SourceLex.any] in N. destruct (Nat.eqb x 96) eqn:D;[discriminate|].
     unfold CodePayload.tick;cbn [SourceLex.headIs]. destruct (Nat.eqb 96 x) eqn:M.
     - apply eqb_true in M. subst. discriminate.
     - now destruct (CodePayload.ends pre). }
   rewrite J. now rewrite app_assoc.
Qed.
Theorem in_any_scope refs url title s :
 AnchorStream.decode refs (AnchorWireProgram.wrapLink (plainLabel s) url title)=
 Some (url,title,map AnchorStream.expected (map AnchorStream.Unit s)).
Proof.
 pose proof (AnchorGuard.round_trip refs url title (map AnchorStream.Unit s)) as T.
 rewrite as_units in T. exact T.
Qed.
Print Assumptions transparent.
Print Assumptions in_any_scope.
