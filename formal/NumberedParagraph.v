(* BlockWriter::orderedToken -> listPrefix -> append -> writeOwner ->
   finishParagraph -> publishSlice. In particular the item text can be
   empty and both sides can have identical visible content. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Native NativeEdit StringEditor Rank Balance Bridge
 Damage Restriction ScopeBoundaries IndexedRows ImageLabelProgram ImageLabel ImageNumber
 OwnerPath OwnerReplay SemanticProgram SemanticChange StructuralIntent.
Require ParagraphWire ParagraphProgram Commands.

Fixpoint readDigits (ds:Text) acc :=
 match ds with []=>acc |c::t=>readDigits t (10*acc+c-48) end.
Lemma print_value fuel: forall n tail ds,
 printDigits fuel n tail=Some ds ->readDigits ds 0=readDigits tail n.
Proof.
 induction fuel as [|fuel IH];intros n tail ds P;[discriminate|].
 destruct (ten_parts n) as [D E]. cbn [printDigits] in P.
 destruct (Nat.div n 10) as [|q].
 - injection P as P. subst ds. change (readDigits tail (10*0+(48+Nat.modulo n 10)-48)=readDigits tail n). now rewrite accumulate,E.
 - rewrite (IH _ _ _ P). change (readDigits tail (10*S q+(48+Nat.modulo n 10)-48)=readDigits tail n). now rewrite accumulate,E.
Qed.
Local Opaque limit.
Lemma number_roundtrip n:n<limit 10 ->
 exists ds,numberText n=Some ds /\ digits ds /\ 1<=length ds /\ readDigits ds 0=n.
Proof.
 intro L. destruct n as [|n].
 - exists [48]. repeat split;constructor.
 - destruct (print_correct 10 (S n) [] (le_n_S _ _ (le_0_n _)) L) as [ds [P [D [B _]]]].
   rewrite append_nil in P. exists ds. repeat split;try assumption.
   exact (print_value _ _ _ _ P).
Qed.
Definition punctuation (suffix:Text) := match suffix with []=>[46]|_=>suffix end.
Definition gap n:=if Nat.ltb n 10 then 32::[32] else [32].
Theorem ordered_prefix size k less owner initial indentation prefix suffix task depth heading body:
 k<size -> owner k=true -> (forall i,i<size ->less i=Nat.ltb i k) ->
 initial+k<limit 10 ->
 exists ds, ordinal size less owner initial=Some (initial+k) /\
 digits ds /\ 1<=length ds /\ readDigits ds 0=initial+k /\
 item depth indentation prefix suffix (initial+k) task heading body=
 Some (ParagraphProgram.quoted depth++indentation++prefix++ds++punctuation suffix++
               gap (initial+k)++task++heading++body).
Proof.
 intros B H Q N.
 pose proof (@ParagraphWire.actual_rank size k less owner B H Q) as K.
 destruct (number_roundtrip _ N) as [ds [P [D [L V]]]]. exists ds.
 unfold ordinal,item,marker. rewrite K,P. repeat split;try assumption.
 cbn [option_map]. now rewrite <-!app_assoc.
Qed.
Definition numbered m:=structure false false false false false 0 0 false 0 0 [] [] None m.
Definition plain:=numbered None.
Definition decimalRole number:=numbered (Some (1,number)).
Lemma not_plain t:plain<>decimalRole t. Proof. discriminate. Qed.
Theorem new_number size k less owner initial cap pre old post visible marks :
 k<size ->owner k=true -> (forall i,i<size ->less i=Nat.ltb i k) ->
 initial+k<limit 10 ->
 let source:=pre++old++post in
 length source<=cap ->seam source (length pre)=true ->
 seam source (length pre+length old)=true ->
 exists ds wire,ordinal size less owner initial=Some (initial+k) /\
   readDigits ds 0=initial+k /\ digits ds /\ ds<>[] /\
   item 0 [] [] [] (initial+k) [] [] visible=Some wire /\
   wire=ds++46::gap (initial+k)++visible /\
   (length (pre++wire++post)<=cap ->
    let address:=bound (length pre) (length pre+length old) in
    publish cap source address wire [observation plain visible marks]
       [observation (decimalRole ds) visible marks]=Some (pre++wire++post) /\
    selected (pre++wire++post) (length pre) (length ds)=ds /\
    splice (pre++wire++post) (length pre) (length wire) old=source).
Proof.
 intros B H Q N source L X Z.
 destruct (ordered_prefix _ _ _ _ _ [] [] [] [] 0 [] visible B H Q N)
    as [ds [K [D [P [V M]]]]].
 set (wire:=ds++46::gap (initial+k)++visible).
 exists ds,wire. split;[exact K|]. split;[exact V|]. split;[exact D|].
 split;[intro E;subst ds;inversion P|].
 split;[exact M|]. split;[reflexivity|].
 intros F address. split.
 - exact (changed_role cap pre old post wire plain (decimalRole ds) visible visible marks marks (or_introl (not_plain ds)) L F X Z).
 - split.
   + unfold wire. rewrite <-!app_assoc. apply copy_exact.
   + apply write_exact.
Qed.
Theorem revised_number n m left right text attrs:
 numberText n=Some left -> numberText m=Some right -> n<>m ->
 sameOwner [observation (decimalRole left) text attrs]
           [observation (decimalRole right) text attrs]=false.
Proof.
 intros A B N. assert (K:forall v ds,numberText v=Some ds ->readDigits ds 0=v).
 { intros [|v] ds H;[injection H as <-;reflexivity|]. exact (print_value 10 (S v) [] ds H). }
 destruct (sameOwner _ _) eqn:E;[|reflexivity]. apply same_owner_iff in E as [E _].
 assert (F:tag (decimalRole left)=tag (decimalRole right)).
 { exact (f_equal (fun xs=>match xs with []=>[]|h::_=>role h end) E). }
 apply equal_iff,all_properties in F. unfold decimalRole,numbered in F.
 injection F as T. subst right. pose proof (K _ _ A). pose proof (K _ _ B). congruence.
Qed.
Print Assumptions ordered_prefix.
Print Assumptions new_number.
Print Assumptions revised_number.
