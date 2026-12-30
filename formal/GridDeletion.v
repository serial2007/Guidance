(* A nonempty sequence of escaped cells, delimited on both sides.
   The physical column count is read from the characters, including
   empty fields. A star outside the final pipe is an extra raw field.
   Do not assume that fixing such a row produces a valid table. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rendering Rank Balance NativeEdit
  MathKernel MathProgram MathScope ScopeProgram ScopeNative ContainerProgram
  RefHistory GridRepair FieldProgram TableInput TableFrameProgram TableFrame RecoveryProgram.
Set Implicit Arguments.

Definition cols (row:Text) := length (rawFields 0 1 1 (skipn 1 row)).
Lemma all_encoded cells : enclosed (map encode cells).
Proof. induction cells;[exact I|split;[apply quote_safe|assumption]]. Qed.
Lemma size_map {A B} (f:A->B) xs : length (map f xs)=length xs.
Proof. induction xs;cbn;congruence. Qed.
Theorem read_row cells : cols (rowString cells)=length cells.
Proof.
  unfold cols,rowString. cbn [skipn].
  rewrite physical_fields by apply all_encoded. now rewrite arity,size_map.
Qed.
Lemma extra_field cells : forall start,
  length (rawFields 0 start start (packFields (map encode cells)++[42]))=S (length cells).
Proof.
  induction cells as [|x xs IH];intro start.
  - change (length (if Nat.ltb start (S start) then [span start (S start) false] else [])=1).
    unfold Nat.ltb. now rewrite self_leb.
  - cbn [map packFields length]. rewrite <-app_assoc. cbn [app].
    rewrite field_end by apply quote_safe. cbn [length]. now rewrite IH.
Qed.
Theorem outside_star cells :
  cols (rowString cells++[42])=S (length cells).
Proof. exact (extra_field cells 1). Qed.

Definition pipe row :=
  match row with 124::_=>true | _=>false end.
Definition admitRow n row :=
  andb (tableContinuation beginScope row) (fieldCount n (cols row) false).
Lemma pipe_gate s : tableContinuation beginScope (124::s)=true.
Proof. destruct s as [|a [|b [|c rest]]];try reflexivity;cbn;[destruct (Nat.eqb a 13)|destruct (Nat.eqb b 13)];reflexivity. Qed.
Lemma row_gate n cell rest :
  admitRow (S n) (rowString (cell::rest))=Nat.eqb n (length rest).
Proof.
  unfold admitRow. rewrite read_row.
  unfold rowString. rewrite pipe_gate. cbn. now destruct (Nat.eqb n (length rest)).
Qed.
Theorem split_before cell rest :
  admitRow (S (length rest)) (rowString (cell::rest)++[42])=false.
Proof.
  unfold admitRow. rewrite outside_star.
  unfold rowString. cbn [app]. rewrite pipe_gate. cbn.
  assert (D:forall k,Nat.eqb k (S k)=false) by
    (induction k;[reflexivity|exact IHk]).
  now rewrite D.
Qed.
Fixpoint acceptedRows n rows :=
  match rows with
  | []=>0
  | x::tail=>if admitRow n x then S (acceptedRows n tail) else 0
  end.
(* Every subsequent row can differ in length and spelling. A broken
   next row or a different block terminates the new frame independently. *)
Lemma all_consecutive n (rows:list (list Text)) :
  (forall x, member x rows -> length x=S n) ->
  forall tail, acceptedRows (S n) (map rowString rows++tail)=
               length rows+acceptedRows (S n) tail.
Proof.
  induction rows as [|g rest IH];intros sizes tail;[reflexivity|].
  pose proof (sizes g (or_introl eq_refl)) as Sg.
  destruct g as [|c xs];[discriminate|]. cbn [map app acceptedRows length].
  rewrite row_gate. injection Sg as G. subst n. rewrite nat_same.
  rewrite IH;[reflexivity|]. intros x E. apply sizes. now right.
Qed.
Definition backspace (s:Text) cursor := splice s (cursor-1) 1 [].
Lemma prior_position n : S n-1=n.
Proof. now destruct n. Qed.
Theorem one_backspace prefix suffix (cell:Text) more cuts :
  let row:=rowString (cell::more) in
  let input:=prefix++row++42::suffix in
  let caret:=S (length (prefix++row)) in
  let edited:=backspace input caret in
  edited=prefix++row++suffix /\
  splice edited (caret-1) 0 [42]=input /\
  readFile (pieces cuts edited)=prefix++row++suffix /\
  admitRow (S (length more)) (row++[42])=false /\
  admitRow (S (length more)) row=true.
Proof.
  intros row input caret edited.
  assert (E:edited=(prefix++row)++suffix).
  { unfold edited,backspace,caret,input. rewrite prior_position,app_assoc.
    exact (write_exact (prefix++row) [42] suffix []). }
  rewrite E,read_pieces. unfold caret. rewrite prior_position,empty_owner.
  unfold input. rewrite <-!app_assoc. cbn [app].
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  split;[apply split_before|]. unfold row. now rewrite row_gate,nat_same.
Qed.
Print Assumptions one_backspace.

(* Scan the old and repaired rows with the SAME parser. Count every
   consecutive row accepted by the column grammar. A different table
   after a blank is never appended to this one. *)
Definition rowsOf n xs := S (acceptedRows (S n) xs).
Definition splitRows cell rest tail := (rowString (cell::rest)++[42])::tail.
Definition repairedRows cell rest tail := rowString (cell::rest)::tail.
Theorem return_all_rows cell more tail :
  let n:=length more in
  let old:=rowsOf n (splitRows cell more tail) in
  let new:=rowsOf n (repairedRows cell more tail) in
  old=1 /\ new=S (S (acceptedRows (S n) tail)).
Proof.
  cbn zeta. unfold rowsOf,splitRows,repairedRows.
  cbn [acceptedRows]. now rewrite split_before,row_gate,nat_same.
Qed.

(* prefix can contain any other tables, even identical ones. CSS and
   the accepted header, separator and all preceding data rows are
   read-only. The only input is backspace immediately after the star.
   The number of following data rows is arbitrary and is read from
   their actual delimited strings. *)
Theorem restore_from_caret prefix css prior tail cell more peers cuts :
  (forall r, member r peers -> length r=S (length more)) ->
  let row:=rowString (cell::more) in
  let rest:=map rowString peers in
  let next:=flat_map (fun x=>LF::x) rest in
  let left:=prefix++css++prior in
  let input:=left++row++42::next++tail in
  let caret:=S (length (left++row)) in
  let after:=backspace input caret in
  let span:=gridScan input (length prefix) (length (prefix++css)) (length left) (row++next) in
  let total:=rowsOf (length more) (row::rest) in
  after=left++row++next++tail /\
  span=css++prior++row++next /\
  readFile (pieces cuts after)=left++row++next++tail /\
  rowsOf (length more) ((row++[42])::rest)=1 /\
  total=S (S (length peers)) /\
  gridLeave (event true true false true false false false false true true false)
    true (gridReady 1 0 total (S (S (length peers))) 1 total (cols row) (S (length more)))
         (gridStale false false true true false false false)=Install /\
  splice after (caret-1) 0 [42]=input.
Proof.
  intros valid row rest next left input caret after span total.
  destruct (one_backspace left (next++tail) cell more cuts) as [A [B [C [D E]]]].
  fold row in A,B,C,D,E. fold input caret after in A,B,C.
  assert (read:span=css++prior++row++next).
  { unfold span,input,left. rewrite <-!app_assoc.
    change (gridScan (prefix++css++prior++row++(42::next)++tail) (length prefix) (length (prefix++css)) (length (prefix++css++prior)) (row++next) = css++prior++row++next).
    rewrite (app_assoc row (42::next) tail).
    exact (grid_scan_exact prefix css prior (row++42::next) tail (row++next)). }
  assert (count:total=S (S (length peers))).
  { unfold total,rowsOf,row. cbn [acceptedRows]. rewrite row_gate,nat_same.
    unfold rest. pose proof (@all_consecutive (length more) peers valid []) as H.
    assert (N:forall x:list Text,x++[]=x) by (induction x;cbn;congruence).
    rewrite N in H. cbn [acceptedRows] in H. rewrite <-plus_n_O in H. now rewrite H. }
  split;[exact A|]. split;[exact read|]. split;[exact C|].
  split;[unfold rowsOf,row;cbn [acceptedRows];now rewrite split_before|].
  split;[exact count|]. split;[|exact B].
  rewrite count. unfold row. rewrite read_row.
  exact (proj1 (grid_on_leave true (S (S (length peers))) (S (length more)))).
Qed.
Print Assumptions return_all_rows.
Print Assumptions restore_from_caret.

(* General direction: select an arbitrary interval of a recoverable row,
   replace it by ANY sequence of units (including delimiters, whitespace,
   other syntax or nothing), then repair from the actual damaged text.
   i and n are not assumed to be in bounds. The recovered field count is
   computed again, never supplied by the edit. The star above is only a
   regression instance where we can additionally derive the old E cause. *)
Theorem arbitrary_corruption prefix css prior suffix cell more damage i n cuts :
  let row:=rowString (cell::more) in
  let l:=firstn i row in
  let payload:=firstn n (skipn i row) in
  let r:=skipn n (skipn i row) in
  let input:=prefix++css++prior++l++damage++r++suffix in
  let start:=length (prefix++css++prior++l) in
  let fixed:=splice input start (length damage) payload in
  fixed=prefix++css++prior++row++suffix /\
  splice fixed start (length payload) damage=input /\
  selected fixed (length prefix) (length (css++prior++row))=css++prior++row /\
  readFile (pieces cuts fixed)=fixed /\
  admitRow (S (length more)) (l++payload++r)=true /\
  forall peers, rowsOf (length more) ((l++payload++r)::peers)=
                S (S (acceptedRows (S (length more)) peers)).
Proof.
  intros row l payload r input start fixed.
  assert (R:l++payload++r=row).
  { unfold l,payload,r. now rewrite !take_drop. }
  pose proof (grid_local_edit prefix css prior l damage r suffix payload) as H.
  cbn zeta in H. destruct H as [W [_ I]].
  assert (P:fixed=prefix++css++prior++row++suffix).
  { unfold fixed,start,input. rewrite W, (app_assoc payload r suffix),
      (app_assoc l (payload++r) suffix),R. reflexivity. }
  split;[exact P|]. split;[exact I|].
  split.
  - rewrite P,(app_assoc prior row suffix),(app_assoc css (prior++row) suffix).
    apply copy_exact.
  - rewrite read_pieces,R. unfold row,rowsOf.
    cbn [acceptedRows]. rewrite row_gate,nat_same. repeat split.
Qed.
Print Assumptions arbitrary_corruption.
