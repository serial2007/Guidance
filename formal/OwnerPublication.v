(* A body of entries is actually published, surrounded by the two pieces
   of its grant. Read from the resulting root, including both seams when
   the surviving owners are known. No origin, width or kind is passed to
   the decoder. The external listing is derived from that decoder. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Selection Restriction Damage ScopeBoundaries OwnerVersions OwnerSequence InlineOwners.
Require DirectPaste SourceSurvival ClipboardDelivery ClipboardTransferProgram
 ClipboardWhitespace PublicTransfer PublicProgram SourceMarkup RowIntervals.

Lemma separated h t:encode (h::t)=fragment h++
 match t with []=>[]|_=>ClipboardTransferProgram.gap++encode t end.
Proof.
 destruct t as [|k t];[reflexivity|].
 cbn [encode]. now destruct h,k.
Qed.
Lemma adjacent pre post:
 pre<>[] ->post<>[] ->
 wire (pre++post)=wire pre++ClipboardTransferProgram.gap++wire post.
Proof.
 unfold wire. rewrite RowIntervals.map_join.
 induction pre as [|h t IH];intros A B;[contradiction|].
 cbn [map app]. rewrite !separated.
 destruct t as [|k t].
 - destruct post;[contradiction|]. cbn [app map]. now rewrite append_nil.
 - rewrite IH by (assumption || discriminate). cbn [map app]. now rewrite <-!app_assoc.
Qed.
Definition leftEdge (pre:list Entry):Text:=
 match pre with []=>[]|_=>wire pre++ClipboardTransferProgram.gap end.
Definition rightEdge (post:list Entry):Text:=
 match post with []=>[]|_=>ClipboardTransferProgram.gap++wire post end.
Lemma assembled pre middle post : middle<>[] ->
 wire (pre++middle++post)=leftEdge pre++wire middle++rightEdge post.
Proof.
 intro M.
 assert (T:wire (middle++post)=wire middle++rightEdge post).
 { destruct post;[cbn [rightEdge];now rewrite !append_nil|]. apply adjacent;[assumption|discriminate]. }
 destruct pre as [|h t];[exact T|]. rewrite adjacent.
 - cbn [leftEdge]. rewrite T. now rewrite <-!app_assoc.
 - discriminate.
 - destruct middle;[contradiction|discriminate].
Qed.
Lemma rows_payload x xs:
 PublicProgram.joined LF (x::xs)=flatten (rows x xs).
Proof.
 revert x. induction xs as [|h t IH];intro x;[reflexivity|].
 change (x++LF::PublicProgram.joined LF (h::t)=flatten (rows x (h::t))). rewrite IH. cbn [flatten flat_map headRow tailRows]. reflexivity.
Qed.
Lemma payload s:ClipboardWhitespace.shared (physical s)=s.
Proof.
 unfold ClipboardWhitespace.shared,physical. rewrite rows_payload.
 destruct (split s) eqn:E. pose proof (every_unit_covered s) as R. now rewrite E in R.
Qed.

Definition released data:=
 forall first s lang rest,
 data=first++Listing s lang::rest ->
 forall name private rich,
 let lines:=physical s in
 let block:=ClipboardWhitespace.codeSelection lang lines name in
 let send:=PublicTransfer.packet block ClipboardWhitespace.richCopy private rich in
 send PublicProgram.Plain=Some (map PublicProgram.newline s) /\
 send PublicProgram.Html=Some s /\
 send PublicProgram.Markdown=Some (map PublicProgram.newline
       (PublicProgram.render (PublicProgram.Listing lang lines))) /\
 ClipboardWhitespace.markup lines=s /\ ClipboardWhitespace.cutMarkdown lang lines=s.
Definition receipt refs source xs:=
 match decode refs source with
 | Done ds=>ds=content xs /\ released ds
 | _=>False end.
Theorem read_back refs xs:receipt refs (wire xs) xs.
Proof.
 unfold receipt. rewrite any_sequence. split;[reflexivity|].
 intros first s lang rest _ name private rich lines block send.
 destruct (ClipboardWhitespace.exact_packet lang (physical s) name private rich) as [A [B C]].
 destruct (ClipboardWhitespace.exact_flavors lang (physical s)) as [_ [D E]].
 rewrite payload in A,B,D,E. exact (conj A (conj B (conj C (conj D E)))).
Qed.

Definition recovered v cmd u :=
 forall xs pre post,
 DirectPaste.inserted cmd=ClipboardDelivery.surround pre post (wire xs) ->
 exists l removed r,raw v=l++removed++r /\
 length l=DirectPaste.start cmd /\ length removed=DirectPaste.past cmd-DirectPaste.start cmd /\
 raw u=l++units pre++wire xs++units post++r /\
 forall refs cuts,
 let disk:=readFile (pieces cuts (raw u)) in
 receipt refs (selected disk (DirectPaste.start cmd+length (units pre)) (length (wire xs))) xs /\
 (forall left right,xs<>[] ->l++units pre=leftEdge left ->units post++r=rightEdge right ->
     receipt refs disk (left++xs++right)).
Theorem published v cmd u :
 DirectPaste.published v cmd (raw u) ->recovered v cmd u.
Proof.
 intros P xs pre post E.
 destruct (SourceSurvival.published _ _ _ _ _ _ P)
   as [l [x [r [B [U [L [K _]]]]]]].
 rewrite E,ClipboardDelivery.interior_wire in U by apply wire_units.
 rewrite <-!app_assoc in U.
 exists l,x,r. split;[exact B|]. split;[exact L|]. split;[exact K|]. split;[exact U|].
 intros refs cuts disk. unfold disk. rewrite read_pieces,U,<-L,<-length_app,(app_assoc l (units pre)).
 split;[rewrite copy_exact;apply read_back|].
 intros left right M A Z. rewrite A,Z,<-(assembled left xs right M). apply read_back.
Qed.
Print Assumptions published.
