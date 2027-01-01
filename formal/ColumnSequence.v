(* The raw table alternative is a left-to-right scan, not just a
   round trip of the writer. Include escaped and dangling backslashes,
   optional outer pipes and empty cells. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage Reload ScopeBoundaries InlineProgram InlineScope
 MathProgram MathScope MathKernel SourceLex SourceMarkup CellShieldProgram
 FieldSequence FieldAssembly.
Require ImageTarget ParserBytes.

Fixpoint physical (cells:list Text) (closing:bool) : Text :=
 match cells with
 | []=>[]
 | [x]=>if closing then x++[124] else x
 | x::t=>x++124::physical t closing end.
Lemma with_bar x xs b:xs<>[] \/ b=true ->
 physical (x::xs) b=x++124::physical xs b.
Proof. destruct xs,b;intuition discriminate. Qed.
Lemma extend a (c:nat) i:
 length (a++[c])+i=S (length a+i).
Proof. rewrite length_app. cbn [length]. rewrite <-plus_n_Sm,<-plus_n_O. reflexivity. Qed.
Lemma raw_scan fuel off:forall (prefix s:Text) start,length s<=fuel ->
 exists cells closing,
 prefix++s=physical cells closing /\
 rawFields off start (length prefix+start) s=layoutFields off start cells /\
 (cells=[] ->prefix++s=[]) /\ (cells=[] -> closing=true).
Proof.
 induction fuel as [|n IH];intros prefix s start H.
 all:destruct s as [|c t];try solve [inversion H].
 1,2: destruct prefix as [|h prefix].
 1,3: exists [],true;cbn [rawFields length Nat.add];rewrite self_ltb;auto.
 1,2: exists [h::prefix],false;
   assert (B:Nat.ltb start (length (h::prefix)+start)=true)
   by (apply le_bool;apply le_n_S;rewrite comm;apply plus_left);
   cbn [rawFields layoutFields];rewrite B,append_nil;repeat split;try discriminate.
 change (S (length t)<=S n) in H. apply le_S_n in H.
 cbn [rawFields].
 destruct (Nat.eqb c 92) eqn:S1.
 - destruct t as [|d u].
   + exists [prefix++[c]],false. cbn [layoutFields]. rewrite extend. repeat split;try discriminate.
   + change (S (length u)<=n) in H.
     destruct (IH (prefix++[c]++[d]) u start (trans (le_S _ _ (le_n _)) H))
       as [xs [b [E [X [N T]]]]].
     rewrite app_assoc,!extend in X.
     exists xs,b. rewrite <-!app_assoc in E,N. exact (conj E (conj X (conj N T))).
 - destruct (Nat.eqb c 124) eqn:B.
   + apply eqb_true in B. subst c.
     destruct (IH [] t (S (length prefix+start)) H) as [xs [b [E [X [N T]]]]].
     exists (prefix::xs),b. rewrite with_bar.
     * cbn [layoutFields]. split;[now rewrite <-E|]. split;[now f_equal|]. split;discriminate.
     * destruct xs;[right;now apply T|left;discriminate].
   + destruct (IH (prefix++[c]) t start H) as [xs [b [E [X [N T]]]]].
     rewrite extend in X. rewrite <-app_assoc in E,N.
     exists xs,b. exact (conj E (conj X (conj N T))).
Qed.

Require Import ContainerProgram.
Definition trimCell s:=reverseText (dropWhile horizontal (reverseText (dropWhile horizontal s))).
Fixpoint paddingParts (s:Text):list Part:=
 match s with []=>[]|c::t=>
   if Nat.eqb c 32 then Space::paddingParts t else
   if Nat.eqb c 9 then Tab::paddingParts t else [] end.
Lemma unpad s: s=flatten (paddingParts s)++dropWhile horizontal s.
Proof.
 induction s as [|c t IH];[reflexivity|]. cbn [paddingParts dropWhile horizontal].
 unfold horizontal. destruct (Nat.eqb c 32) eqn:A.
 - apply eqb_true in A. subst. exact (f_equal (cons 32) IH).
 - destruct (Nat.eqb c 9) eqn:B;[apply eqb_true in B;subst;exact (f_equal (cons 9) IH)|reflexivity].
Qed.
Fixpoint flip (ps:list Part):list Part:=
 match ps with []=>[]|x::t=>flip t++[x] end.
Lemma flip_padding s:
 reverseText (flatten (paddingParts s))=flatten (flip (paddingParts s)).
Proof.
 induction s as [|c t IH];[reflexivity|]. cbn [paddingParts].
 destruct (Nat.eqb c 32), (Nat.eqb c 9);try reflexivity;
 cbn [flip];unfold flatten in *;rewrite CellShield.concat;
 cbn [flat_map bytes];now rewrite ImageTarget.back_join,IH.
Qed.
Definition beforeCell s:=paddingParts s.
Definition afterCell s:=flip (paddingParts (reverseText (dropWhile horizontal s))).
Lemma wrap s:s=flatten (beforeCell s)++trimCell s++flatten (afterCell s).
Proof.
 unfold beforeCell,trimCell,afterCell. rewrite <-flip_padding,<-ImageTarget.back_join.
 rewrite <-(unpad (reverseText _)),ImageTarget.back_twice. apply unpad.
Qed.
Definition Cell (next:nat->nat) s ps :=
 exists a xs,trimCell s=join paragraphMarker a xs /\
 paragraphCuts (trimCell s) 0 0 next=offsets paragraphMarker a xs 0 /\
 ps=beforeCell s++pieces a xs++afterCell s.
Lemma bind_cell next s:exists ps,Cell next s ps /\ flatten ps=s.
Proof.
 destruct (paragraph_parts (trimCell s) next) as [a [xs [E C]]].
 exists (beforeCell s++pieces a xs++afterCell s). split.
 - exists a,xs. auto.
 - unfold flatten. rewrite !CellShield.concat. fold (flatten (pieces a xs)).
   rewrite FieldAssembly.physical,<-E. symmetry. apply wrap.
Qed.

Inductive Grid (lookup:nat->nat->nat) (trailing:bool) :nat->list Text->list Part->Prop:=
 | emptyGrid i:Grid lookup trailing i [] []
 | cellGrid i x xs q t:Cell (lookup i) x q ->Grid lookup trailing (S i) xs t ->
     Grid lookup trailing i (x::xs) (q++if xs is nil then (if trailing then [Bar] else []) else Bar::t).
Lemma grids lookup trailing cells:forall i,exists ps,Grid lookup trailing i cells ps /\
 flatten ps=physical cells trailing.
Proof.
 induction cells as [|x xs IH];intro i;[exists [];split;[constructor|reflexivity]|].
 destruct (bind_cell (lookup i) x) as [q [C E]]. destruct (IH (S i)) as [t [G K]].
 eexists. split;[econstructor;[exact C|exact G]|].
 unfold flatten. rewrite CellShield.concat. unfold flatten in E. rewrite E.
 destruct xs,trailing;cbn [physical flat_map bytes];try rewrite append_nil;try reflexivity;
   unfold flatten in K;now rewrite K.
Qed.
Theorem raw_columns read s lookup off start: ParserBytes.bounded s ->
 exists cells trailing ps fs tail,
   rawFields off start start s=layoutFields off start cells /\
   Grid lookup trailing 0 cells ps /\ assemble [] ps=(fs,tail) /\
   row fs tail=s /\ Agenda read fs tail.
Proof.
 intro W. destruct (raw_scan (length s) off [] s start (le_n _)) as [cells [trailing [E [K _]]]].
 destruct (grids lookup trailing cells 0) as [ps [G F]].
 assert (A:s=flatten ps) by now rewrite F.
 rewrite A in W. pose proof (supplied read ps W) as B.
 destruct (assemble [] ps) as [fs tail] eqn:J. rewrite <-A in B.
 exists cells,trailing,ps,fs,tail. auto.
Qed.
Print Assumptions raw_columns.
