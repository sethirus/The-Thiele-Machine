(** Interpret the abstract stem at the concrete labels used by the
    one-mark invariant. No board order is prescribed. *)
From Coq Require Import List Arith Lia Bool.
Require Import ch22_toll Track Projection.
Import ListNotations.

Fixpoint strip (start:nat) (u:list bool) : list nat :=
 match u with
 | [] => []
 | x::v => if x then start::strip (S start) v else strip (S start) v
 end.

Lemma strip_length i u : length (strip i u)=load u.
Proof. revert i;induction u as [|[|] u IH];intros i;cbn;auto. Qed.
Lemma strip_range u i v : In v (strip i u) -> i<=v<i+length u.
Proof.
 revert i;induction u as [|[|] u IH];intros i;cbn;[tauto| |];
 specialize (IH (S i));intuition lia.
Qed.
Lemma strip_top u i p : top p u=true -> u<>[] ->
 In (i+length u-1) (strip i u).
Proof.
 revert p i;induction u as [|x u IH];intros p i goal N;[contradiction|].
 destruct u as [|y u].
 - change (x=true) in goal;subst. cbn;left;lia.
 - specialize (IH x (S i) goal ltac:(discriminate)).
   replace (i+length (x::y::u)-1) with (S i+length (y::u)-1) by (cbn [length];lia).
   destruct x;[right|];exact IH.
Qed.
Lemma strip_empty i n : strip i (repeat false n)=[].
Proof. revert i;induction n;intros i;cbn;auto. Qed.

Lemma changing p u v : toggle p u v -> forall i,
 length v=length u /\ exists j, i<=j<i+length u /\
 ((j=i /\ p=true) \/ (i<j /\ In (j-1) (strip i u))) /\
 (In j (strip i v) <-> ~In j (strip i u)) /\
 forall k,k<>j -> (In k (strip i v) <-> In k (strip i u)).
Proof.
 induction 1 as [x u|p x u v T IH];intros i.
 - split;auto. exists i. split;[cbn [length];lia|]. split;[left;auto|].
   assert (~In i (strip (S i) u)) by (intro H;apply strip_range in H;lia).
   destruct x;cbn [strip negb In];split;[tauto|intros;intuition congruence|tauto|intros;intuition congruence].
 - destruct (IH (S i)) as (L&j&range&feed&bit&others).
   split;[cbn [length];lia|]. exists j. split;[cbn [length];lia|]. split.
   + right;split;[lia|]. destruct feed as [[-> ->]|[_ F]].
     * cbn;left;lia.
     * destruct x;[right|];exact F.
   + destruct x;cbn [strip In];split;try (intuition lia);intros;specialize (others k H);tauto.
Qed.

Lemma small v : tpreds 5 v<>[] -> v<64.
Proof. intro H;pose proof (tpreds_cases 5 v H) as [[A B] _];exact B. Qed.
Lemma agrees v : v<100 -> laid v=tpreds 5 v.
Proof. intro H;unfold laid;apply Nat.ltb_lt in H;rewrite H;auto. Qed.
Lemma same_inputs C X u v : tpreds 5 v<>[] ->
 sameb X (C++strip 100 u) ->
 forall x,In x (tpreds 5 v) -> (covered laid X x <-> covered (tpreds 5) C x).
Proof.
 intros H I x A.
 assert (x<100).
 { destruct (tpreds_cases 5 v H) as [_ [[L E]|[_ E]]];rewrite E in A;cbn in A;
   change (v<32) in L || idtac;intuition lia. }
 unfold covered;rewrite (agrees x H0),(I x),in_app_iff.
 assert (~In x (strip 100 u)) by (intro Y;apply strip_range in Y;lia);tauto.
Qed.

Lemma tree_in_layout {cap:nat} C X u m D w :
 gmstep (tpreds 5) cap C m D w -> tidy 5 C -> NoDup X ->
 sameb X (C++strip 100 u) -> length D+load u<=cap ->
 exists Y,gmstep laid cap X m Y w /\ sameb Y (D++strip 100 u).
Proof.
 intros move clean N I room.
 destruct move as [C v B F guard space|C v V guard|C v V [x [A absent]]].
 - pose proof (small v B).
   exists (v::X);split;[|apply sameb_cons;exact I].
   constructor.
   + rewrite agrees by lia;auto.
   + rewrite (I v),in_app_iff;intros [L|L];[auto|apply strip_range in L;lia].
   + rewrite agrees by lia;intros x A;apply (same_inputs C X u v B I x A),guard,A.
   + pose proof (sameb_length _ _ N I) as L. rewrite app_length,strip_length in L;cbn [length] in room;lia.
 - pose proof (proj2 clean v V) as B. pose proof (small v B).
   exists (del v X);split.
   + constructor;[apply (I v),in_or_app;auto|].
     rewrite agrees by lia;intros x A;apply (same_inputs C X u v B I x A),guard,A.
   + intro k. rewrite in_del,(I k),!in_app_iff,in_del.
     assert (~In v (strip 100 u)) by (intro Y;apply strip_range in Y;lia);intuition congruence.
 - pose proof (proj2 clean v V) as B. pose proof (small v B).
   exists (del v X);split.
   + constructor;[apply (I v),in_or_app;auto|].
     exists x;rewrite agrees by lia;split;auto. rewrite (same_inputs C X u v B I x A);exact absent.
   + intro k. rewrite in_del,(I k),!in_app_iff,in_del.
     assert (~In v (strip 100 u)) by (intro Y;apply strip_range in Y;lia);intuition congruence.
Qed.

Lemma stem_in_layout {cap:nat} C X u v :
 toggle (held C) u v -> tidy 5 C -> NoDup X ->
 sameb X (C++strip 100 u) -> length C+load v<=cap ->
 exists m Y,gmstep laid cap X m Y 0 /\ sameb Y (C++strip 100 v).
Proof.
 intros T clean N I room.
 destruct (changing _ _ _ T 100) as (L&j&J&feed&bit&other).
 assert (off:~In j C) by (intro E;pose proof (small j (proj2 clean j E));lia).
 assert (need:laid j<>[] /\ (forall x,In x (laid j) -> covered laid X x)).
 { unfold laid at 1 2. assert ((j<?100)=false) as K by (apply Nat.ltb_ge;lia);rewrite K.
   destruct feed as [[-> A]|[lt A]].
   - split;[discriminate|]. intros x [<-|[]]. right;apply (I 1),in_or_app;left. apply memb_spec;exact A.
   - assert ((j=?100)=false) as E by (apply Nat.eqb_neq;lia);rewrite E.
     split;[discriminate|]. intros x [<-|[]];right;apply (I _),in_or_app;auto. }
 assert (new:In j (C++strip 100 v) <-> ~ In j X) by
   (rewrite in_app_iff,(I j),in_app_iff;tauto).
 assert (others:forall k,k<>j -> (In k (C++strip 100 v) <-> In k X)).
 { intros k K;rewrite (I k),!in_app_iff,(other k K);tauto. }
 destruct (in_dec Nat.eq_dec j X) as [down|up].
 - exists (Unplace j),(del j X);split;[constructor;tauto|].
   intro k;rewrite in_del. destruct (Nat.eq_dec k j) as [->|K];[tauto|rewrite others by auto;tauto].
 - assert (rel:sameb (j::X) (C++strip 100 v)).
   { intro k;cbn [In]. destruct (Nat.eq_dec k j) as [->|K];[tauto|rewrite others by auto;intuition congruence]. }
   exists (Place j),(j::X);split;[|exact rel]. constructor;try tauto.
   pose proof (sameb_length _ _ (NoDup_cons _ up N) rel) as size.
   rewrite app_length,strip_length in size;cbn [length] in size;lia.
Qed.

Lemma advance {cap:nat} C m D w :
 gmstep (tpreds 5) cap C m D w -> tidy 5 C -> length C<=cap ->
 tidy 5 D /\ length D<=cap.
Proof.
 intros H T L. assert (P:gplay (tpreds 5) cap C [m] (w+0) D)
   by (econstructor;[exact H|constructor]).
 split;[eapply TwoGuards.tidy_run|eapply LastPennyFloor.segment_end_space];eassumption.
Qed.

Lemma tree_first C ms w D :
 gplay (tpreds 5) 7 C ms w D -> tidy 5 C -> length C<=7 ->
 forall X, NoDup X -> sameb X C ->
 exists Y, gplay laid 7 X ms w Y /\ sameb Y D.
Proof.
 induction 1 as [C|C m B k ms w D H R IH];intros T L X N I.
 - exists X;split;[constructor|auto].
 - destruct (advance _ _ _ _ H T L) as [good size].
   destruct (tree_in_layout C X [] m B k H T N
     ltac:(cbn [strip];rewrite app_nil_r;exact I) ltac:(cbn [load];lia)) as (Z&step&J).
   cbn [strip] in J;rewrite app_nil_r in J.
   destruct (IH good size Z (gmstep_nodup _ _ _ _ _ _ step N) J) as (Y&G&E).
   exists Y;split;[econstructor;eassumption|exact E].
Qed.

Lemma stem_last C u :
 finish 5 C u -> length u=31 -> tidy 5 C -> length C+load u<=7 ->
 forall X, NoDup X -> sameb X (C++strip 100 u) ->
 exists ms Y, gplay laid 7 X ms 0 Y /\ In 130 Y.
Proof.
 induction 1 as [C u H|C D m u H size tail IH|C u v H size tail IH];
 intros U T L X N I.
 - exists [],X;split;[constructor|]. apply (I 130),in_or_app;right.
   pose proof (strip_top u 100 (held C) H ltac:(intro E;rewrite E in U;discriminate)) as goal.
   rewrite U in goal;exact goal.
 - destruct (tree_in_layout _ _ _ _ _ _ H T N I size) as (Z&P&J).
   destruct (advance _ _ _ _ H T ltac:(lia)) as [good bound].
   destruct (IH U good size Z (gmstep_nodup _ _ _ _ _ _ P N) J) as (ms&Y&G&E).
   exists (m::ms),Y;split;[eapply gplay_cons with (w:=0) (M:=0);eassumption|auto].
 - destruct (stem_in_layout _ _ _ _ H T N I size) as (m&Z&P&J).
   destruct (changing _ _ _ H 100) as [same _].
   destruct (IH ltac:(lia) T size Z (gmstep_nodup _ _ _ _ _ _ P N) J) as (ms&Y&G&E).
   exists (m::ms),Y;split;[eapply gplay_cons with (w:=0) (M:=0);eassumption|auto].
Qed.
