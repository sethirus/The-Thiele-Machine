(** Translate the two-mark walk to a true height-five tree and a long
    unary strip. Even a voluntarily paid lift costs at most one mark. *)
From Coq Require Import Arith List Lia Bool.
Require Import ch22_toll Track Layout Projection Mixed.
Import ListNotations.

Lemma dropped u v : wipe u v -> forall i,
 length v=length u /\ exists j, i<=j /\ In j (strip i u) /\
 forall x, In x (strip i v) <-> In x (strip i u) /\ x<>j.
Proof.
 induction 1 as [u|b u v T IH];intros i.
 - split;[auto|]. exists i. split;[lia|]. split;[left;auto|].
   intros x;cbn [strip In]. pose proof (strip_range u (S i) x);intuition lia.
 - destruct (IH (S i)) as (L&j&J&I&E).
   split;[cbn;lia|]. exists j;split;[lia|]. split;[destruct b;[right|];auto|].
   intro x;specialize (E x). destruct b;cbn [strip In];intuition lia.
Qed.

Lemma perform_drop C X u v :
 wipe u v -> tidy 5 C -> sameb X (C++strip 100 u) ->
 exists m Y k,gmstep laid 7 X m Y k /\ sameb Y (C++strip 100 v) /\ k<=1.
Proof.
 intros W T A. destruct (dropped _ _ W 100) as (_&j&J&I&E).
 assert (down:In j X) by (apply A,in_or_app;right;auto).
 assert (fresh:~In j C) by (intro K;pose proof (small j (proj2 T j K));lia).
 assert (B:sameb (del j X) (C++strip 100 v)).
 { intro x;rewrite in_del,(A x),!in_app_iff,(E x);intuition congruence. }
 assert (test:forall x, {covered laid X x}+{~covered laid X x}).
 { intro x;unfold covered. destruct (list_eq_dec Nat.eq_dec (laid x) []),
    (in_dec Nat.eq_dec x X);tauto. }
 destruct (Forall_dec (covered laid X) test (laid j)) as [all|fail].
 - exists (Unplace j),(del j X),0;split;[constructor;[auto|apply Forall_forall;auto]|auto].
 - assert (missing:exists x,In x (laid j) /\ ~covered laid X x).
   { revert fail. generalize (laid j). induction l as [|x l IH];intro F;[exfalso;apply F;constructor|].
     destruct (test x) as [yes|no].
     - destruct IH as (y&Y&M);[intro K;apply F;constructor;auto|exists y;split;[right|];auto].
     - exists x;split;[left|];auto. }
   exists (Merge j),(del j X),1;split;[constructor;auto|auto].
Qed.

Lemma put_on_board C u k D v : moves 5 C u k D v ->
 tidy 5 C -> length C+load u<=7 ->
 forall X,NoDup X -> sameb X (C++strip 100 u) ->
 exists ms w Y,gplay laid 7 X ms w Y /\ w<=k /\ sameb Y (D++strip 100 v).
Proof.
 induction 1 as [C u|C u m B j r D v step size rest IH|
     C u t r D v tick size rest IH|C u t r D v tick size rest IH];
 intros T L X N I.
 - exists [],0,X;split;[constructor|auto].
 - destruct (tree_in_layout _ _ _ _ _ _ step T N I size) as (Z&P&J).
   destruct (advance _ _ _ _ step T ltac:(lia)) as [good bound].
   destruct (IH good size Z (gmstep_nodup _ _ _ _ _ _ P N) J) as (ms&w&Y&G&low&E).
   exists (m::ms),(j+w),Y;split;[econstructor;eassumption|split;[lia|exact E]].
 - destruct (stem_in_layout _ _ _ _ tick T N I size) as (m&Z&P&J).
   destruct (IH T size Z (gmstep_nodup _ _ _ _ _ _ P N) J) as (ms&w&Y&G&low&E).
   exists (m::ms),(0+w),Y;split;[econstructor;eassumption|split;[lia|exact E]].
 - destruct (perform_drop _ _ _ _ tick T I) as (m&Z&j&P&J&B).
   destruct (IH T size Z (gmstep_nodup _ _ _ _ _ _ P N) J) as (ms&w&Y&G&low&E).
   exists (m::ms),(j+w),Y;split;[econstructor;eassumption|split;[lia|exact E]].
Qed.

Lemma line_length h C u k D v :
 moves h C u k D v -> length u=length v.
Proof.
 induction 1;auto.
 - pose proof (proj1 (changing _ _ _ H 1));lia.
 - pose proof (proj1 (dropped _ _ H 1));lia.
Qed.

Lemma climbed k : 146<=k -> forall ms w D,
 gplay laid 7 [] ms w D -> In k D ->
 exists a t X, gplay laid 7 [] a t X /\ t<=w /\ In 146 X.
Proof.
 intro lower. induction lower as [|k L IH];intros ms w D G I.
 - exists ms,w,D;auto.
 - assert (place:In (Place (S k)) ms).
   { assert (need:forall C ms w D,gplay laid 7 C ms w D -> In (S k) D ->
       In (S k) C \/ In (Place (S k)) ms).
     { intros C a z X A. induction A;intro J;[auto|].
       destruct (IHA J) as [K|K];[|right;right;exact K].
       destruct H;[destruct K as [->|K];[right;left|left];auto|
       apply in_del in K;tauto|apply in_del in K;tauto]. }
     destruct (need _ _ _ _ G I);[contradiction|auto]. }
   apply in_split in place as (a&b&->).
   destruct (gplay_at_place _ _ _ _ _ _ _ _ G) as (s&B&P&cost&_&ready).
   assert (chain:forall n,146<=n -> laid n=[n-1]).
   { intros n H;unfold laid. rewrite (proj2 (Nat.ltb_ge n 100) ltac:(lia)),
       (proj2 (Nat.eqb_neq n 100) ltac:(lia));auto. }
   assert (heldK:In k B).
   { destruct (ready k ltac:(rewrite chain by lia;left;lia)) as [bad|heldK];auto.
     rewrite chain in bad by lia;discriminate. }
   destruct (IH a s B P heldK) as (c&t&X&R&B0&hit).
   exists c,t,X;split;[exact R|split;[lia|exact hit]].
Qed.

Theorem at_47 : play_to 5 62 2 ->
 exists ms w D, gplay laid 7 [] ms w D /\ w<=2 /\ In 146 D.
Proof.
 intros (a&w&C&k&D&v&G&R&M&budget&target).
 assert (empty:tidy 5 []) by (split;[constructor|intros x []]).
 destruct (tree_first _ _ _ _ G empty (Nat.le_0_l _) [] (NoDup_nil _) (sameb_refl []))
   as (X&P&I).
 pose proof (TwoGuards.tidy_run _ _ _ _ _ _ G empty) as good.
 pose proof (LastPennyFloor.segment_end_space _ _ _ _ _ _ G (Nat.le_0_l _)) as size.
 destruct (put_on_board _ _ _ _ _ M good ltac:(rewrite empty_load;lia)
   X (gplay_nodup _ _ _ _ _ _ P (NoDup_nil _))
   ltac:(rewrite strip_empty,app_nil_r;exact I)) as (b&z&Y&Q&Z&J).
 pose proof (FastConstruction.gjoin _ _ _ _ _ _ _ _ _ P Q) as both.
 pose proof (line_length _ _ _ _ _ _ M) as len;rewrite repeat_length in len.
 assert (last:In 161 Y).
 { apply J,in_or_app;right. pose proof (strip_top _ 100 _ target
     ltac:(intro E;rewrite E in len;discriminate)) as hit.
   rewrite <-len in hit;exact hit. }
 destruct (climbed 161 ltac:(lia) _ _ _ both last) as (ms&r&B&run&cost&hit).
 exists ms,r,B;split;[exact run|split;[lia|auto]].
Qed.
Print Assumptions at_47.
