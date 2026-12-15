(* SCOPE NOTE: standalone proof scope. Local gap estimate for T7.
   The imported play charges a Merge only with its left neighbour missing. *)
From Coq Require Import List Arith Bool Lia Sorting.Sorted.
Require Import ch22_toll.
Import ListNotations.

Fixpoint marks (ms:list move) :=
  match ms with
  | [] => []
  | Merge k :: r => k :: marks r
  | _ :: r => marks r
  end.

Lemma mark_count sp c ms m d : play sp c ms m d -> length (marks ms) = m.
Proof. induction 1; [reflexivity|]. destruct H; simpl; lia. Qed.

(* Without a second placement, a survivor already passed must still be down.
   So must x if x+1 is down now and comes off for free later. *)
Lemma forced sp c ms m d : play sp c ms m d ->
  forall f x, rps f ms = 0 -> 1<=x<=f ->
  (In x d \/ (In (S x) c /\ ~In (S x) d /\ ~In (S x) (marks ms))) -> In x c.
Proof.
  intro P. induction P as [c|c u e w ms m d H P I]; intros f x R X A.
  - tauto.
  - destruct H as [c k K U B L|c k K B|c k K L B]; simpl in R,A.
    + destruct (Nat.leb_spec k f); [lia|].
      assert (T:In x (ins k c)).
      { apply (I (Nat.max f k) x); [lia|lia|]. rewrite in_ins. tauto. }
      apply in_ins in T. intuition lia.
    + destruct (Nat.eq_dec (S x) k) as [E|E].
      * subst k. destruct B as [B|B]; [lia|]. rewrite Nat.sub_1_r in B. exact B.
      * assert (T:In x (del k c)).
        { apply (I f x); [lia|lia|]. rewrite in_del. tauto. }
        apply in_del in T. tauto.
    + assert (T:In x (del k c)).
      { apply (I f x); [lia|lia|]. rewrite in_del. intuition congruence. }
      apply in_del in T. tauto.
Qed.

(* Stop at the placement of z, preserving the suffix and its actual marks. *)
Lemma stop sp c ms m d : play sp c ms m d ->
  forall f z, good sp c -> bounded c f -> rps f ms = 0 -> f < z <= frs f ms ->
  exists b r t, good sp b /\ play sp b r t d /\ rps z r = 0 /\
    In z b /\ (1<z -> In (z-1) b) /\ incl (marks r) (marks ms).
Proof.
  intro P. induction P as [c|c u e w ms m d H P I]; intros f z G B R Z.
  - simpl in Z. lia.
  - pose proof (mstep_good _ _ _ _ _ H G) as G'.
    destruct (mstep_frontier _ _ _ _ _ _ H G B) as [B' [_ E]].
    simpl in R,Z.
    destruct (le_lt_dec z (fr f u)).
    + destruct H; simpl in *; try lia.
      assert (z=k) by lia. subst z. rewrite Nat.max_r in R by lia.
      exists (ins k c),ms,m. split; [exact G'|]. split; [exact P|].
      split; [lia|]. split; [apply in_ins;auto|]. split; [|apply incl_refl].
      intro Z1. apply in_ins. right. intuition lia.
    + destruct (I (fr f u) z G' B' ltac:(lia) ltac:(lia)) as
        (b & r & t & D & J & T & N & Y & M).
      exists b,r,t. split; [exact D|]. split; [exact J|]. split; [exact T|]. split; [exact N|]. split; [exact Y|].
      unfold incl in *. intros x U. destruct u; simpl; auto.
Qed.

Lemma separate z (l:list nat) n :
  NoDup l -> (forall x, In x l -> x<z) -> NoDup (l ++ seq z n).
Proof.
  induction 1 as [|x l N D I]; intro B; simpl; [apply seq_NoDup|].
  constructor.
  - intro H. apply in_app_or in H. destruct H as [H|H]; [auto|].
    apply in_seq in H. specialize (B x (or_introl eq_refl)). lia.
  - apply I. intros y Y. apply B. right. assumption.
Qed.

(* The piece occupies [a,b). When b is placed, b itself and all
   earlier survivors are also present. A mark on a is permitted. *)
Theorem piece sp ms m d n earlier a b :
  play sp [] ms m d -> rps 0 ms = 0 -> frs 0 ms = n ->
  NoDup earlier -> incl earlier d -> (forall x, In x earlier -> x < a) ->
  0<a -> a<=b -> b<=n ->
  (forall x, a<=x<b -> ~In x d) ->
  (forall x, a<x<b -> ~In x (marks ms)) ->
  b-a <= sp-length earlier-1.
Proof.
  intros P R E D J L A B F N M. destruct (Nat.eq_dec a b); [lia|].
  destruct (stop _ _ _ _ _ P 0 b (good_empty _) (fun x Q => False_rect _ Q) R
    ltac:(lia)) as (c & r & t & G & U & V & I & W & K).
  assert (T : forall k x, a<=x -> x+k=b -> In x c).
  { induction k as [|k IH]; intros x X Y.
    - replace x with b by lia. exact I.
    - destruct (Nat.eq_dec (S x) b).
      + replace x with (b-1) by lia. apply W. lia.
      + eapply (forced _ _ _ _ _ U b x V); [lia|].
        right. split; [apply IH; lia|]. split; [apply N;lia|].
        intro H. apply (M (S x)); [lia|apply K;exact H]. }
  assert (Q:incl (earlier ++ seq a (S (b-a))) c).
  { intros x H. apply in_app_or in H. destruct H as [H|H].
    - pose proof (L x H). pose proof (J x H) as Y.
      eapply (forced _ _ _ _ _ U b x V); [|auto].
      pose proof (play_good _ _ _ _ _ P (good_empty sp)) as [_ [Z _]].
      specialize (Z x Y). lia.
    - apply in_seq in H. apply (T (b-x));lia. }
  pose proof (NoDup_incl_length (separate a earlier _ D L) Q) as C.
  rewrite app_length, seq_length in C. destruct G as [_ [_ G]]. lia.
Qed.

(* Split at a marked position. Its place goes with the piece on its
   right. The two smaller bounds can share no other mark. *)
Lemma pieces (l:list nat) a b c :
  (forall u v, a<=u -> u<=v -> v<=b ->
    (forall x, u<x<v -> ~In x l) -> v-u<=c) ->
  b-a <= (length l+1)*c.
Proof.
  remember (length l) as k. revert a b l Heqk.
  induction k using lt_wf_ind. intros a b l E U.
  destruct (le_lt_dec a b) as [L|L]; [|nia].
  destruct l as [|x l].
  - pose proof (U a b ltac:(lia) L ltac:(lia) ltac:(intros; simpl; tauto)).
    simpl. lia.
  - simpl in E. destruct (le_dec x a); [|destruct (le_dec b x)].
    1,2: assert (V : b-a <= (length l+1)*c);
      [apply (H (length l) ltac:(lia) a b l eq_refl);
       intros; apply U; try lia; intros y Y [Z|Z]; [lia|contradiction (H3 y Y)]
      |simpl; nia].
    destruct (partition (fun y=>y<?x) l) as [p q] eqn:F.
    pose proof (partition_length _ _ F) as Hlen.
    assert (P:x-a <= (length p+1)*c).
    { apply (H (length p) ltac:(lia) a x p eq_refl).
      intros u v A B C D. apply U; try lia.
      intros y Y [Z|Z]; [lia|]. apply (D y Y).
      rewrite (partition_as_filter (fun y=>y<?x) l) in F.
      inversion F; subst. apply filter_In. split; [auto|apply Nat.ltb_lt;lia]. }
    assert (Q:b-x <= (length q+1)*c).
    { apply (H (length q) ltac:(lia) x b q eq_refl).
      intros u v A B C D. apply U; try lia.
      intros y Y [Z|Z]; [lia|]. apply (D y Y).
      rewrite (partition_as_filter (fun y=>y<?x) l) in F.
      inversion F; subst. apply filter_In. split; [auto|].
      apply Bool.negb_true_iff, Nat.ltb_ge. lia. }
    nia.
Qed.

Definition strokes a b ms := filter (fun x => (a <=? x) && (x <? b)) (marks ms).

(* a is the first square after the i earlier survivors. b is the
   closing survivor. Count b too, just as in the ledger. *)
Theorem gap sp ms m d n earlier a b :
  play sp [] ms m d -> visits sp ms n -> length ms + sp = 2*n ->
  NoDup earlier -> incl earlier d -> (forall x, In x earlier -> x < a) ->
  0<a -> a<=b -> In b d ->
  (forall x, a<=x<b -> ~In x d) ->
  let i:=length earlier in let t:=length (strokes a b ms) in
  t<=m /\ S (b-a) <= (sp-i)+t*(sp-i-1).
Proof.
  intros P V E D J L A B F N i t.
  pose proof (visits_below_frontier _ _ _ _ _ P V).
  destruct (play_frontier_identity _ _ _ _ _ 0 P (good_empty sp)
    (fun x Q => False_rect _ Q)) as [Y [H1 H2]].
  pose proof (play_good _ _ _ _ _ P (good_empty sp)) as [_ [_ H3]].
  simpl length in H1.
  assert (R:rps 0 ms=0) by lia. assert (Z:frs 0 ms=n) by lia.
  assert (T:b<=n) by (specialize (Y b F); lia).
  assert (I:i<sp).
  { assert (I:incl (earlier ++ seq b 1) d).
    { intros y H4. apply in_app_or in H4. destruct H4 as [H4|H4];[auto|].
      apply in_seq in H4. replace y with b by lia. exact F. }
    pose proof (NoDup_incl_length (separate b earlier 1 D ltac:(intros y W; specialize (L y W); lia)) I) as C.
    rewrite app_length, seq_length in C. unfold i. lia. }
  split.
  - unfold t, strokes. rewrite <- (mark_count _ _ _ _ _ P). generalize (marks ms). intro l. induction l as [|x l IH]; simpl; [lia|].
    destruct ((a <=? x) && (x <? b)); simpl; lia.
  - assert (C:b-a <= (t+1)*(sp-i-1)).
    { apply pieces. intros u v X K W H4.
      eapply (piece sp ms m d n earlier u v P R Z D J); try lia.
      - intros y M. specialize (L y M). lia.
      - intros y M. apply N. lia.
      - intros y M Q. apply (H4 y M). unfold strokes. apply filter_In.
        split; [exact Q|apply Bool.andb_true_iff;split;[apply Nat.leb_le|apply Nat.ltb_lt];lia]. }
    nia.
Qed.

Example three : tri 3 + (3-1)*0 = 6.
Proof. reflexivity. Qed.
