(* Chapter 22. The query game on a finite strip. A board has no bit zero.
   The intermediate price is a dimension bound, not a bound on time. *)
From Coq Require Import List Arith Lia NArith Bool.
Require Import ch22_mixexact.
Import ListNotations.

Definition inside n (v : N) := forall k, tb v k = true -> 1 <= k <= n.
Definition fits p n X := canonical X /\ length X <= p /\
  forall k, touch X k -> 1 <= k <= n.

Inductive walk (p n : nat) : list N -> list N -> Prop :=
| stay X : fits p n X -> walk p n X X
| tick k X Y : k <= n -> fits p n X -> fits p n Y -> query_at k X Y -> walk p n X Y
| join X Y Z : walk p n X Y -> walk p n Y Z -> walk p n X Z.

Lemma ends p n X Y : walk p n X Y -> fits p n X /\ fits p n Y.
Proof. induction 1; tauto. Qed.

Lemma backwards p n X Y : walk p n X Y -> walk p n Y X.
Proof.
  induction 1.
  - now apply stay.
  - eapply tick; [eassumption|eassumption|eassumption|].
    destruct H2 as [a [b c]]. split; [assumption|]. split.
    + intro v. symmetry. apply b.
    + intros h. specialize (c h). tauto.
  - eapply join; eassumption.
Qed.

Lemma widen p n P m X : fits p n X -> p<=P -> n<=m -> fits P m X.
Proof.
  intros [a [b c]] u v. split; [assumption|]. split; [lia|].
  intros k h. specialize (c k h). lia.
Qed.

Lemma more p n P m X Y : walk p n X Y -> p<=P -> n<=m -> walk P m X Y.
Proof.
  intros w u v. induction w.
  - apply stay. eapply widen; eassumption.
  - apply (tick _ _ k); [lia| | |assumption]; eapply widen; eassumption.
  - eapply join; eassumption.
Qed.

Lemma put p n X y : fits p n X -> inside n y -> fits (S p) n (ins y X).
Proof.
  intros [c [r b]] h. split; [now apply canonical_ins|].
  split; [pose proof (length_ins_le y X); lia|].
  intros k t. apply touch_ins in t. destruct t; auto.
Qed.

Lemma carry_query k X Y y : canonical X -> canonical Y -> query_at k X Y ->
  query_at k (ins y X) (ins y Y).
Proof.
  intros cx cy [lo [eq g]]. split; [exact lo|]. split.
  - rewrite ins_comm by assumption. rewrite (ins_comm (e k) y Y cy).
    intro v. rewrite !span_ins. unfold same in eq.
    specialize (eq v) as h. specialize (eq (N.lxor v y)) as h'.
    rewrite !span_ins in h,h'. tauto.
  - intro a. destruct (g a). split; apply sub_ins; assumption.
Qed.

Lemma carry p n X Y y : walk p n X Y -> inside n y ->
  walk (S p) n (ins y X) (ins y Y).
Proof.
  intros w h. induction w as [X f|k X Y l x t g|X Y Z u a v b].
  - apply stay; now apply put.
  - apply (tick _ _ k); [exact l|now apply put|now apply put|].
    exact (carry_query k X Y y (proj1 x) (proj1 t) g).
  - eapply join; eassumption.
Qed.

Lemma point n k : 1<=k<=n -> inside n (e k).
Proof. intros h j b. rewrite tb_e in b. apply Nat.eqb_eq in b. lia. Qed.

Lemma swap p n X y k : fits p n X -> inside n y -> 1<=k<=n -> gate X k ->
  walk (S p) n (ins y X) (ins (N.lxor y (e k)) X).
Proof.
  intros f v r g. apply (tick _ _ k); [lia|now apply put| |apply a_swap_is_a_query; tauto].
  apply put; [assumption|]. intros j b. rewrite tb_xor in b.
  destruct (tb y j) eqn:d; [auto|]. apply (point n k r j). exact b.
Qed.

Definition anchor X j := j = 0 \/ span X (e j).

Lemma step_on p n X k : fits p n X -> 1<=k<=n -> gate X k ->
  walk (S p) n X (ins (e k) X).
Proof.
  intros f b g. pose proof (swap p n X 0%N k f
    (fun j h => ltac:(rewrite tb_0 in h; discriminate)) b g) as h.
  rewrite ins_zero, N.lxor_0_l in h. exact h.
Qed.

(* To reach beyond the halfway square, first leave just that square
   beside the old board. Running the approach backwards frees all
   the other places. This also works if a new row is dependent. *)
Lemma ladder f : forall p n X j s, fits p n X -> length X + f <= p ->
  anchor X j -> j+s<=n -> s<2^f ->
  exists B, walk p n X B /\ anchor B (j+s).
Proof.
  induction f as [|f ih]; intros p n X j s fx room a h b.
  - simpl in b. replace (j+s) with j by lia. exists X; split; [now apply stay|assumption].
  - destruct p as [|p]; [lia|].
    assert (fx' : fits p n X).
    { destruct fx as [c [_ v]]. split; [assumption|]. split; [lia|assumption]. }
    destruct (lt_dec s (2^f)) as [short|far].
    + apply ih; try assumption; lia.
    + pose proof (pow2_pos f) as pos. set (k:=j+2^f).
      assert (bounds : 1<=k<=n) by (unfold k; lia).
      destruct (ih p n X j (2^f-1) fx' ltac:(lia) a ltac:(lia) ltac:(lia))
        as [B [w pin]].
      assert (g : gate B k).
      { unfold anchor in pin. unfold gate,k. replace (j+2^f-1) with (j+(2^f-1)) by lia.
        destruct pin; [left; lia|now right]. }
      pose proof (step_on p n B k (proj2 (ends _ _ _ _ w)) bounds g) as add.
      pose proof (carry p n B X (e k) (backwards _ _ _ _ w) (point _ _ bounds)) as undo.
      assert (prefix : walk (S p) n X (ins (e k) X)).
      { eapply join; [eapply more; [exact w|lia|lia]|]. eapply join; eassumption. }
      rewrite pow2_S in b.
      destruct (ih (S p) n (ins (e k) X) k (s-2^f) (put _ _ _ _ fx' (point _ _ bounds))
        ltac:(pose proof (length_ins_le (e k) X); lia) (or_intror (span_ins_self _ _))
        ltac:(unfold k; lia) ltac:(lia)) as [D [finish ok]].
      replace (k+(s-2^f)) with (j+s) in ok by (unfold k; lia).
      exists D. split; [eapply join; eassumption|assumption].
Qed.

Lemma accessible p n X k : fits p n X -> 1<=k -> k<=n+1 ->
  freeb p X k = true -> exists B, walk p n X B /\ gate B k.
Proof.
  intros f lo hi r.
  assert (a : exists j, anchor X j /\ j < k <= j + 2^ff p X).
  { unfold freeb in r. apply orb_true_iff in r. destruct r as [b|b].
    - apply Nat.leb_le in b. exists 0. split; [left; reflexivity|lia].
    - apply existsb_exists in b. destruct b as [j [hj b]].
      apply andb_true_iff in b. destruct b as [l u].
      apply Nat.ltb_lt in l. apply Nat.leb_le in u.
      exists j. split; [right; apply (pure_spec _ _ (proj1 f)); assumption|lia]. }
  destruct a as [j [a bounds]].
  destruct (ladder (ff p X) p n X j (k-1-j) f
    ltac:(unfold ff; pose proof (proj1 (proj2 f)); lia) a ltac:(lia) ltac:(lia))
    as [B [w pin]].
  replace (j+(k-1-j)) with (k-1) in pin by lia.
  exists B. split; [assumption|]. destruct pin; [left; lia|now right].
Qed.

Lemma frozen_fits p n X : fits p n X -> fits p n (fr p X).
Proof.
  intros [c [s b]]. split; [apply canonical_fr|].
  split; [pose proof (length_fr p X c); lia|].
  intros k h; apply b; now apply touch_fr in h.
Qed.

Lemma gate_at_top p n X k : fits p n X -> 1<=k<=n -> k-1<=reach p X ->
  top X < k -> exists B, walk p n X B /\ gate B k.
Proof.
  intros f b r u. apply accessible; try assumption; try lia.
  apply freeb_top; [|lia]. destruct (pures X) as [|j l] eqn:d; [simpl; lia|].
  pose proof (maxl_in (j::l) ltac:(discriminate)) as i. rewrite <- d in i.
  rewrite <- d. pose proof (pures_le_top _ _ (proj1 f) i); lia.
Qed.

Lemma toggle p n X Y v k : walk p n X Y -> inside n v -> 1<=k<=n -> gate Y k ->
  walk (S p) n (ins v X) (ins (N.lxor v (e k)) X).
Proof.
  intros w i b g. eapply join; [exact (carry _ _ _ _ v w i)|].
  eapply join; [exact (swap p n Y v k (proj2 (ends _ _ _ _ w)) i b g)|].
  apply backwards. apply carry; [exact w|]. intros j h.
  rewrite tb_xor in h. destruct (tb v j) eqn:d; [auto|]. exact (point n k b j h).
Qed.

(* Change the differing coordinates one at a time; each temporary
   trip starts and ends on X, with just one extra row carried. *)
Lemma change_free p n X : fits p n X -> forall m u v, m<=n -> inside n u -> inside n v ->
  (forall k, tb u k <> tb v k -> k<=m /\ freeb p X k = true) ->
  walk (S p) n (ins u X) (ins v X).
Proof.
  intros f m. induction m as [|m ih]; intros u v le i j dif.
  - assert (u=v).
    { apply vext. intro k. destruct (Bool.bool_dec (tb u k) (tb v k)) as [e'|e']; [exact e'|].
      destruct (dif k e') as [z _]. destruct (tb u k) eqn:h, (tb v k) eqn:b; try congruence.
      + specialize (i k h); lia.
      + specialize (j k b); lia. }
    subst v. apply stay. now apply put.
  - destruct (Bool.bool_dec (tb u (S m)) (tb v (S m))) as [eq|neq].
    + apply ih; try assumption; [lia|].
      intros k h. specialize (dif k h). destruct (Nat.eq_dec k (S m)); [congruence|].
      split; [lia|tauto].
    + destruct (accessible p n X (S m) f ltac:(lia) ltac:(lia) (proj2 (dif _ neq)))
        as [B [w g]].
      eapply join; [exact (toggle _ _ _ _ u (S m) w i ltac:(lia) g)|].
      apply ih; [lia| |assumption|].
      * intros k h. rewrite tb_xor,tb_e in h. destruct (Nat.eqb_spec k (S m)); [lia|].
        rewrite xorb_false_r in h. auto.
      * intros k h. rewrite tb_xor,tb_e in h. destruct (Nat.eqb_spec k (S m)).
        -- subst k. destruct (tb u (S m)), (tb v (S m)); simpl in *; congruence.
        -- rewrite xorb_false_r in h. specialize (dif _ h). split; [lia|tauto].
Qed.

Theorem descend p n X : fits p n X -> walk p n X (fr p X).
Proof.
  remember (sz X) as r. revert p X Heqr.
  induction r as [r ih] using lt_wf_ind. intros p [|v X] szX f.
  - rewrite fr_nil. now apply stay.
  - destruct f as [c [slots low]]. destruct p as [|p]; [simpl in slots; lia|].
    assert (i : inside n v).
    { intros k b. apply low. exists v. split; [apply span_in; now left|exact b]. }
    pose proof (canonical_tl _ _ c) as cx.
    assert (fx : fits p n X).
    { split; [assumption|]. split; [simpl in slots; lia|].
      intros k t. apply low. now apply touch_tl. }
    pose proof (sz_tl _ _ c) as lt.
    pose proof (ih (sz X) ltac:(lia) p X eq_refl fx) as tail.
    pose proof (frozen_fits _ _ _ fx) as fit.
    pose proof (low _ (touch_top _ _ c)) as bounds.
    rewrite (fr_cons_S _ _ _ c).
    destruct (lead v - 1 <=? reach p (fr p X)) eqn:d.
    + apply Nat.leb_le in d.
      assert (top (fr p X) < lead v).
      { destruct (fr p X) as [|b B] eqn:E; [simpl;lia|].
        simpl. eapply fr_members_lt; [exact cx|simpl in lt; lia|rewrite E;now left]. }
      destruct (gate_at_top p n _ _ fit bounds d H) as [Y [go g]].
      eapply join with (Y:=pia (v::X)).
      * rewrite (pia_cons _ _ c), (cons_as_ins _ _ c).
        rewrite (clr_as_xor _ _ (lead_bit _ (proj1 (canonical_hd _ _ c)))).
        exact (toggle p n X Y v _ (join _ _ _ _ _ tail go) i bounds g).
      * eapply ih; [rewrite szX; apply sz_pia;assumption|reflexivity|].
        split; [apply canonical_pia|]. split; [eapply Nat.le_trans; [apply length_pia|assumption]|].
        intros k t. apply low. apply touch_pia in t. tauto.
    + rewrite (cons_as_ins _ _ c) at 1.
      eapply join; [exact (carry _ _ _ _ v tail i)|].
      apply (change_free p n _ fit n); [lia|exact i| |].
      * intros k b. rewrite tb_ldiff in b. apply andb_true_iff in b. apply i; tauto.
      * intros k h. rewrite tb_ldiff,tb_freem in h.
        destruct (tb v k) eqn:e', (freeb p (fr p X) k); simpl in h; try congruence.
        specialize (i k e'). split; [lia|reflexivity].
Qed.

Lemma localize p n X m : fits p n X -> top X <= m -> fits p m X.
Proof.
  intros [c [b h]] le. split; [assumption|]. split; [assumption|].
  intros k t. specialize (h k t). pose proof (touch_le_top _ _ c t). lia.
Qed.

Theorem free_predecessor p n X k : fits p n X -> 2<=k<=n+1 ->
  freeb p (fr p X) k=true ->
  exists B, walk p (Nat.max (top (fr p X)) (k-1)) (fr p X) B /\ whole B (k-1).
Proof.
  intros f b h.
  destruct (accessible p (Nat.max (top (fr p X)) (k-1)) _ k
    (localize p n _ _ (frozen_fits _ _ _ f) (Nat.le_max_l _ _)) ltac:(lia) ltac:(lia) h)
    as [B [w [one|g]]]; [lia|].
  exists B. now split.
Qed.

Theorem stable p n X Y : walk p n X Y -> fr p X = fr p Y.
Proof.
  induction 1 as [X f|k X Y b x y step|X Y Z u a v d]; [reflexivity| |congruence].
  destruct (query_split k X Y (proj1 x) (proj1 y) step) as [eq|(W & r & c & g & l & h)].
  - now subst Y.
  - subst X Y. apply a_query_keeps_the_frozen_part; [assumption|exact (proj1 step)|
      assumption|exact (proj1 (proj2 x))|exact (proj1 (proj2 y))].
Qed.

Theorem normal p n X Y : fits p n X -> fits p n Y ->
  (walk p n X Y <-> fr p X = fr p Y).
Proof.
  intros x y. split; [apply stable|]. intros h.
  eapply join; [exact (descend _ _ _ x)|]. rewrite h. apply backwards. now apply descend.
Qed.

Theorem blank p n X : fits p n X -> (walk p n [] X <-> fr p X=[]).
Proof.
  intro f. assert (e : fits p n []).
  { split; [apply canonical_nil|]. split; [simpl;lia|].
    intros k h. exfalso. exact (no_touch_nil _ h). }
  rewrite (normal _ _ _ _ e f), fr_nil. split; now symmetry.
Qed.

Theorem ceiling p n X Y k : walk p n X Y -> whole Y k -> k <= reach p (fr p X).
Proof.
  intros w a. rewrite (stable _ _ _ _ w).
  destruct (ends _ _ _ _ w) as [_ [c [b _]]].
  exact (proj1 (whole_answers_are_inside_the_reach _ _ _ c b a)).
Qed.

Theorem attain p n X : fits p n X -> 1<=reach p (fr p X)<=n ->
  exists B, walk p n X B /\ whole B (reach p (fr p X)).
Proof.
  intros x r. destruct (accessible p n _ (reach p (fr p X)+1) (frozen_fits _ _ _ x)
    ltac:(lia) ltac:(lia) (freeb_reach_succ p (fr p X)))
    as [B [w [h|g]]]; [lia|].
  exists B. split; [exact (join _ _ _ _ _ (descend _ _ _ x) w)|].
  replace (reach p (fr p X)+1-1) with (reach p (fr p X)) in g by lia. exact g.
Qed.

Theorem spare p n X : fits p n X -> fr (S p) X = fr (S p) (fr p X).
Proof.
  intro f. apply (stable (S p) n). eapply more; [exact (descend _ _ _ f)|lia|lia].
Qed.

Theorem descend_tight p n X : fits p n X -> walk p (top X) X (fr p X).
Proof. intro f. apply descend. exact (localize _ _ _ _ f (Nat.le_refl _)). Qed.

Theorem reach_tight p n X : fits p n X -> 1<=reach p (fr p X)<=n ->
  exists B, walk p (Nat.max (top (fr p X)) (reach p (fr p X))) (fr p X) B /\
    whole B (reach p (fr p X)).
Proof.
  intros f b. pose proof (free_predecessor _ _ _ (reach p (fr p X)+1) f
    ltac:(lia) (freeb_reach_succ _ _)) as h.
  replace (reach p (fr p X)+1-1) with (reach p (fr p X)) in h by lia. exact h.
Qed.

(* A single register can move between blank and 1. A second
   coordinate in a one-row strip is in another component. *)
Lemma unit_fits k n : 1<=k<=n -> fits 1 n (ins (e k) []).
Proof.
  intro b. apply (put 0); [|now apply point].
  split; [apply canonical_nil|]. split; [simpl;lia|].
  intros i t. exfalso. exact (no_touch_nil i t).
Qed.

Example two_components :
  walk 1 2 [] (ins (e 1) []) /\ ~ walk 1 2 [] (ins (e 2) []).
Proof.
  split; rewrite blank by (apply unit_fits; lia); vm_compute; congruence.
Qed.

(* A whole answer can appear on a free walk. Could it itself be the
   certification indicator in a faithful zero-price implementation?
   Both directions of the walk are needed to rule out a fall as well. *)
Require Import UniversalCertificationCost.
Section Reading.
Variable p n : nat.
Variable C : CertificationSystem.
Variable encode : list N -> cs_state C.
Hypothesis implement : forall k X Y, k <= n -> fits p n X -> fits p n Y ->
  query_at k X Y -> exists i, cs_cost C i = 0 /\ cs_step C (encode X) i = encode Y.

Lemma no_raise X Y : walk p n X Y ->
  cs_cert C (encode X) = false -> cs_cert C (encode Y) = false.
Proof.
  induction 1; [auto| |auto].
  intro start_false. destruct (implement k X Y H H0 H1 H2) as [i [fee e]].
  destruct (cs_cert C (encode Y)) eqn:q; auto. rewrite <- e in q.
  pose proof (cs_cert_costs C _ _ start_false q). lia.
Qed.

Theorem frozen_reading X Y : fits p n X -> fits p n Y -> fr p X = fr p Y ->
  cs_cert C (encode X) = cs_cert C (encode Y).
Proof.
  intros x y same. apply (proj2 (normal _ _ _ _ x y)) in same.
  destruct (cs_cert C (encode X)) eqn:a, (cs_cert C (encode Y)) eqn:b; auto.
  - pose proof (no_raise _ _ (backwards _ _ _ _ same) b). congruence.
  - pose proof (no_raise _ _ same a). congruence.
Qed.
End Reading.

(* Four places. Dropping one dimension may increase the reach
   by twice the ordinary step, even though the global wall holds. *)
Definition pair := [N.lxor (e 8) (e 19); e 15].
Definition line := [N.lxor (e 8) (e 19)].

Example one_mark :
  canonical pair /\ canonical line /\ sub line pair /\
  length pair = S (length line) /\ length pair <= 4 /\
  fr 4 pair = [e 15; e 8] /\ fr 4 [e 8] = [] /\
  fr 4 line = [e 19] /\ reach 4 (fr 4 pair) = 18 /\
  reach 4 (fr 4 line) = 26 /\
  reach 4 (fr 4 line) = reach 4 (fr 4 pair) + 2 * 2^(4-2).
Proof.
  assert (a : canonical pair) by (change (canonical (canon pair)); apply canonical_canon).
  assert (b : canonical line) by (change (canonical (canon line)); apply canonical_canon).
  split; [exact a|]. split; [exact b|]. split.
  - intros v h. eapply span_mono; [|exact h]. unfold line, pair, incl.
    simpl. tauto.
  - vm_compute. repeat split; try lia.
Qed.
