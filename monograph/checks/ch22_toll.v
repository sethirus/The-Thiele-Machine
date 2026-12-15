(* Chapter twenty-two: pennies on a strip; the space-merge law and the linear-time law. *)

From Coq Require Import List Arith Lia Bool PeanoNat.
From Coq Require Import Sorting.Sorted.
From Coq Require Import PArith MSets.MSetPositive.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* Part 1. Configurations as strictly increasing lists of squares.     *)
(* ------------------------------------------------------------------ *)

(* Sorted insertion; an element already present is left alone. *)
Fixpoint ins (k : nat) (c : list nat) : list nat :=
  match c with
  | [] => [k]
  | x :: r => if k <? x then k :: c else if k =? x then c else x :: ins k r
  end.

(* Removal of every copy of a square. *)
Definition del (k : nat) (c : list nat) : list nat :=
  filter (fun x => negb (x =? k)) c.

Lemma in_ins : forall k c x, In x (ins k c) <-> x = k \/ In x c.
Proof.
  intros k c x; induction c as [|y r IH]; simpl.
  - split; intros [H|H]; auto.
  - destruct (k <? y) eqn:E1; simpl.
    + split; intros [H|H]; auto.
    + destruct (k =? y) eqn:E2; simpl.
      * apply Nat.eqb_eq in E2; subst.
        split; [intros H; right; exact H|intros [H|H]; [left; congruence|exact H]].
      * rewrite IH; tauto.
Qed.

Lemma in_del : forall k c x, In x (del k c) <-> In x c /\ x <> k.
Proof.
  intros k c x; unfold del; rewrite filter_In.
  rewrite negb_true_iff, Nat.eqb_neq; tauto.
Qed.

Lemma sorted_ins : forall k c, StronglySorted lt c -> StronglySorted lt (ins k c).
Proof.
  intros k c H; induction H as [|y r Hr IH Hf]; simpl.
  - constructor; constructor.
  - destruct (k <? y) eqn:E1.
    + apply Nat.ltb_lt in E1. constructor.
      * constructor; assumption.
      * constructor; [assumption|].
        rewrite Forall_forall in *; intros z Hz; specialize (Hf z Hz); lia.
    + destruct (k =? y) eqn:E2.
      * constructor; assumption.
      * apply Nat.ltb_ge in E1; apply Nat.eqb_neq in E2.
        constructor; [assumption|].
        rewrite Forall_forall in *; intros z Hz; apply in_ins in Hz.
        destruct Hz as [->|Hz]; [lia|auto].
Qed.

Lemma sorted_filter : forall (f : nat -> bool) c,
  StronglySorted lt c -> StronglySorted lt (filter f c).
Proof.
  intros f c H; induction H as [|y r Hr IH Hf]; simpl.
  - constructor.
  - destruct (f y).
    + constructor; [assumption|].
      rewrite Forall_forall in *; intros z Hz; apply filter_In in Hz; apply Hf; tauto.
    + assumption.
Qed.

Lemma sorted_del : forall k c, StronglySorted lt c -> StronglySorted lt (del k c).
Proof. intros; apply sorted_filter; assumption. Qed.

(* Two strictly increasing lists with the same members are equal. *)
Lemma sorted_ext : forall l1 l2, StronglySorted lt l1 -> StronglySorted lt l2 ->
  (forall x, In x l1 <-> In x l2) -> l1 = l2.
Proof.
  induction l1 as [|a r1 IH]; intros l2 H1 H2 E.
  - destruct l2 as [|b r2]; [reflexivity|].
    exfalso; apply (proj2 (E b)); simpl; auto.
  - destruct l2 as [|b r2].
    + exfalso; apply (proj1 (E a)); simpl; auto.
    + apply StronglySorted_inv in H1 as [S1 F1].
      apply StronglySorted_inv in H2 as [S2 F2].
      rewrite Forall_forall in F1, F2.
      assert (Hab : a = b).
      { assert (Ha : In a (b :: r2)) by (apply E; simpl; auto).
        assert (Hb : In b (a :: r1)) by (apply E; simpl; auto).
        simpl in Ha, Hb.
        destruct Ha as [Ha|Ha]; [auto|]. destruct Hb as [Hb|Hb]; [auto|].
        specialize (F1 b Hb); specialize (F2 a Ha); lia. }
      subst b; f_equal; apply IH; auto.
      intros x; split; intros Hx.
      * assert (Hx' : In x (a :: r2)) by (apply E; simpl; auto).
        destruct Hx' as [Hx'|Hx']; [|auto]. subst x; specialize (F1 a Hx); lia.
      * assert (Hx' : In x (a :: r1)) by (apply E; simpl; auto).
        destruct Hx' as [Hx'|Hx']; [|auto]. subst x; specialize (F2 a Hx); lia.
Qed.

Lemma length_ins : forall k c, ~ In k c -> length (ins k c) = S (length c).
Proof.
  intros k c; induction c as [|y r IH]; intros H; simpl; [reflexivity|].
  destruct (k <? y); simpl; [reflexivity|].
  destruct (k =? y) eqn:E.
  - apply Nat.eqb_eq in E; subst; exfalso; apply H; simpl; auto.
  - simpl; rewrite IH; [reflexivity|]. intros Hk; apply H; simpl; auto.
Qed.

Lemma del_notin : forall k c, ~ In k c -> del k c = c.
Proof.
  intros k c; induction c as [|y r IH]; intros H; [reflexivity|].
  unfold del in *; simpl.
  destruct (y =? k) eqn:E.
  - apply Nat.eqb_eq in E; subst; exfalso; apply H; simpl; auto.
  - simpl; f_equal; apply IH; intros Hk; apply H; simpl; auto.
Qed.

Lemma length_del : forall k c, StronglySorted lt c -> In k c ->
  S (length (del k c)) = length c.
Proof.
  intros k c H; induction H as [|y r Hr IH Hf]; intros Hin; [destruct Hin|].
  unfold del; simpl. destruct (y =? k) eqn:E.
  - apply Nat.eqb_eq in E; subst y. simpl.
    fold (del k r); rewrite del_notin; [reflexivity|].
    intros Hk; rewrite Forall_forall in Hf; specialize (Hf k Hk); lia.
  - simpl. fold (del k r). rewrite IH; [reflexivity|].
    destruct Hin as [Hin|Hin]; [|assumption]. subst; rewrite Nat.eqb_refl in E; discriminate.
Qed.

Lemma del_ins : forall k c, ~ In k c -> del k (ins k c) = c.
Proof.
  intros k c; induction c as [|y r IH]; intros H.
  - unfold del; simpl; rewrite Nat.eqb_refl; reflexivity.
  - simpl. destruct (k <? y).
    + unfold del; simpl; rewrite Nat.eqb_refl; simpl.
      change (del k (y :: r) = y :: r); apply del_notin; assumption.
    + destruct (k =? y) eqn:E.
      * apply Nat.eqb_eq in E; subst; exfalso; apply H; simpl; auto.
      * unfold del; simpl. rewrite Nat.eqb_sym, E; simpl.
        change (y :: del k (ins k r) = y :: r).
        f_equal; apply IH; intros Hk; apply H; simpl; auto.
Qed.

(* Membership of squares, as a boolean test. *)
Definition memb (k : nat) (c : list nat) : bool := existsb (Nat.eqb k) c.

Lemma memb_spec : forall k c, memb k c = true <-> In k c.
Proof.
  intros k c; unfold memb; rewrite existsb_exists; split.
  - intros [x [Hx E]]; apply Nat.eqb_eq in E; subst; assumption.
  - intros H; exists k; split; [assumption|apply Nat.eqb_refl].
Qed.

Lemma memb_false : forall k c, memb k c = false <-> ~ In k c.
Proof.
  intros k c; rewrite <- memb_spec; destruct (memb k c); split; intros H;
    try congruence; try tauto; exfalso; apply H; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2. The game.  [sp] is the number of pebbles (the space).       *)
(* Square 0 always holds the input pebble; it is not stored in a       *)
(* configuration, so the side condition k = 1 \/ In (k - 1) c says     *)
(* that the square left of k is covered.                                *)
(* ------------------------------------------------------------------ *)

Inductive step (sp : nat) : list nat -> list nat -> nat -> Prop :=
| step_place : forall c k, 1 <= k -> ~ In k c -> (k = 1 \/ In (k - 1) c) ->
    length c < sp -> step sp c (ins k c) 0
| step_unplace : forall c k, In k c -> (k = 1 \/ In (k - 1) c) ->
    step sp c (del k c) 0
| step_merge : forall c k, In k c -> 2 <= k -> ~ In (k - 1) c ->
    step sp c (del k c) 1.

Inductive reach (sp : nat) : list nat -> nat -> list nat -> Prop :=
| reach_refl : forall c, reach sp c 0 c
| reach_step : forall c c1 w M c2, step sp c c1 w -> reach sp c1 M c2 ->
    reach sp c (w + M) c2.

Definition reaches (sp M N : nat) : Prop :=
  exists c', reach sp [] M c' /\ In N c'.

(* The same game with the moves named, so that plays can be counted. *)
Inductive move : Type :=
| Place (k : nat)
| Unplace (k : nat)
| Merge (k : nat).

Inductive mstep (sp : nat) : list nat -> move -> list nat -> nat -> Prop :=
| mstep_place : forall c k, 1 <= k -> ~ In k c -> (k = 1 \/ In (k - 1) c) ->
    length c < sp -> mstep sp c (Place k) (ins k c) 0
| mstep_unplace : forall c k, In k c -> (k = 1 \/ In (k - 1) c) ->
    mstep sp c (Unplace k) (del k c) 0
| mstep_merge : forall c k, In k c -> 2 <= k -> ~ In (k - 1) c ->
    mstep sp c (Merge k) (del k c) 1.

Inductive play (sp : nat) : list nat -> list move -> nat -> list nat -> Prop :=
| play_nil : forall c, play sp c [] 0 c
| play_cons : forall c m c1 w ms M c2, mstep sp c m c1 w -> play sp c1 ms M c2 ->
    play sp c (m :: ms) (w + M) c2.

Lemma mstep_step : forall sp c m c1 w, mstep sp c m c1 w -> step sp c c1 w.
Proof. intros sp c m c1 w H; destruct H; constructor; assumption. Qed.

Lemma step_mstep : forall sp c c1 w, step sp c c1 w -> exists m, mstep sp c m c1 w.
Proof. intros sp c c1 w H; destruct H; eexists; constructor; eassumption. Qed.

Lemma play_reach : forall sp c ms M c', play sp c ms M c' -> reach sp c M c'.
Proof.
  intros sp c ms M c' H; induction H.
  - constructor.
  - econstructor; [eapply mstep_step; eassumption|assumption].
Qed.

Lemma reach_play : forall sp c M c', reach sp c M c' -> exists ms, play sp c ms M c'.
Proof.
  intros sp c M c' H; induction H as [c|c c1 w M c2 Hs _ [ms IH]].
  - exists []; constructor.
  - destruct (step_mstep _ _ _ _ Hs) as [m Hm]; exists (m :: ms); econstructor; eassumption.
Qed.

Lemma play_app : forall sp c ms1 M1 c1 ms2 M2 c2,
  play sp c ms1 M1 c1 -> play sp c1 ms2 M2 c2 -> play sp c (ms1 ++ ms2) (M1 + M2) c2.
Proof.
  intros sp c ms1 M1 c1 ms2 M2 c2 H1; induction H1; intros H2; simpl.
  - assumption.
  - rewrite <- Nat.add_assoc; econstructor; eauto.
Qed.

Lemma play_app_zero : forall sp c ms1 c1 ms2 M c2,
  play sp c ms1 0 c1 -> play sp c1 ms2 M c2 -> play sp c (ms1 ++ ms2) M c2.
Proof. intros; change M with (0 + M); eapply play_app; eassumption. Qed.

Lemma play_one : forall sp c m c1 w, mstep sp c m c1 w -> play sp c [m] w c1.
Proof. intros; rewrite <- (Nat.add_0_r w); econstructor; [eassumption|constructor]. Qed.

Lemma mstep_det : forall sp c m c1 w1 c2 w2,
  mstep sp c m c1 w1 -> mstep sp c m c2 w2 -> c1 = c2 /\ w1 = w2.
Proof. intros sp c m c1 w1 c2 w2 H1 H2; destruct H1; inversion H2; subst; auto. Qed.

Lemma play_split : forall sp ms1 ms2 c M c2, play sp c (ms1 ++ ms2) M c2 ->
  exists M1 M2 c1, play sp c ms1 M1 c1 /\ play sp c1 ms2 M2 c2 /\ M = M1 + M2.
Proof.
  induction ms1 as [|m ms1 IH]; intros ms2 c M c2 H; simpl in H.
  - exists 0, M, c; repeat split; [constructor|assumption].
  - inversion H; subst.
    destruct (IH _ _ _ _ H6) as [M1 [M2 [c1' [P1 [P2 E]]]]].
    exists (w + M1), M2, c1'; repeat split; [econstructor; eassumption|assumption|lia].
Qed.

Lemma play_det : forall sp c ms M1 c1 M2 c2,
  play sp c ms M1 c1 -> play sp c ms M2 c2 -> c1 = c2 /\ M1 = M2.
Proof.
  intros sp c ms M1 c1 M2 c2 H1; revert M2 c2; induction H1; intros M2' c2' H2.
  - inversion H2; subst; auto.
  - inversion H2 as [|c' m' c1' w' ms' M' c2'' Hm' Hp']; subst.
    destruct (mstep_det _ _ _ _ _ _ _ H Hm') as [<- <-].
    destruct (IHplay _ _ Hp') as [-> ->]; auto.
Qed.

(* Configurations met in a play from the empty board. *)
Definition good (sp : nat) (c : list nat) : Prop :=
  StronglySorted lt c /\ (forall x, In x c -> 1 <= x) /\ length c <= sp.

Lemma good_empty : forall sp, good sp [].
Proof. intros sp; repeat split; [constructor|intros x []|simpl; lia]. Qed.

Lemma mstep_good : forall sp c m c1 w, mstep sp c m c1 w -> good sp c -> good sp c1.
Proof.
  intros sp c m c1 w H [Hs [Hp Hl]]; destruct H.
  - repeat split.
    + apply sorted_ins; assumption.
    + intros x Hx; apply in_ins in Hx; destruct Hx as [->|Hx]; auto.
    + rewrite length_ins; [lia|assumption].
  - repeat split.
    + apply sorted_del; assumption.
    + intros x Hx; apply in_del in Hx; apply Hp; tauto.
    + pose proof (length_del k c Hs H); lia.
  - repeat split.
    + apply sorted_del; assumption.
    + intros x Hx; apply in_del in Hx; apply Hp; tauto.
    + pose proof (length_del k c Hs H); lia.
Qed.

Lemma play_good : forall sp c ms M c', play sp c ms M c' -> good sp c -> good sp c'.
Proof. intros sp c ms M c' H; induction H; eauto using mstep_good. Qed.

(* Smart constructors that take the resulting configuration by equation. *)
Lemma mstep_place_eq : forall sp c k c', 1 <= k -> ~ In k c -> (k = 1 \/ In (k - 1) c) ->
  length c < sp -> c' = ins k c -> mstep sp c (Place k) c' 0.
Proof. intros; subst; constructor; assumption. Qed.

Lemma mstep_unplace_eq : forall sp c k c', In k c -> (k = 1 \/ In (k - 1) c) ->
  c' = del k c -> mstep sp c (Unplace k) c' 0.
Proof. intros; subst; constructor; assumption. Qed.

Lemma mstep_merge_eq : forall sp c k c', In k c -> 2 <= k -> ~ In (k - 1) c ->
  c' = del k c -> mstep sp c (Merge k) c' 1.
Proof. intros; subst; constructor; assumption. Qed.

Lemma play_eq : forall sp c ms M c1 c2, play sp c ms M c1 -> c1 = c2 -> play sp c ms M c2.
Proof. intros; subst; assumption. Qed.

(* ------------------------------------------------------------------ *)
(* Part 3. Reversibility of merge-free plays.                         *)
(* ------------------------------------------------------------------ *)

Definition inv_move (m : move) : move :=
  match m with
  | Place k => Unplace k
  | Unplace k => Place k
  | Merge k => Merge k
  end.

Definition undo (ms : list move) : list move := rev (map inv_move ms).

Lemma ins_del : forall k c, StronglySorted lt c -> In k c -> ins k (del k c) = c.
Proof.
  intros k c Hs Hk; apply sorted_ext.
  - apply sorted_ins, sorted_del; assumption.
  - assumption.
  - intros x; rewrite in_ins, in_del; split.
    + intros [->|[H _]]; auto.
    + intros H; destruct (Nat.eq_dec x k); auto.
Qed.

Lemma mstep_undo : forall sp c m c1, mstep sp c m c1 0 -> good sp c ->
  mstep sp c1 (inv_move m) c 0.
Proof.
  intros sp c m c1 H [Hs [Hp Hl]]; inversion H; subst; simpl.
  - apply mstep_unplace_eq.
    + apply in_ins; auto.
    + destruct H2 as [H2|H2]; [auto|right; apply in_ins; auto].
    + symmetry; apply del_ins; assumption.
  - assert (Hk1 : 1 <= k) by (apply Hp; assumption).
    apply mstep_place_eq.
    + assumption.
    + intros Hk; apply in_del in Hk; tauto.
    + destruct H1 as [H1|H1]; [auto|right; apply in_del; split; [assumption|lia]].
    + pose proof (length_del k c Hs H0); lia.
    + symmetry; apply ins_del; assumption.
Qed.

Lemma play_undo : forall sp c ms c', play sp c ms 0 c' -> good sp c ->
  play sp c' (undo ms) 0 c.
Proof.
  intros sp c ms c' H; remember 0 as z eqn:Ez; revert Ez.
  induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Ez Hg.
  - constructor.
  - assert (w = 0) by lia; assert (M = 0) by lia; subst.
    unfold undo; simpl. fold (undo ms).
    apply play_app_zero with (c1 := c1).
    + apply IH; [reflexivity|eapply mstep_good; eassumption].
    + apply play_one; apply mstep_undo; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 4. Bennett's reversible procedure and the ladder.              *)
(* ------------------------------------------------------------------ *)

Lemma pow2_pos : forall k, 1 <= 2 ^ k.
Proof. intros k; pose proof (Nat.pow_nonzero 2 k); lia. Qed.

Lemma pow2_succ : forall k, 2 ^ S k = 2 ^ k + 2 ^ k.
Proof. intros k; simpl; lia. Qed.

Lemma good_ins : forall sp c k, good sp c -> 1 <= k -> ~ In k c -> length c < sp ->
  good sp (ins k c).
Proof.
  intros sp c k [Hs [Hp Hl]] Hk Hn Hlt; repeat split.
  - apply sorted_ins; assumption.
  - intros x Hx; apply in_ins in Hx; destruct Hx as [->|Hx]; auto.
  - rewrite length_ins; [lia|assumption].
Qed.

Lemma ins_comm : forall a b c, StronglySorted lt c -> ins a (ins b c) = ins b (ins a c).
Proof.
  intros a b c H; apply sorted_ext; try (repeat apply sorted_ins; assumption).
  intros x; rewrite !in_ins; tauto.
Qed.

(* [bennett k b] uses k + 1 pebbles beyond the base b and leaves a single
   new pebble on b + 2^k. *)
Fixpoint bennett (k b : nat) : list move :=
  match k with
  | 0 => [Place (S b)]
  | S k' => bennett k' b ++ bennett k' (b + 2 ^ k') ++ undo (bennett k' b)
  end.

Theorem bennett_places_one_pebble : forall k b sp c,
  good sp c -> (b = 0 \/ In b c) ->
  (forall x, In x c -> x <= b \/ b + 2 ^ k < x) ->
  length c + S k <= sp ->
  play sp c (bennett k b) 0 (ins (b + 2 ^ k) c).
Proof.
  induction k as [|k IH]; intros b sp c Hg Hb Hr Hl.
  - simpl. replace (b + 1) with (S b) by lia. apply play_one.
    destruct Hg as [Hs [Hp Hl']].
    apply mstep_place_eq; try reflexivity.
    + lia.
    + intros Hin; specialize (Hr _ Hin); simpl in Hr; lia.
    + destruct Hb as [->|Hb]; [left; reflexivity|right; simpl; rewrite Nat.sub_0_r; assumption].
    + lia.
  - simpl bennett. pose proof (pow2_pos k) as Hh. rewrite pow2_succ in Hr |- *.
    set (h := 2 ^ k) in *.
    assert (Hxn : ~ In (b + h) c) by (intros Hin; specialize (Hr _ Hin); lia).
    assert (Hyn : ~ In (b + h + h) c) by (intros Hin; specialize (Hr _ Hin); lia).
    assert (P1 : play sp c (bennett k b) 0 (ins (b + h) c)).
    { apply IH; auto. intros x Hx; specialize (Hr _ Hx); lia. lia. }
    assert (G1 : good sp (ins (b + h) c)) by (eapply play_good; eassumption).
    assert (P2 : play sp (ins (b + h) c) (bennett k (b + h)) 0
                   (ins (b + h + h) (ins (b + h) c))).
    { apply IH; auto.
      - right; apply in_ins; auto.
      - intros x Hx; apply in_ins in Hx; destruct Hx as [->|Hx]; [lia|].
        specialize (Hr _ Hx); lia.
      - rewrite length_ins; [lia|assumption]. }
    assert (G2 : good sp (ins (b + h + h) c)).
    { apply good_ins; auto; [lia|]. destruct Hg as [_ [_ ?]]; lia. }
    assert (P3 : play sp (ins (b + h + h) c) (bennett k b) 0
                   (ins (b + h) (ins (b + h + h) c))).
    { apply IH; auto.
      - destruct Hb as [Hb|Hb]; [auto|right; apply in_ins; auto].
      - intros x Hx; apply in_ins in Hx; destruct Hx as [->|Hx]; [lia|].
        specialize (Hr _ Hx); lia.
      - rewrite length_ins; [lia|assumption]. }
    apply play_undo in P3; [|assumption].
    rewrite (ins_comm _ _ _ (proj1 Hg)) in P3.
    replace (b + (h + h)) with (b + h + h) by lia.
    eapply play_app_zero; [exact P1|].
    eapply play_app_zero; [exact P2|].
    exact P3.
Qed.

Fixpoint ladder (k b : nat) : list move :=
  match k with
  | 0 => []
  | S k' => bennett k' b ++ ladder k' (b + 2 ^ k')
  end.

(* The terminal configuration of the ladder: b + 2^(k-1), then halving
   steps up to b + 2^k - 1. *)
Fixpoint tower (k b : nat) : list nat :=
  match k with
  | 0 => []
  | S k' => (b + 2 ^ k') :: tower k' (b + 2 ^ k')
  end.

Fixpoint ins_all (l c : list nat) : list nat :=
  match l with
  | [] => c
  | x :: r => ins x (ins_all r c)
  end.

Lemma in_ins_all : forall l c x, In x (ins_all l c) <-> In x l \/ In x c.
Proof.
  induction l as [|y r IH]; intros c x; simpl.
  - tauto.
  - rewrite in_ins, IH. split.
    + intros [->|[H|H]]; [left; left; reflexivity|left; right; exact H|right; exact H].
    + intros [[<-|H]|H]; [left; reflexivity|right; left; exact H|right; right; exact H].
Qed.

Lemma sorted_ins_all : forall l c, StronglySorted lt c -> StronglySorted lt (ins_all l c).
Proof. induction l; intros; simpl; [assumption|apply sorted_ins; auto]. Qed.

Lemma tower_range : forall k b x, In x (tower k b) -> b < x /\ x < b + 2 ^ k.
Proof.
  induction k as [|k IH]; intros b x Hx; simpl in Hx; [destruct Hx|].
  pose proof (pow2_pos k). rewrite pow2_succ.
  destruct Hx as [<-|Hx]; [lia|]. specialize (IH _ _ Hx); lia.
Qed.

Lemma tower_top : forall k b, In (b + 2 ^ S k - 1) (tower (S k) b).
Proof.
  induction k as [|k IH]; intros b.
  - simpl; left; lia.
  - change (tower (S (S k)) b) with ((b + 2 ^ S k) :: tower (S k) (b + 2 ^ S k)).
    right. replace (b + 2 ^ S (S k) - 1) with (b + 2 ^ S k + 2 ^ S k - 1).
    + apply IH.
    + rewrite (pow2_succ (S k)); lia.
Qed.

Lemma tower_sorted : forall k b, StronglySorted lt (tower k b).
Proof.
  induction k as [|k IH]; intros b; simpl; constructor; auto.
  apply Forall_forall; intros x Hx; apply tower_range in Hx; lia.
Qed.

Theorem ladder_reaches_the_tower : forall k b sp c,
  good sp c -> (b = 0 \/ In b c) ->
  (forall x, In x c -> x <= b \/ b + 2 ^ k <= x) ->
  length c + k <= sp ->
  play sp c (ladder k b) 0 (ins_all (tower k b) c).
Proof.
  induction k as [|k IH]; intros b sp c Hg Hb Hr Hl.
  - constructor.
  - simpl ladder. pose proof (pow2_pos k). rewrite pow2_succ in Hr.
    set (x := b + 2 ^ k) in *.
    assert (Hxn : ~ In x c) by (intros Hin; specialize (Hr _ Hin); lia).
    assert (P1 : play sp c (bennett k b) 0 (ins x c)).
    { apply bennett_places_one_pebble; auto; try lia. intros y Hy; specialize (Hr _ Hy); lia. }
    assert (P2 : play sp (ins x c) (ladder k x) 0 (ins_all (tower k x) (ins x c))).
    { apply IH; auto.
      - eapply play_good; eassumption.
      - right; apply in_ins; auto.
      - intros y Hy; apply in_ins in Hy; destruct Hy as [->|Hy]; [lia|].
        specialize (Hr _ Hy); lia.
      - rewrite length_ins; [lia|assumption]. }
    eapply play_app_zero; [exact P1|]. eapply play_eq; [exact P2|].
    simpl. apply sorted_ext.
    + apply sorted_ins_all, sorted_ins, (proj1 Hg).
    + apply sorted_ins, sorted_ins_all, (proj1 Hg).
    + intros y; rewrite in_ins_all, !in_ins, in_ins_all; tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 5. The space-merge law, lower bound: each merge buys 2^(S-2).  *)
(* Throughout, the space is written s + 2.                              *)
(* ------------------------------------------------------------------ *)

Definition anchored (s a : nat) : list nat := a :: tower (S s) a.

Definition merge_round (s a : nat) : list move :=
  Merge a :: undo (ladder s (a + 2 ^ s)) ++ ladder (S s) (a + 2 ^ s).

Fixpoint merge_rounds (s M a : nat) : list move :=
  match M with
  | 0 => []
  | S M' => merge_round s a ++ merge_rounds s M' (a + 2 ^ s)
  end.

Lemma anchored_sorted : forall s a, StronglySorted lt (anchored s a).
Proof.
  intros s a; constructor; [apply tower_sorted|].
  apply Forall_forall; intros x Hx; apply tower_range in Hx; lia.
Qed.

Lemma ins_all_single : forall k a, ins_all (tower k a) [a] = a :: tower k a.
Proof.
  intros k a; apply sorted_ext.
  - apply sorted_ins_all; repeat constructor.
  - constructor; [apply tower_sorted|].
    apply Forall_forall; intros x Hx; apply tower_range in Hx; lia.
  - intros x; rewrite in_ins_all; simpl; tauto.
Qed.

Lemma ins_all_nil : forall l, StronglySorted lt l -> ins_all l [] = l.
Proof.
  intros l H; apply sorted_ext; [apply sorted_ins_all; constructor|assumption|].
  intros x; rewrite in_ins_all; simpl; tauto.
Qed.

Lemma good_single : forall s a, 1 <= a -> good (s + 2) [a].
Proof.
  intros s a Ha; repeat split.
  - repeat constructor.
  - intros x [<-|[]]; assumption.
  - simpl; lia.
Qed.

Theorem merge_round_moves_the_anchor : forall s a, 2 <= a ->
  play (s + 2) (anchored s a) (merge_round s a) 1 (anchored s (a + 2 ^ s)).
Proof.
  intros s a Ha. unfold merge_round. pose proof (pow2_pos s).
  set (a' := a + 2 ^ s).
  assert (E : del a (anchored s a) = a' :: tower s a').
  { unfold anchored, del; simpl; rewrite Nat.eqb_refl; simpl.
    change (del a (tower (S s) a) = a' :: tower s a').
    apply del_notin; intros Hin.
    destruct Hin as [Hin|Hin]; [lia|apply tower_range in Hin; lia]. }
  assert (P1 : play (s + 2) (anchored s a) [Merge a] 1 (a' :: tower s a')).
  { apply play_one, mstep_merge_eq; auto.
    - left; reflexivity.
    - intros [Hin|Hin]; [lia|]. apply tower_range in Hin; lia. }
  assert (G : good (s + 2) [a']) by (apply good_single; lia).
  assert (P2 : play (s + 2) [a'] (ladder s a') 0 (a' :: tower s a')).
  { rewrite <- ins_all_single. apply ladder_reaches_the_tower; auto.
    - right; left; reflexivity.
    - intros x [<-|[]]; lia.
    - simpl; lia. }
  apply play_undo in P2; [|assumption].
  assert (P3 : play (s + 2) [a'] (ladder (S s) a') 0 (anchored s a')).
  { unfold anchored; rewrite <- ins_all_single. apply ladder_reaches_the_tower; auto.
    - right; left; reflexivity.
    - intros x [<-|[]]; lia.
    - simpl; lia. }
  change (Merge a :: undo (ladder s a') ++ ladder (S s) a')
    with ([Merge a] ++ undo (ladder s a') ++ ladder (S s) a').
  replace 1 with (1 + 0) by reflexivity.
  eapply play_app; [exact P1|]. eapply play_app_zero; eassumption.
Qed.

Theorem merge_rounds_move_the_anchor : forall s M a, 2 <= a ->
  play (s + 2) (anchored s a) (merge_rounds s M a) M (anchored s (a + M * 2 ^ s)).
Proof.
  intros s M; induction M as [|M IH]; intros a Ha; cbn [merge_rounds].
  - replace (a + 0 * 2 ^ s) with a by lia; constructor.
  - replace (S M) with (1 + M) by reflexivity.
    eapply play_app; [apply merge_round_moves_the_anchor; assumption|].
    replace (a + (1 + M) * 2 ^ s) with (a + 2 ^ s + M * 2 ^ s) by lia.
    apply IH; pose proof (pow2_pos s); lia.
Qed.

Definition space_merge_play (s M : nat) : list move :=
  ladder (s + 2) 0 ++ merge_rounds s M (2 ^ S s).

Theorem space_merge_play_ends_on_the_frontier : forall s M,
  play (s + 2) [] (space_merge_play s M) M (anchored s (2 ^ S s + M * 2 ^ s)).
Proof.
  intros s M. unfold space_merge_play.
  apply play_app_zero with (c1 := anchored s (2 ^ S s)).
  - apply play_eq with (c1 := ins_all (tower (s + 2) 0) []).
    + apply ladder_reaches_the_tower; [apply good_empty|left; reflexivity|intros x []|simpl; lia].
    + rewrite ins_all_nil by apply tower_sorted.
      replace (s + 2) with (S (S s)) by lia. reflexivity.
  - apply merge_rounds_move_the_anchor. rewrite pow2_succ; pose proof (pow2_pos s); lia.
Qed.

Theorem space_merge_lower_bound : forall sp M, 2 <= sp ->
  reaches sp M (2 ^ sp - 1 + M * 2 ^ (sp - 2)).
Proof.
  intros sp M Hsp. destruct sp as [|[|s]]; [lia|lia|].
  replace (S (S s)) with (s + 2) by lia.
  exists (anchored s (2 ^ S s + M * 2 ^ s)). split.
  - eapply play_reach, space_merge_play_ends_on_the_frontier.
  - unfold anchored; right.
    replace (2 ^ (s + 2) - 1 + M * 2 ^ (s + 2 - 2))
      with (2 ^ S s + M * 2 ^ s + 2 ^ S s - 1).
    + apply tower_top.
    + replace (s + 2 - 2) with s by lia. replace (s + 2) with (S (S s)) by lia.
      rewrite (pow2_succ (S s)). pose proof (pow2_pos (S s)). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 6. The frontier and the time identity.                         *)
(* The frontier is the largest square placed so far.  A placement of   *)
(* a square at or below the frontier is a re-placement.                *)
(* ------------------------------------------------------------------ *)

Definition fr (f : nat) (m : move) : nat :=
  match m with Place k => Nat.max f k | _ => f end.

Definition rp (f : nat) (m : move) : nat :=
  match m with Place k => if k <=? f then 1 else 0 | _ => 0 end.

Definition is_place (m : move) : nat :=
  match m with Place _ => 1 | _ => 0 end.

Fixpoint frs (f : nat) (ms : list move) : nat :=
  match ms with [] => f | m :: r => frs (fr f m) r end.

Fixpoint rps (f : nat) (ms : list move) : nat :=
  match ms with [] => 0 | m :: r => rp f m + rps (fr f m) r end.

Fixpoint nplace (ms : list move) : nat :=
  match ms with [] => 0 | m :: r => is_place m + nplace r end.

Fixpoint nremove (ms : list move) : nat :=
  match ms with [] => 0 | m :: r => (1 - is_place m) + nremove r end.

Definition bounded (c : list nat) (f : nat) : Prop := forall x, In x c -> x <= f.

(* A play visits N when some configuration along it holds a pebble on N. *)
Definition visits (sp : nat) (ms : list move) (N : nat) : Prop :=
  exists ms1 ms2 M1 c1, ms = ms1 ++ ms2 /\ play sp [] ms1 M1 c1 /\ In N c1.

Lemma frs_mono : forall ms f, f <= frs f ms.
Proof.
  induction ms as [|m ms IH]; intros f; simpl; [lia|].
  specialize (IH (fr f m)); destruct m; simpl in *; lia.
Qed.

Lemma frs_app : forall ms1 ms2 f, frs f (ms1 ++ ms2) = frs (frs f ms1) ms2.
Proof. induction ms1; intros; simpl; auto. Qed.

Lemma length_moves : forall ms, length ms = nplace ms + nremove ms.
Proof. induction ms as [|m ms IH]; simpl; [reflexivity|destruct m; simpl; lia]. Qed.

Lemma mstep_frontier : forall sp c m c1 w f, mstep sp c m c1 w -> good sp c -> bounded c f ->
  bounded c1 (fr f m) /\
  1 + 2 * f + length c1 = 2 * fr f m + length c + 2 * rp f m /\
  is_place m + f = fr f m + rp f m.
Proof.
  intros sp c m c1 w f H [Hs [Hp Hl]] Hb; destruct H; simpl.
  - assert (Hk : k <= S f).
    { destruct H1 as [H1|H1]; [lia|]. specialize (Hb _ H1); lia. }
    rewrite length_ins by assumption.
    repeat split.
    + intros x Hx; apply in_ins in Hx; destruct Hx as [->|Hx]; [lia|]. specialize (Hb _ Hx); lia.
    + destruct (Nat.leb_spec k f); lia.
    + destruct (Nat.leb_spec k f); lia.
  - pose proof (length_del k c Hs H). repeat split; [|lia|lia].
    intros x Hx; apply in_del in Hx; apply Hb; tauto.
  - pose proof (length_del k c Hs H). repeat split; [|lia|lia].
    intros x Hx; apply in_del in Hx; apply Hb; tauto.
Qed.

Theorem play_frontier_identity : forall sp c ms M c' f, play sp c ms M c' -> good sp c ->
  bounded c f ->
  bounded c' (frs f ms) /\
  length ms + 2 * f + length c' = 2 * frs f ms + length c + 2 * rps f ms /\
  nplace ms + f = frs f ms + rps f ms.
Proof.
  intros sp c ms M c' f H; revert f; induction H as [c|c m c1 w ms M c2 Hm Hp IH];
    intros f Hg Hb; simpl.
  - repeat split; [assumption|lia|lia].
  - destruct (mstep_frontier _ _ _ _ _ f Hm Hg Hb) as [Hb1 [E1 E2]].
    destruct (IH (fr f m) (mstep_good _ _ _ _ _ Hm Hg) Hb1) as [Hb2 [E3 E4]].
    repeat split; [assumption|lia|lia].
Qed.

Lemma visits_below_frontier : forall sp ms M c' N, play sp [] ms M c' ->
  visits sp ms N -> N <= frs 0 ms.
Proof.
  intros sp ms M c' N _ [ms1 [ms2 [M1 [c1 [-> [P Hin]]]]]].
  destruct (play_frontier_identity _ _ _ _ _ 0 P (good_empty sp)) as [Hb _];
    [intros x []|].
  rewrite frs_app. specialize (Hb _ Hin). pose proof (frs_mono ms2 (frs 0 ms1)); lia.
Qed.

(* Result 3: the trivial time bound. *)
Theorem time_bound_places_and_removals : forall sp ms M c' N, play sp [] ms M c' ->
  visits sp ms N -> N <= nplace ms /\ N <= nremove ms + sp.
Proof.
  intros sp ms M c' N P V.
  pose proof (visits_below_frontier _ _ _ _ _ P V) as HN.
  destruct (play_frontier_identity _ _ _ _ _ 0 P (good_empty sp)) as [_ [E1 E2]];
    [intros x []|].
  pose proof (play_good _ _ _ _ _ P (good_empty sp)) as [_ [_ Hl]].
  pose proof (length_moves ms). simpl in E1. lia.
Qed.

Theorem time_lower_bound : forall sp ms M c' N, play sp [] ms M c' ->
  visits sp ms N -> 2 * N <= length ms + sp.
Proof.
  intros sp ms M c' N P V.
  destruct (time_bound_places_and_removals _ _ _ _ _ P V).
  rewrite length_moves; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 7. The linear-time law, ceiling, by a potential.               *)
(* Scanning a configuration from the left (square 0 covered) records   *)
(* the last square, the number of pebbles whose left neighbour is      *)
(* empty (stuck pebbles, removable only by a merge), and the length of *)
(* the final run of consecutive pebbles not counting its stuck start.  *)
(* ------------------------------------------------------------------ *)

Definition gstep (st : nat * nat * nat) (x : nat) : nat * nat * nat :=
  match st with (prev, p, L) => if x =? S prev then (x, p, S L) else (x, S p, 0) end.

Definition scan (c : list nat) : nat * nat * nat := fold_left gstep c (0, 0, 0).

Fixpoint tri (n : nat) : nat :=
  match n with 0 => 0 | S n' => S n' + tri n' end.

Lemma tri_double : forall n, 2 * tri n = n * (n + 1).
Proof. induction n as [|n IH]; simpl tri; [reflexivity|nia]. Qed.

Lemma tri_mono : forall n m, n <= m -> tri n <= tri m.
Proof.
  intros n m H; induction H; [lia|simpl; lia].
Qed.

Lemma tri_ge : forall n, n <= tri n.
Proof. induction n; simpl; lia. Qed.

(* The potential: frontier plus the triangular reserve of free pebbles,
   minus the final run; once the frontier pebble is gone, just the
   frontier. *)
Definition pot (sp bud : nat) (c : list nat) (f : nat) : Prop :=
  match scan c with
  | (z, p, L) => if z =? f then f + tri (sp - p) <= bud + L else f <= bud
  end.

Lemma fold_shift : forall l y p L,
  fold_left gstep l (y, p, L) =
  match fold_left gstep l (y, 0, 0) with
  | (z, d, e) => (z, p + d, if d =? 0 then L + e else e)
  end.
Proof.
  induction l as [|x l IH]; intros y p L; simpl.
  - rewrite !Nat.add_0_r; reflexivity.
  - destruct (x =? S y).
    + rewrite (IH x p (S L)), (IH x 0 1).
      destruct (fold_left gstep l (x, 0, 0)) as [[z d] e].
      destruct d; simpl; f_equal; f_equal; lia.
    + rewrite (IH x (S p) 0), (IH x 1 0).
      destruct (fold_left gstep l (x, 0, 0)) as [[z d] e].
      destruct d; simpl; f_equal; f_equal; lia.
Qed.

Lemma last_cons : forall (l : list nat) x d, last (x :: l) d = last l x.
Proof.
  induction l as [|y l IH]; intros x d; [reflexivity|].
  change (last (x :: y :: l) d) with (last (y :: l) d). rewrite !IH; reflexivity.
Qed.

Lemma fold_last : forall l st, fst (fst (fold_left gstep l st)) = last l (fst (fst st)).
Proof.
  induction l as [|x l IH]; intros [[q p] L]; [reflexivity|].
  simpl fold_left. rewrite IH, last_cons.
  unfold gstep; destruct (x =? S q); reflexivity.
Qed.

Lemma fold_count : forall l y p L z p' L', fold_left gstep l (y, p, L) = (z, p', L') ->
  p' + L' <= p + L + length l.
Proof.
  induction l as [|x l IH]; intros y p L z p' L' E; simpl in E.
  - inversion E; subst; simpl; lia.
  - destruct (x =? S y); apply IH in E; simpl; lia.
Qed.

Lemma scan_count : forall c z p L, scan c = (z, p, L) -> p + L <= length c.
Proof. intros c z p L E; apply fold_count in E; lia. Qed.

Lemma last_max_aux : forall l x, StronglySorted lt (x :: l) ->
  forall y, In y (x :: l) -> y <= last l x.
Proof.
  induction l as [|x' l IH]; intros x Hs y Hy.
  - destruct Hy as [<-|[]]; simpl; lia.
  - apply StronglySorted_inv in Hs as [Hs Hf]. rewrite Forall_forall in Hf.
    rewrite last_cons. destruct Hy as [<-|Hy].
    + specialize (Hf x' (or_introl eq_refl)).
      specialize (IH x' Hs x' (or_introl eq_refl)). lia.
    + apply IH; assumption.
Qed.

Lemma last_max : forall l y d, StronglySorted lt l -> In y l -> y <= last l d.
Proof.
  intros [|x l] y d Hs Hy; [destruct Hy|].
  rewrite last_cons; apply last_max_aux; assumption.
Qed.

Lemma last_in : forall (l : list nat) d, l = [] \/ In (last l d) l.
Proof.
  induction l as [|x l IH]; intros d; [left; reflexivity|right].
  rewrite last_cons. destruct l as [|y l]; [left; reflexivity|].
  destruct (IH x) as [H|H]; [discriminate|right; assumption].
Qed.

Lemma ss_app_inv : forall A B, StronglySorted lt (A ++ B) ->
  StronglySorted lt A /\ StronglySorted lt B /\ (forall a b, In a A -> In b B -> a < b).
Proof.
  induction A as [|x A IH]; intros B H; simpl in H.
  - repeat split; [constructor|assumption|intros a b []].
  - apply StronglySorted_inv in H as [H Hf]. rewrite Forall_forall in Hf.
    destruct (IH B H) as [H1 [H2 H3]]. repeat split; [|assumption|].
    + constructor; [assumption|]. apply Forall_forall; intros y Hy; apply Hf, in_or_app; auto.
    + intros a b [<-|Ha] Hb; [apply Hf, in_or_app; auto|auto].
Qed.

Lemma ins_end : forall k c, (forall x, In x c -> x < k) -> ins k c = c ++ [k].
Proof.
  intros k c; induction c as [|x c IH]; intros H; [reflexivity|].
  simpl. assert (x < k) by (apply H; simpl; auto).
  destruct (Nat.ltb_spec k x); [lia|]. destruct (Nat.eqb_spec k x); [lia|].
  f_equal; apply IH; intros y Hy; apply H; simpl; auto.
Qed.

Lemma gstep_hit : forall q p L x, x = S q -> gstep (q, p, L) x = (x, p, S L).
Proof. intros q p L x ->; unfold gstep; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma gstep_miss : forall q p L x, x <> S q -> gstep (q, p, L) x = (x, S p, 0).
Proof. intros q p L x H; unfold gstep; apply Nat.eqb_neq in H; rewrite H; reflexivity. Qed.

Lemma pot_le : forall sp bud c f, pot sp bud c f -> good sp c -> f <= bud.
Proof.
  intros sp bud c f H [_ [_ Hl]]. unfold pot in H.
  destruct (scan c) as [[z p] L] eqn:E. apply scan_count in E.
  destruct (z =? f); [|assumption].
  pose proof (tri_ge (sp - p)); lia.
Qed.

Lemma pot_mono : forall sp bud bud' c f, pot sp bud c f -> bud <= bud' -> pot sp bud' c f.
Proof.
  intros sp bud bud' c f H Hb; unfold pot in *.
  destruct (scan c) as [[z p] L]; destruct (z =? f); lia.
Qed.

Lemma tri_S : forall n, tri (S n) = S n + tri n.
Proof. reflexivity. Qed.

(* Removing a pebble: the potential rises by at most sp - 1 for a merge
   and does not rise for a reversible removal. *)
Lemma pot_remove : forall sp bud A k B w,
  good sp (A ++ k :: B) ->
  (w = 0 /\ (k = 1 \/ In (k - 1) (A ++ k :: B)) \/
   w = 1 /\ 2 <= k /\ ~ In (k - 1) (A ++ k :: B)) ->
  forall f, bounded (A ++ k :: B) f ->
  pot sp bud (A ++ k :: B) f -> pot sp (bud + (sp - 1) * w) (A ++ B) f.
Proof.
  intros sp bud A k B w Hg Hw f Hb Hpot.
  pose proof (pot_le _ _ _ _ Hpot Hg) as Hfb.
  destruct Hg as [Hs [Hp Hl]].
  destruct (ss_app_inv _ _ Hs) as [HsA [HsB Hcross]].
  assert (Hk1 : 1 <= k) by (apply Hp, in_or_app; simpl; auto).
  apply StronglySorted_inv in HsB as [HsB HfB]. rewrite Forall_forall in HfB.
  unfold pot in *. unfold scan in *. rewrite fold_left_app in *.
  pose proof (fold_last A (0, 0, 0)) as Ha.
  change (fold_left gstep A (0, 0, 0)) with (scan A) in *.
  destruct (scan A) as [[a pA] LA] eqn:EA. simpl in Ha.
  assert (Hak : a < k).
  { destruct (last_in A 0) as [->|HA].
    - simpl in Ha; lia.
    - rewrite <- Ha in HA. apply Hcross; simpl; auto. }
  assert (Hcase' : (w = 0 /\ k = S a) \/ (w = 1 /\ k <> S a)).
  { destruct Hw as [[Hw0 Hc]|[Hw1 [Hk2 Hn]]].
    - left; split; [assumption|].
      destruct Hc as [Hc|Hc]; [lia|].
      apply in_app_or in Hc; destruct Hc as [Hc|[Hc|Hc]]; [|lia|].
      + assert (k - 1 <= a) by (rewrite Ha; apply last_max; assumption). lia.
      + specialize (HfB _ Hc); lia.
    - right; split; [assumption|]. intros Heq.
      apply Hn. apply in_or_app; left.
      destruct (last_in A 0) as [HA|HA]; [subst A; simpl in Ha; lia|].
      replace (k - 1) with a by lia. rewrite Ha; exact HA. }
  clear Hw.
  destruct B as [|y B'].
  - simpl in *.
    assert (Haf : a <> f).
    { assert (k <= f) by (apply Hb, in_or_app; simpl; auto). lia. }
    apply Nat.eqb_neq in Haf. rewrite Haf. lia.
  - assert (Hky : k < y) by (apply HfB; simpl; auto).
    pose proof (scan_count A a pA LA EA) as HcA.
    rewrite app_length in Hl; simpl in Hl.
    cbn [fold_left] in Hpot |- *.
    rewrite (gstep_miss a pA LA y) by lia.
    rewrite (fold_shift B' y (S pA) 0).
    destruct Hcase' as [[-> Hka]|[-> Hka]].
    + (* reversible removal *)
      rewrite (gstep_hit a pA LA k) in Hpot by lia.
      rewrite Nat.mul_0_r, Nat.add_0_r.
      destruct (Nat.eq_dec y (S k)) as [Hy|Hy].
      * rewrite (gstep_hit k pA (S LA) y) in Hpot by lia.
        rewrite (fold_shift B' y pA (S (S LA))) in Hpot.
        destruct (fold_left gstep B' (y, 0, 0)) as [[z d] e] eqn:EB.
        apply fold_count in EB.
        destruct (z =? f); [|lia].
        destruct d as [|d].
        -- simpl in Hpot |- *.
           rewrite !Nat.add_0_r in *.
           replace (sp - pA) with (S (sp - S pA)) in Hpot by lia.
           rewrite tri_S in Hpot. lia.
        -- simpl in Hpot |- *.
           pose proof (tri_mono (sp - S (pA + S d)) (sp - (pA + S d))). lia.
      * rewrite (gstep_miss k pA (S LA) y) in Hpot by lia.
        rewrite (fold_shift B' y (S pA) 0) in Hpot. exact Hpot.
    + (* merge *)
      rewrite (gstep_miss a pA LA k) in Hpot by lia.
      destruct (Nat.eq_dec y (S k)) as [Hy|Hy].
      * rewrite (gstep_hit k (S pA) 0 y) in Hpot by lia.
        rewrite (fold_shift B' y (S pA) 1) in Hpot.
        destruct (fold_left gstep B' (y, 0, 0)) as [[z d] e] eqn:EB.
        destruct (z =? f); [|lia].
        destruct d; simpl in Hpot |- *; lia.
      * rewrite (gstep_miss k (S pA) 0 y) in Hpot by lia.
        rewrite (fold_shift B' y (S (S pA)) 0) in Hpot.
        destruct (fold_left gstep B' (y, 0, 0)) as [[z d] e] eqn:EB.
        apply fold_count in EB.
        destruct (z =? f); [|lia].
        replace (sp - (S pA + d)) with (S (sp - (S (S pA) + d))) by lia.
        rewrite tri_S.
        assert (e' : (if d =? 0 then 0 + e else e) = e) by (destruct (d =? 0); lia).
        rewrite e' in Hpot |- *. lia.
Qed.

Lemma del_split : forall A k B, StronglySorted lt (A ++ k :: B) -> del k (A ++ k :: B) = A ++ B.
Proof.
  intros A k B Hs. destruct (ss_app_inv _ _ Hs) as [_ [HsB Hc]].
  apply StronglySorted_inv in HsB as [_ HfB]; rewrite Forall_forall in HfB.
  unfold del; rewrite filter_app; simpl; rewrite Nat.eqb_refl; simpl.
  change (del k A ++ del k B = A ++ B).
  rewrite !del_notin; [reflexivity| |].
  - intros Hin; specialize (HfB _ Hin); lia.
  - intros Hin; specialize (Hc _ _ Hin (or_introl eq_refl)); lia.
Qed.

Lemma pot_step : forall sp bud c m c1 w f, mstep sp c m c1 w -> good sp c -> bounded c f ->
  rp f m = 0 -> pot sp bud c f -> pot sp (bud + (sp - 1) * w) c1 (fr f m).
Proof.
  intros sp bud c m c1 w f H Hg Hb Hr Hpot.
  destruct H as [c k Hk1 Hn Hl Hlt|c k Hin Hl|c k Hin Hk2 Hn]; simpl in Hr |- *.
  - destruct (Nat.leb_spec k f) as [Hkf|Hkf]; [discriminate|].
    assert (Hk : k = S f).
    { destruct Hl as [Hl|Hl]; [lia|]. specialize (Hb _ Hl); lia. }
    subst k. replace (Nat.max f (S f)) with (S f) by lia.
    rewrite ins_end by (intros x Hx; specialize (Hb _ Hx); lia).
    unfold pot in *. unfold scan in *. rewrite fold_left_app.
    pose proof (fold_last c (0, 0, 0)) as Hz.
    change (fold_left gstep c (0, 0, 0)) with (scan c) in *.
    destruct (scan c) as [[z p] L] eqn:Ec. simpl in Hz.
    assert (Hzf : z = f).
    { destruct Hg as [Hs [Hp _]].
      destruct (last_in c 0) as [Hc|Hc].
      - subst c; simpl in Hz. destruct Hl as [Hl|[]]; lia.
      - rewrite <- Hz in Hc. destruct Hl as [Hl|Hl].
        + assert (f = 0) by lia. subst f. specialize (Hb _ Hc). specialize (Hp _ Hc). lia.
        + replace (S f - 1) with f in Hl by lia.
          pose proof (last_max c f 0 Hs Hl). specialize (Hb _ Hc). lia. }
    rewrite Hzf in Hpot |- *. rewrite Nat.eqb_refl in Hpot. cbn [fold_left].
    rewrite (gstep_hit f p L (S f)) by reflexivity. rewrite Nat.eqb_refl. lia.
  - destruct (in_split _ _ Hin) as [A [B ->]].
    rewrite del_split by (apply Hg).
    eapply pot_remove; eauto.
  - destruct (in_split _ _ Hin) as [A [B ->]].
    rewrite del_split by (apply Hg).
    eapply pot_remove; eauto.
Qed.

Lemma play_pot : forall sp c ms M c', play sp c ms M c' -> forall bud f, good sp c ->
  bounded c f -> rps f ms = 0 -> pot sp bud c f ->
  pot sp (bud + (sp - 1) * M) c' (frs f ms).
Proof.
  intros sp c ms M c' H; induction H as [c|c m c1 w ms M c2 Hm Hp IH];
    intros bud f Hg Hb Hr Hpot; simpl in *.
  - rewrite Nat.mul_0_r, Nat.add_0_r; assumption.
  - destruct (mstep_frontier _ _ _ _ _ f Hm Hg Hb) as [Hb1 _].
    assert (Hr1 : rp f m = 0) by lia.
    pose proof (pot_step _ bud _ _ _ _ _ Hm Hg Hb Hr1 Hpot) as Hpot1.
    specialize (IH _ _ (mstep_good _ _ _ _ _ Hm Hg) Hb1 ltac:(lia) Hpot1).
    rewrite Nat.mul_add_distr_l, Nat.add_assoc; exact IH.
Qed.

(* Result 4: a play that reaches N in exactly 2N - S moves with M merges
   has N <= S(S+1)/2 + (S-1)M. *)
Theorem linear_time_ceiling : forall sp ms M c' N, play sp [] ms M c' ->
  visits sp ms N -> length ms + sp = 2 * N -> N <= tri sp + (sp - 1) * M.
Proof.
  intros sp ms M c' N P V Ht.
  pose proof (visits_below_frontier _ _ _ _ _ P V) as HN.
  destruct (play_frontier_identity _ _ _ _ _ 0 P (good_empty sp)) as [_ [E1 _]];
    [intros x []|].
  pose proof (play_good _ _ _ _ _ P (good_empty sp)) as Hg'.
  pose proof Hg' as [_ [_ Hl]]. simpl in E1.
  assert (HR : rps 0 ms = 0) by lia.
  assert (HF : frs 0 ms = N) by lia.
  assert (H0 : pot sp (tri sp) [] 0).
  { unfold pot; simpl; rewrite Nat.sub_0_r; lia. }
  pose proof (play_pot _ _ _ _ _ P _ _ (good_empty sp) ltac:(intros x []) HR H0) as Hpot.
  rewrite HF in Hpot. apply (pot_le _ _ _ _ Hpot Hg').
Qed.

Theorem linear_time_ceiling_closed_form : forall sp ms M c' N, play sp [] ms M c' ->
  visits sp ms N -> length ms + sp = 2 * N -> 2 * N <= sp * (sp + 1) + 2 * (sp - 1) * M.
Proof.
  intros sp ms M c' N P V Ht.
  pose proof (linear_time_ceiling _ _ _ _ _ P V Ht). pose proof (tri_double sp). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 8. The linear-time law, schedule.                              *)
(* ------------------------------------------------------------------ *)

(* [block p a]: place a+1, ..., a+p, then lift a+p-1 down to a+1, leaving
   one new pebble on a+p. *)
Fixpoint block (p a : nat) : list move :=
  match p with
  | 0 => []
  | S 0 => [Place (S a)]
  | S p' => Place (S a) :: block p' (S a) ++ [Unplace (S a)]
  end.

Theorem block_leaves_one_pebble : forall p a sp c, 1 <= p ->
  good sp c -> (a = 0 \/ In a c) ->
  (forall x, In x c -> x <= a \/ a + p < x) ->
  length c + p <= sp ->
  play sp c (block p a) 0 (ins (a + p) c).
Proof.
  induction p as [|p IH]; intros a sp c Hp1 Hg Ha Hr Hl; [lia|].
  assert (Hn : ~ In (S a) c) by (intros Hin; specialize (Hr _ Hin); lia).
  assert (P1 : play sp c [Place (S a)] 0 (ins (S a) c)).
  { apply play_one, mstep_place_eq; auto; [lia| |destruct Hg as [_ [_ ?]]; lia].
    destruct Ha as [->|Ha]; [left; reflexivity|right; simpl; rewrite Nat.sub_0_r; assumption]. }
  destruct p as [|p].
  - simpl. replace (a + 1) with (S a) by lia. exact P1.
  - change (block (S (S p)) a) with ([Place (S a)] ++ block (S p) (S a) ++ [Unplace (S a)]).
    assert (G1 : good sp (ins (S a) c)) by (eapply play_good; eassumption).
    assert (P2 : play sp (ins (S a) c) (block (S p) (S a)) 0 (ins (S a + S p) (ins (S a) c))).
    { apply IH; auto; [lia|right; apply in_ins; auto| |].
      - intros x Hx; apply in_ins in Hx; destruct Hx as [->|Hx]; [lia|].
        specialize (Hr _ Hx); lia.
      - rewrite length_ins by assumption; lia. }
    assert (P3 : play sp (ins (S a + S p) (ins (S a) c)) [Unplace (S a)] 0 (ins (a + S (S p)) c)).
    { apply play_one, mstep_unplace_eq.
      - apply in_ins; right; apply in_ins; auto.
      - destruct Ha as [->|Ha]; [left; reflexivity|right; simpl; rewrite Nat.sub_0_r].
        apply in_ins; right; apply in_ins; auto.
      - apply sorted_ext.
        + apply sorted_ins, (proj1 Hg).
        + apply sorted_del, sorted_ins, sorted_ins, (proj1 Hg).
        + intros x; rewrite in_del, !in_ins. split.
          * intros [Hx|Hx]; split; try lia; auto.
            intros ->; contradiction.
          * intros [[Hx|[Hx|Hx]] Hne]; [left; lia|contradiction|right; assumption]. }
    eapply play_app_zero; [exact P1|]. eapply play_app_zero; [exact P2|exact P3].
Qed.

Fixpoint stairs (p a : nat) : list move :=
  match p with
  | 0 => []
  | S p' => block (S p') a ++ stairs p' (a + S p')
  end.

Theorem stairs_reach_the_triangle : forall p a sp c,
  good sp c -> (a = 0 \/ In a c) ->
  (forall x, In x c -> x <= a \/ a + tri p < x) ->
  length c + p <= sp ->
  exists c', play sp c (stairs p a) 0 c' /\ (p = 0 \/ In (a + tri p) c').
Proof.
  induction p as [|p IH]; intros a sp c Hg Ha Hr Hl.
  - exists c; split; [constructor|left; reflexivity].
  - rewrite tri_S in Hr.
    assert (Hn : ~ In (a + S p) c) by (intros Hin; specialize (Hr _ Hin); lia).
    assert (P1 : play sp c (block (S p) a) 0 (ins (a + S p) c)).
    { apply block_leaves_one_pebble; auto; [lia|]. intros x Hx; specialize (Hr _ Hx); lia. }
    destruct (IH (a + S p) sp (ins (a + S p) c)) as [c' [P2 Hc']].
    + eapply play_good; eassumption.
    + right; apply in_ins; auto.
    + intros x Hx; apply in_ins in Hx; destruct Hx as [->|Hx]; [lia|].
      specialize (Hr _ Hx); lia.
    + rewrite length_ins by assumption; lia.
    + exists c'; split; [eapply play_app_zero; eassumption|right].
      destruct Hc' as [->|Hc'].
      * inversion P2; subst. apply in_ins; left; simpl; lia.
      * rewrite tri_S. replace (a + (S p + tri p)) with (a + S p + tri p) by lia. exact Hc'.
Qed.

(* One merge round with s + 2 pebbles: from a lone pebble on a, place
   a+1..a+s+1, lift a+s..a+1, then merge a. *)
Definition linear_round (s a : nat) : list move := block (S s) a ++ [Merge a].

Fixpoint linear_rounds (s M a : nat) : list move :=
  match M with
  | 0 => []
  | S M' => linear_round s a ++ linear_rounds s M' (a + S s)
  end.

Theorem linear_round_moves_the_pebble : forall s a, 2 <= a ->
  play (s + 2) [a] (linear_round s a) 1 [a + S s].
Proof.
  intros s a Ha. unfold linear_round. replace 1 with (0 + 1) by reflexivity.
  eapply play_app.
  - apply block_leaves_one_pebble; [lia|apply good_single; lia|right; left; reflexivity| |simpl; lia].
    intros x [<-|[]]; lia.
  - apply play_one, mstep_merge_eq; auto.
    + apply in_ins; right; left; reflexivity.
    + rewrite in_ins; intros [H|[H|[]]]; lia.
    + apply sorted_ext.
      * repeat constructor.
      * apply sorted_del, sorted_ins; repeat constructor.
      * intros x; rewrite in_del, in_ins; simpl. split.
        -- intros [<-|[]]; split; [left; reflexivity|lia].
        -- intros [[->|[<-|[]]] Hne]; [left; reflexivity|contradiction].
Qed.

Theorem linear_rounds_move_the_pebble : forall s M a, 2 <= a ->
  play (s + 2) [a] (linear_rounds s M a) M [a + M * S s].
Proof.
  intros s M; induction M as [|M IH]; intros a Ha; cbn [linear_rounds].
  - replace (a + 0 * S s) with a by lia; constructor.
  - replace (S M) with (1 + M) by reflexivity.
    eapply play_app; [apply linear_round_moves_the_pebble; assumption|].
    replace (a + (1 + M) * S s) with (a + S s + M * S s) by lia.
    apply IH; lia.
Qed.

Definition linear_schedule (s M : nat) : list move :=
  block (s + 2) 0 ++ linear_rounds s M (s + 2) ++ stairs (S s) (s + 2 + M * S s).

Lemma length_block : forall p a, length (block (S p) a) = 2 * p + 1.
Proof.
  induction p as [|p IH]; intros a; [reflexivity|].
  change (block (S (S p)) a) with (Place (S a) :: block (S p) (S a) ++ [Unplace (S a)]).
  cbn [length]. rewrite app_length, IH; cbn [length]; lia.
Qed.

Lemma length_stairs : forall p a, length (stairs p a) = p * p.
Proof.
  induction p as [|p IH]; intros a; [reflexivity|].
  change (stairs (S p) a) with (block (S p) a ++ stairs p (a + S p)).
  rewrite app_length, length_block, IH; lia.
Qed.

Lemma length_linear_rounds : forall s M a, length (linear_rounds s M a) = M * (2 * s + 2).
Proof.
  intros s M; induction M as [|M IH]; intros a; [reflexivity|].
  cbn [linear_rounds]. unfold linear_round.
  rewrite !app_length, length_block, IH; simpl; lia.
Qed.

(* Result 5: for S >= 2 and every M, a play with M merges and exactly
   2N - S moves reaches N = S(S+1)/2 + (S-1)M. *)
Theorem linear_time_schedule : forall sp M, 2 <= sp ->
  exists ms c', play sp [] ms M c' /\ In (tri sp + (sp - 1) * M) c' /\
    length ms + sp = 2 * (tri sp + (sp - 1) * M).
Proof.
  intros sp M Hsp. destruct sp as [|[|s]]; [lia|lia|].
  replace (S (S s)) with (s + 2) by lia.
  set (A := s + 2 + M * S s).
  assert (P1 : play (s + 2) [] (block (s + 2) 0) 0 [s + 2]).
  { apply block_leaves_one_pebble; [lia|apply good_empty|left; reflexivity|intros x []|simpl; lia]. }
  pose proof (linear_rounds_move_the_pebble s M (s + 2) ltac:(lia)) as P2.
  destruct (stairs_reach_the_triangle (S s) A (s + 2) [A]) as [c' [P3 Hc']].
  - apply good_single; lia.
  - right; left; reflexivity.
  - intros x [<-|[]]; lia.
  - simpl; lia.
  - exists (linear_schedule s M), c'. split; [|split].
    + unfold linear_schedule. eapply play_app_zero; [exact P1|].
      pose proof (play_app _ _ _ _ _ _ _ _ P2 P3) as P23.
      rewrite Nat.add_0_r in P23; exact P23.
    + destruct Hc' as [Hc'|Hc']; [discriminate|].
      replace (tri (s + 2) + (s + 2 - 1) * M) with (A + tri (S s)); [exact Hc'|].
      unfold A. replace (s + 2) with (S (S s)) by lia. rewrite (tri_S (S s)). lia.
    + unfold linear_schedule. rewrite !app_length, length_linear_rounds, length_stairs.
      replace (s + 2) with (S (S s)) by lia. rewrite length_block.
      pose proof (tri_double (S (S s))). rewrite tri_S in *. nia.
Qed.

Theorem linear_time_schedule_one_pebble :
  play 1 [] [Place 1] 0 [1] /\ In (tri 1 + 0 * 0) [1] /\ length [Place 1] + 1 = 2 * (tri 1 + 0 * 0).
Proof.
  repeat split; [|left; reflexivity].
  apply play_one, mstep_place_eq; auto; simpl; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 9. The exact space-merge law for small spaces, by reflection.  *)
(* The upper bound is a certificate: a finite list of (merges used,    *)
(* configuration) states, closed under every legal move that keeps     *)
(* within the merge budget, containing the empty start, and holding no *)
(* pebble at or beyond a bound B.  Closure is checked by computation;  *)
(* soundness of the check is proved once, for every space and budget.  *)
(* ------------------------------------------------------------------ *)

Definition apply_move (sp : nat) (m : move) (c : list nat) : option (list nat * nat) :=
  match m with
  | Place k =>
      if (1 <=? k) && negb (memb k c) && ((k =? 1) || memb (k - 1) c) && (length c <? sp)
      then Some (ins k c, 0) else None
  | Unplace k =>
      if memb k c && ((k =? 1) || memb (k - 1) c) then Some (del k c, 0) else None
  | Merge k =>
      if memb k c && (2 <=? k) && negb (memb (k - 1) c) then Some (del k c, 1) else None
  end.

Lemma mstep_apply : forall sp c m c1 w, mstep sp c m c1 w -> apply_move sp m c = Some (c1, w).
Proof.
  intros sp c m c1 w H; destruct H; unfold apply_move.
  - apply Nat.leb_le in H; rewrite H.
    apply memb_false in H0; rewrite H0.
    apply Nat.ltb_lt in H2; rewrite H2.
    destruct H1 as [->|H1]; [reflexivity|].
    apply memb_spec in H1; rewrite H1, orb_true_r; reflexivity.
  - apply memb_spec in H; rewrite H.
    destruct H0 as [->|H0]; [reflexivity|].
    apply memb_spec in H0; rewrite H0, orb_true_r; reflexivity.
  - apply memb_spec in H; rewrite H.
    apply Nat.leb_le in H0; rewrite H0.
    apply memb_false in H1; rewrite H1; reflexivity.
Qed.

Definition cands (c : list nat) : list move :=
  Place 1 :: map (fun x => Place (S x)) c ++ map Unplace c ++ map Merge c.

Lemma mstep_cands : forall sp c m c1 w, mstep sp c m c1 w -> In m (cands c).
Proof.
  intros sp c m c1 w H; unfold cands; destruct H.
  - destruct H1 as [->|H1]; [left; reflexivity|right].
    apply in_or_app; left. replace k with (S (k - 1)) by lia.
    apply in_map with (f := fun x => Place (S x)); assumption.
  - right; apply in_or_app; right; apply in_or_app; left; apply in_map; assumption.
  - right; apply in_or_app; right; apply in_or_app; right; apply in_map; assumption.
Qed.

Definition state : Type := (nat * list nat)%type.

Definition succs (sp Mx : nat) (st : state) : list state :=
  let (j, c) := st in
  flat_map (fun m => match apply_move sp m c with
                     | Some (c', w) => if j + w <=? Mx then [(j + w, c')] else []
                     | None => []
                     end) (cands c).

Lemma mstep_succs : forall sp Mx j c m c1 w, mstep sp c m c1 w -> j + w <= Mx ->
  In (j + w, c1) (succs sp Mx (j, c)).
Proof.
  intros sp Mx j c m c1 w H Hw; unfold succs. apply in_flat_map. exists m; split.
  - eapply mstep_cands; eassumption.
  - rewrite (mstep_apply _ _ _ _ _ H). apply Nat.leb_le in Hw; rewrite Hw; left; reflexivity.
Qed.

(* An injective code of a state as a binary number, for fast lookup. *)
Fixpoint push_bits (x : nat) (p : positive) : positive :=
  match x with 0 => p | S x' => xO (push_bits x' p) end.

Fixpoint enc (l : list nat) : positive :=
  match l with [] => xH | x :: r => push_bits x (xI (enc r)) end.

Definition key (st : state) : positive := enc (fst st :: snd st).

Lemma push_bits_inj : forall x y p q, push_bits x (xI p) = push_bits y (xI q) -> x = y /\ p = q.
Proof.
  induction x as [|x IH]; intros [|y] p q E; simpl in E; try discriminate.
  - inversion E; auto.
  - inversion E as [E']. destruct (IH _ _ _ E'); auto.
Qed.

Lemma enc_inj : forall l1 l2, enc l1 = enc l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] E; simpl in E; auto.
  - destruct y; discriminate.
  - destruct x; discriminate.
  - apply push_bits_inj in E as [-> E]. inversion E as [E']. f_equal; auto.
Qed.

Lemma key_inj : forall s1 s2, key s1 = key s2 -> s1 = s2.
Proof.
  intros [j1 c1] [j2 c2] E; unfold key in E.
  apply enc_inj in E; simpl in E; inversion E; reflexivity.
Qed.

Definition build (L : list state) : PositiveSet.t :=
  fold_left (fun s st => PositiveSet.add (key st) s) L PositiveSet.empty.

Lemma build_in_aux : forall L s k, PositiveSet.In k (fold_left (fun s st => PositiveSet.add (key st) s) L s) ->
  PositiveSet.In k s \/ exists st, In st L /\ key st = k.
Proof.
  induction L as [|st L IH]; intros s k H; simpl in H; [left; assumption|].
  destruct (IH _ _ H) as [H1|[st' [H1 H2]]].
  - apply PositiveSet.add_spec in H1. destruct H1 as [H1|H1]; [right|left; assumption].
    exists st; split; [left; reflexivity|symmetry; assumption].
  - right; exists st'; split; [right; assumption|assumption].
Qed.

Lemma build_mem : forall L st, PositiveSet.mem (key st) (build L) = true -> In st L.
Proof.
  intros L st H. apply PositiveSet.mem_spec in H. apply build_in_aux in H.
  destruct H as [H|[st' [H1 H2]]].
  - exfalso; apply (PositiveSet.empty_spec H).
  - apply key_inj in H2; subst; assumption.
Qed.

Definition check_closed (sp Mx B : nat) (L : list state) : bool :=
  let V := build L in
  PositiveSet.mem (key (0, [])) V &&
  forallb (fun st => forallb (fun x => x <? B) (snd st) &&
                     forallb (fun st' => PositiveSet.mem (key st') V) (succs sp Mx st)) L.

Theorem check_closed_sound : forall sp Mx B L, check_closed sp Mx B L = true ->
  forall N, reaches sp Mx N -> N < B.
Proof.
  intros sp Mx B L Hc N [c' [R Hin]].
  unfold check_closed in Hc. apply andb_true_iff in Hc as [H0 Hall].
  rewrite forallb_forall in Hall.
  assert (Inv : forall c M c1, reach sp c M c1 -> forall j,
            PositiveSet.mem (key (j, c)) (build L) = true -> j + M <= Mx ->
            PositiveSet.mem (key (j + M, c1)) (build L) = true).
  { intros c M c1 HR; induction HR as [c|c c1 w M c2 Hs HR IH]; intros j Hj Hb.
    - rewrite Nat.add_0_r; assumption.
    - destruct (step_mstep _ _ _ _ Hs) as [m Hm].
      apply build_mem in Hj. specialize (Hall _ Hj).
      apply andb_true_iff in Hall as [_ Hsu]. rewrite forallb_forall in Hsu.
      assert (Hw : j + w <= Mx) by lia.
      specialize (Hsu _ (mstep_succs _ _ _ _ _ _ _ Hm Hw)).
      rewrite Nat.add_assoc. apply IH; [assumption|lia]. }
  specialize (Inv _ _ _ R 0 H0 (le_n _)). simpl in Inv.
  apply build_mem in Inv. specialize (Hall _ Inv).
  apply andb_true_iff in Hall as [Hx _]. rewrite forallb_forall in Hx.
  specialize (Hx _ Hin). apply Nat.ltb_lt in Hx; exact Hx.
Qed.

(* Exhaustive exploration, used only to produce the certificate. *)
Fixpoint push_new (l : list state) (seen : PositiveSet.t) (stack : list state)
  : PositiveSet.t * list state :=
  match l with
  | [] => (seen, stack)
  | st :: r =>
      if PositiveSet.mem (key st) seen then push_new r seen stack
      else push_new r (PositiveSet.add (key st) seen) (st :: stack)
  end.

Fixpoint explore (sp Mx fuel : nat) (stack : list state) (seen : PositiveSet.t)
  (acc : list state) : list state :=
  match fuel with
  | 0 => acc
  | S fuel' =>
      match stack with
      | [] => acc
      | st :: rest =>
          let (seen', stack') := push_new (succs sp Mx st) seen rest in
          explore sp Mx fuel' stack' seen' (st :: acc)
      end
  end.

Definition explored (sp Mx : nat) : list state :=
  explore sp Mx (200 * 100) [(0, [])] (PositiveSet.add (key (0, [])) PositiveSet.empty) [].

Definition exact_law_certified (sp Mx B : nat) : bool :=
  check_closed sp Mx B (explored sp Mx).

Theorem space_merge_upper_bound_by_certificate : forall sp Mx B,
  exact_law_certified sp Mx B = true -> forall N, reaches sp Mx N -> N < B.
Proof. intros sp Mx B H; apply (check_closed_sound _ _ _ _ H). Qed.

Theorem space_merge_law_three_pebbles : forall M, M <= 4 ->
  reaches 3 M (7 + 2 * M) /\ (forall N, reaches 3 M N -> N <= 7 + 2 * M).
Proof.
  intros M HM. split.
  - replace (7 + 2 * M) with (2 ^ 3 - 1 + M * 2 ^ (3 - 2)) by (simpl; lia).
    apply space_merge_lower_bound; lia.
  - intros N HN. cut (N < 8 + 2 * M); [lia|].
    apply (space_merge_upper_bound_by_certificate 3 M); [|assumption].
    destruct M as [|[|[|[|[|M]]]]]; [vm_compute; reflexivity..|lia].
Qed.

Theorem space_merge_law_four_pebbles : forall M, M <= 2 ->
  reaches 4 M (15 + 4 * M) /\ (forall N, reaches 4 M N -> N <= 15 + 4 * M).
Proof.
  intros M HM. split.
  - replace (15 + 4 * M) with (2 ^ 4 - 1 + M * 2 ^ (4 - 2)) by (simpl; lia).
    apply space_merge_lower_bound; lia.
  - intros N HN. cut (N < 16 + 4 * M); [lia|].
    apply (space_merge_upper_bound_by_certificate 4 M); [|assumption].
    destruct M as [|[|[|M]]]; [vm_compute; reflexivity..|lia].
Qed.

Theorem space_merge_law_two_pebbles : forall M, M <= 6 ->
  reaches 2 M (3 + M) /\ (forall N, reaches 2 M N -> N <= 3 + M).
Proof.
  intros M HM. split.
  - replace (3 + M) with (2 ^ 2 - 1 + M * 2 ^ (2 - 2)) by (simpl; lia).
    apply space_merge_lower_bound; lia.
  - intros N HN. cut (N < 4 + M); [lia|].
    apply (space_merge_upper_bound_by_certificate 2 M); [|assumption].
    destruct M as [|[|[|[|[|[|[|M]]]]]]]; [vm_compute; reflexivity..|lia].
Qed.


(* ------------------------------------------------------------------ *)
(* Part 10. The ceiling for every number of pebbles.                   *)
(* A configuration is read from its largest square down.  A pebble is  *)
(* pinned when the pebbles below it, with one pebble fewer in hand,    *)
(* cannot walk back up to the square on its left without a merge.      *)
(* [pinned p d] lists the pinned pebbles of the descending list d      *)
(* under a budget of p pebbles, and [free_reach p d] is the square     *)
(* that budget reaches from d by free moves.  The wall number built    *)
(* from them is unchanged by a placement or a free removal and rises   *)
(* by at most 2^(sp-2) at a merge.                                     *)
(* ------------------------------------------------------------------ *)

Lemma pow2_mono : forall a b, a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros a b H; apply Nat.pow_le_mono_r; lia. Qed.

Definition free_reach_of (p : nat) (C : list nat) : nat :=
  match C with
  | [] => 2 ^ p - 1
  | c :: T => c + 2 ^ (p - S (length T)) - 1
  end.

Fixpoint pinned (p : nat) (d : list nat) {struct d} : list nat :=
  match d with
  | [] => []
  | a :: d' =>
      if a - 1 <=? free_reach_of (pred p) (pinned (pred p) d')
      then pinned p d'
      else a :: pinned (pred p) d'
  end.

Definition free_reach (p : nat) (d : list nat) : nat := free_reach_of p (pinned p d).

Lemma pinned_cons : forall p a d,
  pinned p (a :: d) =
  if a - 1 <=? free_reach (pred p) d then pinned p d else a :: pinned (pred p) d.
Proof. reflexivity. Qed.

Lemma pinned_drop : forall p a d, a - 1 <= free_reach (pred p) d ->
  pinned p (a :: d) = pinned p d.
Proof. intros p a d H. rewrite pinned_cons. apply Nat.leb_le in H. rewrite H. reflexivity. Qed.

Lemma pinned_pin : forall p a d, free_reach (pred p) d < a - 1 ->
  pinned p (a :: d) = a :: pinned (pred p) d.
Proof. intros p a d H. rewrite pinned_cons. apply Nat.leb_gt in H. rewrite H. reflexivity. Qed.

Lemma free_reach_drop : forall p a d, a - 1 <= free_reach (pred p) d ->
  free_reach p (a :: d) = free_reach p d.
Proof. intros p a d H. unfold free_reach. rewrite (pinned_drop p a d H). reflexivity. Qed.

Lemma free_reach_pin : forall p a d, free_reach (pred p) d < a - 1 ->
  free_reach p (a :: d) = a + 2 ^ (p - S (length (pinned (pred p) d))) - 1.
Proof. intros p a d H. unfold free_reach. rewrite (pinned_pin p a d H). reflexivity. Qed.

Lemma free_reach_empty : forall p d, pinned p d = [] -> free_reach p d = 2 ^ p - 1.
Proof. intros p d H. unfold free_reach. rewrite H. reflexivity. Qed.

Lemma free_reach_pinned : forall p d c T, pinned p d = c :: T ->
  free_reach p d = c + 2 ^ (p - S (length T)) - 1.
Proof. intros p d c T H. unfold free_reach. rewrite H. reflexivity. Qed.

Lemma pinned_in : forall d p x, In x (pinned p d) -> In x d.
Proof.
  induction d as [|a d IH]; intros p x H; [exact H|].
  rewrite pinned_cons in H. destruct (a - 1 <=? free_reach (pred p) d).
  - right. eapply IH. eassumption.
  - destruct H as [H|H]; [left; exact H|right; eapply IH; eassumption].
Qed.

Lemma pinned_length : forall d p, length (pinned p d) <= length d.
Proof.
  induction d as [|a d IH]; intros p; [simpl; lia|].
  rewrite pinned_cons. destruct (a - 1 <=? free_reach (pred p) d).
  - specialize (IH p). simpl. lia.
  - specialize (IH (pred p)). simpl. lia.
Qed.

(* One more pebble in hand reaches farther, by at least the last
   doubling, and pins no more pebbles. *)
Lemma free_reach_grows : forall d p, length d <= p ->
  free_reach p d + 2 ^ (p - length (pinned p d)) <= free_reach (S p) d /\
  length (pinned (S p) d) <= length (pinned p d).
Proof.
  induction d as [|a d IH]; intros p Hl.
  - unfold free_reach. simpl. rewrite Nat.sub_0_r. pose proof (pow2_pos p). lia.
  - simpl in Hl. destruct p as [|p]; [lia|].
    assert (Hl' : length d <= p) by lia.
    destruct (IH p Hl') as [IH1 IH2].
    destruct (IH (S p)) as [IH3 IH4]; [lia|].
    pose proof (pinned_length d p) as Hlen.
    assert (Hpow : 2 ^ (p - length (pinned p d)) + 2 ^ (p - length (pinned p d))
                   <= 2 ^ (S p - length (pinned (S p) d))).
    { rewrite <- pow2_succ. apply pow2_mono. lia. }
    destruct (le_gt_dec (a - 1) (free_reach p d)) as [Hlo|Hlo].
    + assert (Hhi : a - 1 <= free_reach (S p) d) by lia.
      rewrite (pinned_drop (S p) a d Hlo), (pinned_drop (S (S p)) a d Hhi),
              (free_reach_drop (S p) a d Hlo), (free_reach_drop (S (S p)) a d Hhi).
      split; assumption.
    + destruct (le_gt_dec (a - 1) (free_reach (S p) d)) as [Hhi|Hhi].
      * rewrite (pinned_pin (S p) a d Hlo), (pinned_drop (S (S p)) a d Hhi),
                (free_reach_pin (S p) a d Hlo), (free_reach_drop (S (S p)) a d Hhi).
        cbn [Nat.pred length]. rewrite !Nat.sub_succ. split; lia.
      * rewrite (pinned_pin (S p) a d Hlo), (pinned_pin (S (S p)) a d Hhi),
                (free_reach_pin (S p) a d Hlo), (free_reach_pin (S (S p)) a d Hhi).
        cbn [Nat.pred length]. rewrite !Nat.sub_succ. split; lia.
Qed.

(* The free reach lies at or beyond every pebble on the board. *)
Lemma free_reach_covers : forall d p x, length d <= p -> In x d -> x <= free_reach p d.
Proof.
  induction d as [|a d IH]; intros p x Hl Hin; [destruct Hin|].
  simpl in Hl. destruct p as [|p]; [lia|].
  destruct (le_gt_dec (a - 1) (free_reach p d)) as [Hd|Hd].
  - rewrite (free_reach_drop (S p) a d Hd). destruct Hin as [<-|Hin].
    + destruct (free_reach_grows d p) as [H _]; [lia|].
      pose proof (pow2_pos (p - length (pinned p d))). lia.
    + apply IH; [lia|assumption].
  - rewrite (free_reach_pin (S p) a d Hd). cbn [Nat.pred]. rewrite Nat.sub_succ.
    pose proof (pow2_pos (p - length (pinned p d))).
    destruct Hin as [<-|Hin]; [lia|].
    specialize (IH p x ltac:(lia) Hin). lia.
Qed.

(* A pebble whose left neighbour is covered is never pinned and changes
   nothing above it: placements and free removals leave the pinned
   pebbles as they were. *)
Lemma a_free_pebble_pins_nothing : forall hi lo k p,
  length (hi ++ lo) < p -> (k = 1 \/ In (k - 1) lo) ->
  pinned p (hi ++ k :: lo) = pinned p (hi ++ lo).
Proof.
  induction hi as [|a hi IH]; intros lo k p Hl Hk.
  - rewrite !app_nil_l in *. apply pinned_drop. destruct Hk as [-> | Hk]; [lia|].
    apply free_reach_covers; [lia|assumption].
  - rewrite <- !app_comm_cons in *. simpl in Hl. rewrite !pinned_cons. unfold free_reach.
    rewrite (IH lo k p ltac:(lia) Hk), (IH lo k (pred p) ltac:(lia) Hk). reflexivity.
Qed.

(* Pebbles stacked above a board either all come off freely or the
   highest pinned one is among them. *)
Lemma pinned_app : forall R d p,
  pinned p (R ++ d) = pinned p d \/
  exists R1 c R2, R = R1 ++ c :: R2 /\
    pinned p (R ++ d) = c :: pinned (pred p) (R2 ++ d) /\
    free_reach (pred p) (R2 ++ d) < c - 1.
Proof.
  induction R as [|a R IH]; intros d p; [left; reflexivity|].
  rewrite <- app_comm_cons.
  destruct (le_gt_dec (a - 1) (free_reach (pred p) (R ++ d))) as [H|H].
  - rewrite (pinned_drop p a _ H).
    destruct (IH d p) as [E|(R1 & c & R2 & E1 & E2 & E3)].
    + left. exact E.
    + right. exists (a :: R1), c, R2. split; [rewrite E1; reflexivity|split; assumption].
  - right. exists [], a, R. rewrite (pinned_pin p a _ H).
    split; [reflexivity|split; [reflexivity|assumption]].
Qed.

(* The wall number of a board held with sp pebbles. *)
Definition wall (sp : nat) (d : list nat) : nat :=
  match pinned sp d with
  | [] => 2 ^ sp - 1
  | [c] => c + 2 ^ (sp - 1) - 1
  | c :: _ :: _ => Nat.max (2 ^ sp - 1) (c + 2 ^ (sp - 2) - 1)
  end.

Lemma wall_single : forall sp d c, pinned sp d = [c] -> wall sp d = c + 2 ^ (sp - 1) - 1.
Proof. intros sp d c H. unfold wall. rewrite H. reflexivity. Qed.

Lemma pinned_single_far : forall d p c, length d <= p -> pinned p d = [c] ->
  2 ^ (pred p) + 1 <= c.
Proof.
  induction d as [|a d IH]; intros p c Hl H; [discriminate|].
  simpl in Hl. destruct (le_gt_dec (a - 1) (free_reach (pred p) d)) as [Hd|Hd].
  - rewrite (pinned_drop p a d Hd) in H. apply IH; [lia|assumption].
  - rewrite (pinned_pin p a d Hd) in H. injection H as Ha Hd'. subst a.
    rewrite (free_reach_empty _ _ Hd') in Hd. pose proof (pow2_pos (pred p)). lia.
Qed.

Lemma wall_ge_base : forall sp d, 2 <= sp -> length d <= sp -> 2 ^ sp - 1 <= wall sp d.
Proof.
  intros sp d Hsp Hl. unfold wall. destruct (pinned sp d) as [|c [|c2 T]] eqn:E; [lia| |lia].
  pose proof (pinned_single_far d sp c Hl E) as H.
  destruct sp as [|sp]; [lia|]. simpl pred in H. replace (S sp - 1) with sp by lia.
  rewrite pow2_succ. lia.
Qed.

Lemma wall_ge_head : forall sp d c T, 2 <= sp -> pinned sp d = c :: T ->
  c + 2 ^ (sp - 2) - 1 <= wall sp d.
Proof.
  intros sp d c T Hsp E. unfold wall. rewrite E. destruct T as [|c2 T]; [|lia].
  assert (2 ^ (sp - 2) <= 2 ^ (sp - 1)) by (apply pow2_mono; lia). lia.
Qed.

Lemma wall_ge_free_reach : forall sp d, free_reach sp d <= wall sp d.
Proof.
  intros sp d. unfold wall, free_reach. destruct (pinned sp d) as [|c [|c2 T]]; simpl.
  - lia.
  - lia.
  - assert (2 ^ (sp - S (S (length T))) <= 2 ^ (sp - 2)) by (apply pow2_mono; lia). lia.
Qed.

Lemma wall_covers : forall sp d x, length d <= sp -> In x d -> x <= wall sp d.
Proof.
  intros sp d x Hl Hin. pose proof (free_reach_covers d sp x Hl Hin).
  pose proof (wall_ge_free_reach sp d). lia.
Qed.

(* Descending boards. *)
Definition dec (d : list nat) : Prop := StronglySorted (fun a b => b < a) d.

Lemma dec_app : forall l1 l2, dec (l1 ++ l2) ->
  dec l1 /\ dec l2 /\ (forall a b, In a l1 -> In b l2 -> b < a).
Proof.
  induction l1 as [|x l1 IH]; intros l2 H; simpl in H.
  - repeat split; [constructor|assumption|intros a b []].
  - apply StronglySorted_inv in H as [H Hf]. rewrite Forall_forall in Hf.
    destruct (IH l2 H) as [H1 [H2 H3]]. repeat split; [|assumption|].
    + constructor; [assumption|]. apply Forall_forall; intros y Hy; apply Hf, in_or_app; auto.
    + intros a b [<-|Ha] Hb; [apply Hf, in_or_app; auto|auto].
Qed.

Lemma dec_snoc : forall l a, dec l -> (forall y, In y l -> a < y) -> dec (l ++ [a]).
Proof.
  induction l as [|x l IH]; intros a D H; simpl.
  - constructor; constructor.
  - apply StronglySorted_inv in D as [D Hf]. rewrite Forall_forall in Hf. constructor.
    + apply IH; [assumption|intros y Hy; apply H; right; assumption].
    + apply Forall_forall. intros y Hy. apply in_app_or in Hy.
      destruct Hy as [Hy|[<-|[]]]; [apply Hf; assumption|apply H; left; reflexivity].
Qed.

Lemma dec_rev : forall c, StronglySorted lt c -> dec (rev c).
Proof.
  induction c as [|a c IH]; intros H; simpl; [constructor|].
  apply StronglySorted_inv in H as [H Hf]. rewrite Forall_forall in Hf.
  apply dec_snoc; [apply IH; assumption|].
  intros y Hy. apply Hf. apply in_rev. assumption.
Qed.

(* Removing any one pebble raises the wall number by at most 2^(sp-2). *)
Theorem a_removal_moves_the_wall_one_step : forall sp hi x lo, 2 <= sp ->
  dec (hi ++ x :: lo) -> length (hi ++ x :: lo) <= sp ->
  wall sp (hi ++ lo) <= wall sp (hi ++ x :: lo) + 2 ^ (sp - 2).
Proof.
  intros sp hi x lo Hsp Hdec Hlen.
  destruct sp as [|[|s]]; [lia|lia|].
  pose proof (wall_ge_base (S (S s)) _ Hsp Hlen) as Hbase.
  assert (Hcov : forall y, In y (hi ++ x :: lo) -> y <= wall (S (S s)) (hi ++ x :: lo))
    by (intros y Hy; apply wall_covers; assumption).
  assert (Hsub : forall y, In y (hi ++ lo) -> In y (hi ++ x :: lo)).
  { intros y Hy. apply in_app_or in Hy. apply in_or_app.
    destruct Hy; [left|right; right]; assumption. }
  replace (S (S s) - 2) with s by lia.
  pose proof (pow2_pos s) as P0. pose proof (pow2_succ s) as P1.
  pose proof (pow2_succ (S s)) as P2.
  assert (Hhead : forall c T, pinned (S (S s)) (hi ++ x :: lo) = c :: T ->
            forall c', c' <= c ->
            c' + 2 ^ S s - 1 <= wall (S (S s)) (hi ++ x :: lo) + 2 ^ s).
  { intros c T Ec c' Hc. pose proof (wall_ge_head (S (S s)) _ c T Hsp Ec) as Hw.
    replace (S (S s) - 2) with s in Hw by lia. lia. }
  unfold wall at 1.
  destruct (pinned (S (S s)) (hi ++ lo)) as [|c' [|c2 T]] eqn:E.
  - lia.
  - (* one pinned pebble after the removal *)
    replace (S (S s) - 1) with (S s) by lia.
    destruct (pinned_app hi lo (S (S s))) as [E1|(R1 & c & R2 & Ehi & E1 & E2)].
    + (* it lies below the removed pebble *)
      rewrite E in E1. symmetry in E1.
      assert (Hc'lo : In c' lo) by (apply (pinned_in lo (S (S s))); rewrite E1; left; reflexivity).
      destruct (dec_app hi (x :: lo) Hdec) as (_ & Dxlo & Dcross).
      apply StronglySorted_inv in Dxlo as [_ Dx]. rewrite Forall_forall in Dx.
      destruct (pinned_app (hi ++ [x]) lo (S (S s))) as [E3|(Q1 & c & Q2 & EQ & E3 & _)];
        rewrite <- app_assoc in E3; change ([x] ++ lo) with (x :: lo) in E3.
      * apply (Hhead c' []); [rewrite E3; exact E1|lia].
      * apply (Hhead c _ E3).
        assert (Hc : In c (hi ++ [x])) by (rewrite EQ; apply in_or_app; right; left; reflexivity).
        apply in_app_or in Hc. destruct Hc as [Hc|[<-|[]]].
        -- pose proof (Dcross c c' Hc (or_intror Hc'lo)). lia.
        -- pose proof (Dx c' Hc'lo). lia.
    + (* it lies above the removed pebble *)
      rewrite E in E1. injection E1 as Ec E1. subst c.
      change (pred (S (S s))) with (S s) in *. symmetry in E1.
      rewrite (free_reach_empty _ _ E1) in E2.
      subst hi.
      assert (Ed : (R1 ++ c' :: R2) ++ x :: lo = R1 ++ c' :: (R2 ++ x :: lo))
        by (rewrite <- app_assoc; reflexivity).
      rewrite Ed in *.
      destruct (dec_app R1 (c' :: R2 ++ x :: lo) Hdec) as (_ & Dlow & Dcross).
      destruct (pinned_app R1 (c' :: R2 ++ x :: lo) (S (S s)))
        as [E3|(Q1 & r & Q2 & EQ & E3 & _)].
      2: { apply (Hhead r _ E3).
           assert (Hr : In r R1) by (rewrite EQ; apply in_or_app; right; left; reflexivity).
           pose proof (Dcross r c' Hr (or_introl eq_refl)). lia. }
      destruct (le_gt_dec (c' - 1) (free_reach (S s) (R2 ++ x :: lo))) as [Hb|Ha].
      2: { apply (Hhead c' (pinned (S s) (R2 ++ x :: lo))); [|lia].
           rewrite E3. apply (pinned_pin (S (S s))). exact Ha. }
      rewrite (pinned_drop (S (S s)) c' _ Hb) in E3.
      repeat (rewrite app_length in Hlen; simpl in Hlen).
      assert (Hlen' : length (R2 ++ lo) <= S s) by (rewrite app_length; lia).
      assert (HL' : forall y, In y (R2 ++ lo) -> y <= 2 ^ S s - 1).
      { intros y Hy. rewrite <- (free_reach_empty (S s) (R2 ++ lo) E1).
        apply free_reach_covers; assumption. }
      destruct (le_gt_dec x (2 ^ S s)) as [Hx|Hx].
      * (* the removed pebble is in the lower half *)
        assert (HL : forall y, In y (R2 ++ x :: lo) -> y <= 2 ^ S s).
        { intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy|[<-|Hy]]; [|exact Hx|].
          - specialize (HL' y (in_or_app _ _ _ (or_introl Hy))). lia.
          - specialize (HL' y (in_or_app _ _ _ (or_intror Hy))). lia. }
        destruct (pinned (S s) (R2 ++ x :: lo)) as [|m T'] eqn:EL.
        -- rewrite (free_reach_empty _ _ EL) in Hb. lia.
        -- rewrite (free_reach_pinned _ _ _ _ EL) in Hb.
           assert (Hm : m <= 2 ^ S s)
             by (apply HL, (pinned_in _ (S s)); rewrite EL; left; reflexivity).
           assert (Hp : 2 ^ (S s - S (length T')) <= 2 ^ s) by (apply pow2_mono; lia).
           lia.
      * (* the removed pebble is in the upper half *)
        destruct R2 as [|r R2].
        2: { exfalso. assert (Hr : r <= 2 ^ S s - 1) by (apply HL'; left; reflexivity).
             change (c' :: (r :: R2) ++ x :: lo) with ((c' :: r :: R2) ++ x :: lo) in Dlow.
             destruct (dec_app _ _ Dlow) as (_ & _ & Dc).
             pose proof (Dc r x (or_intror (or_introl eq_refl)) (or_introl eq_refl)). lia. }
        change ([] ++ x :: lo) with (x :: lo) in *. change ([] ++ lo) with lo in *.
        simpl in Hlen.
        assert (Hpin : free_reach (S s) lo < x - 1) by (rewrite (free_reach_empty _ _ E1); lia).
        rewrite (pinned_pin (S (S s)) x lo Hpin) in E3.
        change (pred (S (S s))) with (S s) in E3. rewrite E1 in E3.
        rewrite (wall_single _ _ _ E3). replace (S (S s) - 1) with (S s) by lia.
        assert (Hlo : length lo <= s) by lia.
        destruct (free_reach_grows lo s Hlo) as [G _].
        rewrite (free_reach_empty _ _ E1) in G.
        assert (Hpin2 : free_reach s lo < x - 1)
          by (pose proof (pow2_pos (s - length (pinned s lo))); lia).
        rewrite (free_reach_pin (S s) x lo Hpin2) in Hb.
        assert (Hp : 2 ^ (S s - S (length (pinned (pred (S s)) lo))) <= 2 ^ s)
          by (apply pow2_mono; lia).
        lia.
  - (* two or more pinned pebbles after the removal *)
    replace (S (S s) - 2) with s by lia.
    assert (Hc' : In c' (hi ++ lo))
      by (apply (pinned_in _ (S (S s))); rewrite E; left; reflexivity).
    pose proof (Hcov c' (Hsub c' Hc')). lia.
Qed.

(* Sorted insertion splits the board around the new square. *)
Lemma ins_split : forall k c, StronglySorted lt c -> ~ In k c ->
  exists A B, c = A ++ B /\ ins k c = A ++ k :: B /\
    (forall y, In y A -> y < k) /\ (forall y, In y B -> k < y).
Proof.
  induction c as [|x r IH]; intros Hs Hn.
  - exists [], []. repeat split; intros y [].
  - apply StronglySorted_inv in Hs as [Hs Hf]. rewrite Forall_forall in Hf.
    simpl. destruct (k <? x) eqn:E1.
    + apply Nat.ltb_lt in E1. exists [], (x :: r). repeat split; [intros y []|].
      intros y [<-|Hy]; [assumption|specialize (Hf y Hy); lia].
    + apply Nat.ltb_ge in E1. destruct (k =? x) eqn:E2.
      * apply Nat.eqb_eq in E2. exfalso. apply Hn. left. symmetry. assumption.
      * apply Nat.eqb_neq in E2.
        destruct (IH Hs) as (A & B & EA & EB & HA & HB); [intro; apply Hn; right; assumption|].
        exists (x :: A), B. repeat split.
        -- simpl. rewrite <- EA. reflexivity.
        -- rewrite EB. reflexivity.
        -- intros y [<-|Hy]; [lia|apply HA; assumption].
        -- assumption.
Qed.

Lemma pinned_place : forall sp c k, good sp c -> ~ In k c -> (k = 1 \/ In (k - 1) c) ->
  length c < sp -> pinned sp (rev (ins k c)) = pinned sp (rev c).
Proof.
  intros sp c k [Hs [Hp Hl]] Hn Hk Hlt.
  destruct (ins_split k c Hs Hn) as (A & B & EA & EB & HA & HB).
  rewrite EB, EA, !rev_app_distr. simpl rev. rewrite <- app_assoc.
  change ([k] ++ rev A) with (k :: rev A).
  apply a_free_pebble_pins_nothing.
  - rewrite app_length, !rev_length. rewrite EA, app_length in Hlt. lia.
  - destruct Hk as [Hk|Hk]; [left; assumption|right]. rewrite EA in Hk.
    apply in_app_or in Hk. destruct Hk as [Hk|Hk]; [apply -> in_rev; assumption|].
    specialize (HB _ Hk). lia.
Qed.

Lemma pinned_unplace : forall sp c k, good sp c -> In k c -> (k = 1 \/ In (k - 1) c) ->
  pinned sp (rev (del k c)) = pinned sp (rev c).
Proof.
  intros sp c k [Hs [Hp Hl]] Hin Hk.
  destruct (in_split k c Hin) as (A & B & E). subst c.
  destruct (ss_app_inv _ _ Hs) as (_ & HkB & _).
  apply StronglySorted_inv in HkB as [_ HB]. rewrite Forall_forall in HB.
  rewrite (del_split A k B Hs), !rev_app_distr. simpl rev. rewrite <- app_assoc.
  change ([k] ++ rev A) with (k :: rev A).
  symmetry. apply a_free_pebble_pins_nothing.
  - rewrite app_length, !rev_length. rewrite app_length in Hl. simpl in Hl. lia.
  - destruct Hk as [Hk|Hk]; [left; assumption|right].
    apply in_app_or in Hk. destruct Hk as [Hk|[Hk|Hk]].
    + apply -> in_rev; assumption.
    + specialize (Hp k Hin). lia.
    + specialize (HB _ Hk). lia.
Qed.

Lemma wall_place : forall sp c k, good sp c -> ~ In k c -> (k = 1 \/ In (k - 1) c) ->
  length c < sp -> wall sp (rev (ins k c)) = wall sp (rev c).
Proof. intros sp c k Hg Hn Hk Hlt. unfold wall. rewrite pinned_place by assumption. reflexivity. Qed.

Lemma wall_unplace : forall sp c k, good sp c -> In k c -> (k = 1 \/ In (k - 1) c) ->
  wall sp (rev (del k c)) = wall sp (rev c).
Proof. intros sp c k Hg Hin Hk. unfold wall. rewrite pinned_unplace by assumption. reflexivity. Qed.

Lemma wall_merge : forall sp c k, 2 <= sp -> good sp c -> In k c ->
  wall sp (rev (del k c)) <= wall sp (rev c) + 2 ^ (sp - 2).
Proof.
  intros sp c k Hsp [Hs [Hp Hl]] Hin.
  destruct (in_split k c Hin) as (A & B & E). subst c.
  pose proof (dec_rev _ Hs) as Hd. rewrite <- (rev_length (A ++ k :: B)) in Hl.
  rewrite (del_split A k B Hs), !rev_app_distr. rewrite rev_app_distr in Hd, Hl.
  simpl rev in *. rewrite <- app_assoc in *.
  change ([k] ++ rev A) with (k :: rev A) in *.
  apply a_removal_moves_the_wall_one_step; assumption.
Qed.

Lemma step_good : forall sp c c1 w, step sp c c1 w -> good sp c -> good sp c1.
Proof.
  intros sp c c1 w H Hg. destruct (step_mstep _ _ _ _ H) as [m Hm].
  eapply mstep_good; eassumption.
Qed.

Lemma reach_good : forall sp c M c', reach sp c M c' -> good sp c -> good sp c'.
Proof. intros sp c M c' H; induction H; eauto using step_good. Qed.

(* A free move leaves the wall number alone; a merge moves it one step. *)
Theorem a_move_moves_the_wall_by_its_toll : forall sp c c1 w, 2 <= sp ->
  step sp c c1 w -> good sp c ->
  wall sp (rev c1) <= wall sp (rev c) + w * 2 ^ (sp - 2).
Proof.
  intros sp c c1 w Hsp H Hg. destruct H.
  - rewrite wall_place by assumption. lia.
  - rewrite wall_unplace by assumption. lia.
  - pose proof (wall_merge sp c k Hsp Hg H). lia.
Qed.

Lemma reach_wall : forall sp c M c', reach sp c M c' -> 2 <= sp -> good sp c ->
  wall sp (rev c') <= wall sp (rev c) + M * 2 ^ (sp - 2).
Proof.
  intros sp c M c' H Hsp. induction H; intros Hg; [lia|].
  pose proof (a_move_moves_the_wall_by_its_toll sp c c1 w Hsp H Hg).
  specialize (IHreach (step_good _ _ _ _ H Hg)).
  rewrite Nat.mul_add_distr_r. lia.
Qed.

(* The ceiling: no play with sp pebbles and M merges passes the wall. *)
Theorem space_merge_upper_bound : forall sp M N, 2 <= sp -> reaches sp M N ->
  N <= 2 ^ sp - 1 + M * 2 ^ (sp - 2).
Proof.
  intros sp M N Hsp (c' & Hr & Hin).
  pose proof (reach_wall sp [] M c' Hr Hsp (good_empty sp)) as H.
  destruct (reach_good _ _ _ _ Hr (good_empty sp)) as (_ & _ & Hl).
  assert (HN : N <= wall sp (rev c')).
  { apply wall_covers; [rewrite rev_length; assumption|apply -> in_rev; assumption]. }
  change (wall sp (rev [])) with (2 ^ sp - 1) in H. lia.
Qed.


(* Read "a merge has occurred" on the very same legal plays used to
   establish the strip wall. The meter counts each paid lift, including
   later ones after the first rise. *)
Require UniversalCertificationCost.
Module StripMeter.
Import UniversalCertificationCost.
Definition update (s : list nat * bool) (i : move) :=
  let '(c,seen) := s in
  match i with
  | Place k => (ins k c,seen)
  | Unplace k => (del k c,seen)
  | Merge k => (del k c,true)
  end.
Definition price i := match i with Merge _ => 1 | _ => 0 end.
Definition machine : CertificationSystem.
Proof.
  refine (mk_cert_system (list nat * bool) move update price snd _).
  intros [c b] [k|k|k]; simpl; intros; try congruence; lia.
Defined.

Lemma faithful sp c ms m d (H : play sp c ms m d) b :
  cs_run machine ms (c,b) = (d,b || negb (m =? 0)) /\
  cs_total_cost machine ms = m.
Proof.
  revert b. induction H as [c|c i d w tail m e step rest IH]; intros b.
  - simpl. rewrite orb_false_r. auto.
  - destruct step; simpl; try apply IH.
    destruct (IH true) as [run cost]. rewrite run, cost, orb_true_r. auto.
Qed.

Theorem strip_price sp ms m d n :
  2 <= sp -> play sp [] ms m d -> In n d ->
  n <= 2 ^ sp - 1 + cs_total_cost machine ms * 2 ^ (sp - 2) /\
  (cs_cert machine (cs_run machine ms ([],false)) = true <-> 1 <= m).
Proof.
  intros room legal target. destruct (faithful _ _ _ _ _ legal false) as [run bill].
  split.
  - rewrite bill. apply space_merge_upper_bound; auto.
    exists d. split; [exact (play_reach _ _ _ _ _ legal)|exact target].
  - split.
    + intro raised. rewrite <- bill.
      exact (universal_nfi_any_substrate machine ms ([],false) eq_refl raised).
    + rewrite run. destruct m; [lia|reflexivity].
Qed.
End StripMeter.
Print Assumptions StripMeter.strip_price.

(* The space-merge law, for every number of pebbles from two up and
   every number of merges. *)
Theorem space_merge_law : forall sp M, 2 <= sp ->
  reaches sp M (2 ^ sp - 1 + M * 2 ^ (sp - 2)) /\
  (forall N, reaches sp M N -> N <= 2 ^ sp - 1 + M * 2 ^ (sp - 2)).
Proof.
  intros sp M Hsp. split.
  - apply space_merge_lower_bound. assumption.
  - intros N HN. apply space_merge_upper_bound; assumption.
Qed.

(* Spending fewer merges than the budget does not pass the wall either. *)
Corollary space_merge_wall_within_budget : forall sp M M' N, 2 <= sp -> M' <= M ->
  reaches sp M' N -> N <= 2 ^ sp - 1 + M * 2 ^ (sp - 2).
Proof.
  intros sp M M' N Hsp HM H. pose proof (space_merge_upper_bound sp M' N Hsp H).
  assert (M' * 2 ^ (sp - 2) <= M * 2 ^ (sp - 2)) by (apply Nat.mul_le_mono_r; assumption).
  lia.
Qed.

(* The least number of merges that reaches square N with sp pebbles. *)
Corollary merges_needed : forall sp M N, 2 <= sp -> reaches sp M N ->
  N - (2 ^ sp - 1) <= M * 2 ^ (sp - 2).
Proof. intros sp M N Hsp H. pose proof (space_merge_upper_bound sp M N Hsp H). lia. Qed.

(* One pebble alone reaches square one and never merges. *)
Lemma one_pebble_step : forall c c1 w, step 1 c c1 w -> (c = [] \/ c = [1]) ->
  (c1 = [] \/ c1 = [1]) /\ w = 0.
Proof.
  intros c c1 w H Hc. destruct H as [c k Hk Hn Hl Hlen|c k Hin Hl|c k Hin Hk Hn].
  - destruct Hc as [-> | ->]; [|simpl in Hlen; lia].
    destruct Hl as [-> | []]. split; [right; reflexivity|reflexivity].
  - destruct Hc as [-> | ->]; [destruct Hin|]. destruct Hin as [<-|[]].
    split; [left; reflexivity|reflexivity].
  - destruct Hc as [-> | ->]; [destruct Hin|]. destruct Hin as [<-|[]]. lia.
Qed.

Theorem one_pebble_reaches_one_square : forall M N, reaches 1 M N -> N = 1 /\ M = 0.
Proof.
  intros M N (c' & Hr & Hin).
  assert (H : forall c M c', reach 1 c M c' -> (c = [] \/ c = [1]) ->
            (c' = [] \/ c' = [1]) /\ M = 0).
  { clear. intros c M c' H. induction H; intros Hc; [split; [assumption|reflexivity]|].
    destruct (one_pebble_step _ _ _ H Hc) as [Hc1 ->].
    destruct (IHreach Hc1) as [Hc2 ->]. split; [assumption|reflexivity]. }
  destruct (H _ _ _ Hr (or_introl eq_refl)) as [[-> | ->] ->]; [destruct Hin|].
  destruct Hin as [<-|[]]. split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 11. The pinned pebbles are a normal form.                      *)
(* Free moves never change which pebbles are pinned, every board can   *)
(* be walked to its pinned pebbles by free moves, and so the free      *)
(* reach is exactly the farthest square a board reaches without a      *)
(* merge.                                                              *)
(* ------------------------------------------------------------------ *)

Lemma mstep_place_inv : forall p c k c1 w, mstep p c (Place k) c1 w ->
  c1 = ins k c /\ w = 0 /\ 1 <= k /\ ~ In k c /\ (k = 1 \/ In (k - 1) c) /\ length c < p.
Proof. intros p c k c1 w H. inversion H; subst. repeat split; assumption. Qed.

Lemma mstep_unplace_inv : forall p c k c1 w, mstep p c (Unplace k) c1 w ->
  c1 = del k c /\ w = 0 /\ In k c /\ (k = 1 \/ In (k - 1) c).
Proof. intros p c k c1 w H. inversion H; subst. repeat split; assumption. Qed.

Lemma mstep_merge_inv : forall p c k c1 w, mstep p c (Merge k) c1 w -> w = 1.
Proof. intros p c k c1 w H. inversion H; subst. reflexivity. Qed.

Lemma mstep_keeps_the_pinned : forall sp c m c1 w, mstep sp c m c1 w -> w = 0 -> good sp c ->
  pinned sp (rev c1) = pinned sp (rev c).
Proof.
  intros sp c m c1 w H Hw Hg. destruct H; [| |discriminate].
  - apply pinned_place; assumption.
  - apply pinned_unplace; assumption.
Qed.

Lemma play_keeps_the_pinned : forall sp c ms M c', play sp c ms M c' -> M = 0 -> good sp c ->
  pinned sp (rev c') = pinned sp (rev c).
Proof.
  intros sp c ms M c' H. induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros HM Hg; [reflexivity|].
  assert (Hw : w = 0) by lia. assert (HM0 : M = 0) by lia.
  rewrite (IH HM0 (mstep_good _ _ _ _ _ Hm Hg)).
  apply (mstep_keeps_the_pinned _ _ _ _ _ Hm Hw Hg).
Qed.

Theorem free_moves_keep_the_pinned_pebbles : forall sp c ms c', play sp c ms 0 c' ->
  good sp c -> pinned sp (rev c') = pinned sp (rev c).
Proof. intros sp c ms c' H Hg. exact (play_keeps_the_pinned _ _ _ _ _ H eq_refl Hg). Qed.

Theorem no_free_play_passes_the_free_reach : forall sp c ms c' x, play sp c ms 0 c' ->
  good sp c -> In x c' -> x <= free_reach sp (rev c).
Proof.
  intros sp c ms c' x H Hg Hin.
  destruct (play_good _ _ _ _ _ H Hg) as (_ & _ & Hl).
  assert (E : free_reach sp (rev c) = free_reach sp (rev c')).
  { unfold free_reach. rewrite (free_moves_keep_the_pinned_pebbles _ _ _ _ H Hg). reflexivity. }
  rewrite E. apply free_reach_covers; [rewrite rev_length; assumption|apply -> in_rev; assumption].
Qed.

(* A free play never places a square beyond the free reach. *)
Lemma free_play_frontier : forall sp c ms M c', play sp c ms M c' -> M = 0 -> good sp c ->
  forall f, free_reach sp (rev c) <= f -> frs f ms = f.
Proof.
  intros sp c ms M c' H. induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros HM Hg f Hf; [reflexivity|].
  assert (Hw : w = 0) by lia. assert (HM0 : M = 0) by lia.
  pose proof (mstep_good _ _ _ _ _ Hm Hg) as Hg1.
  assert (E : free_reach sp (rev c1) = free_reach sp (rev c)).
  { unfold free_reach. rewrite (mstep_keeps_the_pinned _ _ _ _ _ Hm Hw Hg). reflexivity. }
  assert (Hfr : fr f m = f).
  { destruct m as [k|k|k]; simpl; [|reflexivity|reflexivity].
    destruct (mstep_place_inv _ _ _ _ _ Hm) as (-> & _).
    destruct Hg1 as (_ & _ & Hl1).
    assert (Hk : k <= free_reach sp (rev (ins k c))).
    { apply free_reach_covers; [rewrite rev_length; assumption|].
      apply -> in_rev. apply in_ins. left. reflexivity. }
    lia. }
  simpl. rewrite Hfr. apply (IH HM0 Hg1). lia.
Qed.

Lemma ins_snoc : forall k c a, k < a -> ins k (c ++ [a]) = ins k c ++ [a].
Proof.
  intros k c a Hk. induction c as [|x r IH]; simpl.
  - apply Nat.ltb_lt in Hk. rewrite Hk. reflexivity.
  - destruct (k <? x); [reflexivity|]. destruct (k =? x); [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma del_snoc : forall k c a, k <> a -> del k (c ++ [a]) = del k c ++ [a].
Proof.
  intros k c a Hk. unfold del. rewrite filter_app. simpl.
  destruct (a =? k) eqn:E; [apply Nat.eqb_eq in E; congruence|reflexivity].
Qed.

(* A free move below a pebble a is a free move of the larger board. *)
Lemma mstep_under_a_pebble : forall p c m c1 w a, mstep p c m c1 w -> w = 0 ->
  (forall x, In x c -> x < a) -> (forall x, In x c1 -> x < a) ->
  mstep (S p) (c ++ [a]) m (c1 ++ [a]) 0.
Proof.
  intros p c m c1 w a H Hw Hc Hc1.
  destruct H as [c k Hk1 Hn Hl Hlen|c k Hin Hl|c k Hin Hk2 Hn]; [| |discriminate].
  - assert (Hk : k < a) by (apply Hc1, in_ins; left; reflexivity).
    apply mstep_place_eq.
    + assumption.
    + intro Hin. apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]]; [contradiction|lia].
    + destruct Hl as [-> | Hl]; [left; reflexivity|right; apply in_or_app; left; assumption].
    + rewrite app_length. simpl. lia.
    + symmetry. apply ins_snoc. assumption.
  - assert (Hk : k < a) by (apply Hc; assumption).
    apply mstep_unplace_eq.
    + apply in_or_app; left; assumption.
    + destruct Hl as [-> | Hl]; [left; reflexivity|right; apply in_or_app; left; assumption].
    + symmetry. apply del_snoc. lia.
Qed.

Lemma play_under_a_pebble : forall p c ms M c', play p c ms M c' -> M = 0 ->
  forall f a, good p c -> bounded c f -> frs f ms < a ->
  play (S p) (c ++ [a]) ms 0 (c' ++ [a]).
Proof.
  intros p c ms M c' H. induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros HM f a Hg Hb Hf; [constructor|].
  assert (Hw : w = 0) by lia. assert (HM0 : M = 0) by lia.
  destruct (mstep_frontier _ _ _ _ _ f Hm Hg Hb) as (Hb1 & _ & _).
  simpl in Hf. pose proof (frs_mono ms (fr f m)) as Hmono.
  assert (Hff : f <= fr f m) by (destruct m; simpl; lia).
  apply (play_cons (S p) (c ++ [a]) m (c1 ++ [a]) 0 ms 0 (c2 ++ [a])).
  - apply (mstep_under_a_pebble _ _ _ _ _ a Hm Hw).
    + intros x Hx. specialize (Hb x Hx). lia.
    + intros x Hx. specialize (Hb1 x Hx). lia.
  - apply (IH HM0 (fr f m) a (mstep_good _ _ _ _ _ Hm Hg) Hb1 Hf).
Qed.

(* A free play that gets past f first holds square f + 1 with nothing beyond it. *)
Lemma a_free_play_stops_on_the_way : forall p c ms M c', play p c ms M c' -> M = 0 ->
  forall f, bounded c f -> (exists x, In x c' /\ f < x) ->
  exists ms1 c1, play p c ms1 0 c1 /\ In (S f) c1 /\ frs f ms1 = S f.
Proof.
  intros p c ms M c' H. induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros HM f Hb (x & Hx & Hfx).
  - specialize (Hb x Hx). lia.
  - assert (Hw : w = 0) by lia. assert (HM0 : M = 0) by lia. subst w.
    destruct m as [k|k|k].
    + destruct (mstep_place_inv _ _ _ _ _ Hm) as (E & _ & Hk1 & _ & Hl & _).
      destruct (le_gt_dec k f) as [Hk|Hk].
      * assert (Hb1 : bounded c1 f).
        { subst c1. intros y Hy. apply in_ins in Hy. destruct Hy as [-> | Hy]; [assumption|apply Hb; assumption]. }
        destruct (IH HM0 f Hb1 (ex_intro _ x (conj Hx Hfx))) as (ms1 & c3 & P1 & I1 & F1).
        exists (Place k :: ms1), c3. split; [|split; [assumption|]].
        -- apply (play_cons p c (Place k) c1 0 ms1 0 c3 Hm P1).
        -- simpl. rewrite Nat.max_l by assumption. assumption.
      * assert (Ek : k = S f).
        { destruct Hl as [-> | Hl]; [lia|]. specialize (Hb _ Hl). lia. }
        subst k. exists [Place (S f)], c1. split; [apply play_one; assumption|split].
        -- subst c1. apply in_ins. left. reflexivity.
        -- simpl. lia.
    + destruct (mstep_unplace_inv _ _ _ _ _ Hm) as (E & _ & Hin & Hl).
      assert (Hb1 : bounded c1 f).
      { subst c1. intros y Hy. apply in_del in Hy. apply Hb. tauto. }
      destruct (IH HM0 f Hb1 (ex_intro _ x (conj Hx Hfx))) as (ms1 & c3 & P1 & I1 & F1).
      exists (Unplace k :: ms1), c3. split; [|split; [assumption|]].
      * apply (play_cons p c (Unplace k) c1 0 ms1 0 c3 Hm P1).
      * simpl. assumption.
    + pose proof (mstep_merge_inv _ _ _ _ _ Hm). discriminate.
Qed.

Lemma mstep_more_room : forall p q c m c1 w, mstep p c m c1 w -> p <= q -> mstep q c m c1 w.
Proof. intros p q c m c1 w H Hpq. destruct H; constructor; try assumption. lia. Qed.

Lemma play_more_room : forall p q c ms M c', play p c ms M c' -> p <= q -> play q c ms M c'.
Proof. intros p q c ms M c' H Hpq. induction H; econstructor; eauto using mstep_more_room. Qed.

(* From its pinned pebbles a board climbs Bennett's ladder to the free reach. *)
Lemma the_pinned_board_reaches_the_free_reach : forall p c, good p c ->
  (exists ms, play p c ms 0 (rev (pinned p (rev c)))) -> 1 <= free_reach p (rev c) ->
  exists ms c1, play p c ms 0 c1 /\ In (free_reach p (rev c)) c1.
Proof.
  intros p c Hg (ms & Hplay) Hpos.
  pose proof (play_good _ _ _ _ _ Hplay Hg) as HgB.
  destruct (pinned p (rev c)) as [|c0 T] eqn:E.
  - rewrite (free_reach_empty _ _ E) in *. simpl in Hplay, HgB.
    destruct p as [|k]; [simpl in Hpos; lia|].
    exists (ms ++ ladder (S k) 0), (ins_all (tower (S k) 0) []). split.
    + eapply play_app_zero; [exact Hplay|].
      apply ladder_reaches_the_tower; [assumption|left; reflexivity|intros x []|simpl; lia].
    + apply in_ins_all. left. apply (tower_top k 0).
  - rewrite (free_reach_pinned _ _ _ _ E) in *. simpl rev in Hplay, HgB.
    remember (p - S (length T)) as k eqn:Ek.
    assert (HlB : S (length T) <= p).
    { destruct HgB as (_ & _ & Hl). rewrite app_length, rev_length in Hl. simpl in Hl. lia. }
    assert (HbB : forall x, In x (rev T ++ [c0]) -> x <= c0).
    { destruct HgB as (Hs & _ & _). destruct (ss_app_inv _ _ Hs) as (_ & _ & Hc).
      intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx|[<-|[]]]; [|lia].
      specialize (Hc x c0 Hx (or_introl eq_refl)). lia. }
    exists (ms ++ ladder k c0), (ins_all (tower k c0) (rev T ++ [c0])). split.
    + eapply play_app_zero; [exact Hplay|].
      apply ladder_reaches_the_tower.
      * assumption.
      * right. apply in_or_app. right. left. reflexivity.
      * intros x Hx. left. apply HbB. assumption.
      * rewrite app_length, rev_length. simpl. lia.
    + apply in_ins_all. destruct k as [|k'].
      * right. apply in_or_app. right. left. simpl. lia.
      * left. apply (tower_top k' c0).
Qed.

Lemma normal_form : forall c p, good p c ->
  (exists ms, play p c ms 0 (rev (pinned p (rev c)))) /\
  (1 <= free_reach p (rev c) ->
   exists ms c1, play p c ms 0 c1 /\ In (free_reach p (rev c)) c1).
Proof.
  induction c as [|a c IH] using rev_ind; intros p Hg.
  - assert (Ha : exists ms, play p [] ms 0 (rev (pinned p (rev [])))) by (exists []; constructor).
    split; [exact Ha|]. apply the_pinned_board_reaches_the_free_reach; assumption.
  - assert (Ha : exists ms, play p (c ++ [a]) ms 0 (rev (pinned p (rev (c ++ [a]))))).
    { destruct Hg as (Hs & Hpos & Hl).
      destruct (ss_app_inv _ _ Hs) as (Hsc & _ & Hlt).
      assert (Hca : forall x, In x c -> x < a) by (intros x Hx; apply (Hlt x a Hx); left; reflexivity).
      assert (Ha1 : 1 <= a) by (apply Hpos, in_or_app; right; left; reflexivity).
      rewrite app_length in Hl. simpl in Hl.
      destruct p as [|p]; [lia|].
      assert (Hgc : good p c).
      { repeat split; [assumption|intros x Hx; apply Hpos, in_or_app; left; assumption|lia]. }
      assert (HgcS : good (S p) c).
      { destruct Hgc as (H1 & H2 & H3). repeat split; [assumption|assumption|lia]. }
      assert (HgA : good (S p) (c ++ [a])).
      { repeat split; [assumption|assumption|rewrite app_length; simpl; lia]. }
      rewrite rev_unit.
      destruct (le_gt_dec (a - 1) (free_reach p (rev c))) as [Hloose|Hpin].
      + rewrite (pinned_drop (S p) a (rev c) Hloose).
        destruct (proj1 (IH (S p) HgcS)) as (ms2 & P2).
        assert (Hoff : exists ms0, play (S p) (c ++ [a]) ms0 0 c).
        { assert (Hdel : del a (c ++ [a]) = c) by (rewrite (del_split c a [] Hs); apply app_nil_r).
          destruct (Nat.eq_dec a 1) as [Ea|Ha2].
          - subst a. exists [Unplace 1]. apply play_one. apply mstep_unplace_eq.
            + apply in_or_app; right; left; reflexivity.
            + left; reflexivity.
            + symmetry; assumption.
          - destruct (in_dec Nat.eq_dec (a - 1) c) as [Hin|Hnin].
            + exists [Unplace a]. apply play_one. apply mstep_unplace_eq.
              * apply in_or_app; right; left; reflexivity.
              * right; apply in_or_app; left; assumption.
              * symmetry; assumption.
            + assert (Hb : bounded c (a - 2)).
              { intros x Hx. specialize (Hca x Hx).
                assert (x <> a - 1) by (intro; subst; contradiction). lia. }
              assert (Hpos1 : 1 <= free_reach p (rev c)) by lia.
              destruct (proj2 (IH p Hgc) Hpos1) as (ms3 & c3 & P3 & I3).
              assert (Hex : exists x, In x c3 /\ a - 2 < x)
                by (exists (free_reach p (rev c)); split; [assumption|lia]).
              destruct (a_free_play_stops_on_the_way _ _ _ _ _ P3 eq_refl (a - 2) Hb Hex)
                as (ms1 & c1 & P1 & I1 & F1).
              replace (S (a - 2)) with (a - 1) in I1, F1 by lia.
              assert (Hfr : frs (a - 2) ms1 < a) by lia.
              pose proof (play_under_a_pebble _ _ _ _ _ P1 eq_refl (a - 2) a Hgc Hb Hfr) as Q1.
              destruct (play_good _ _ _ _ _ Q1 HgA) as (Hs1 & _ & _).
              exists (ms1 ++ Unplace a :: undo ms1).
              eapply play_app_zero; [exact Q1|].
              apply (play_cons (S p) (c1 ++ [a]) (Unplace a) c1 0 (undo ms1) 0 c).
              * apply mstep_unplace_eq.
                -- apply in_or_app; right; left; reflexivity.
                -- right; apply in_or_app; left; assumption.
                -- rewrite (del_split c1 a [] Hs1). symmetry. apply app_nil_r.
              * apply (play_more_room p (S p)); [|lia]. apply play_undo; assumption. }
        destruct Hoff as (ms0 & P0). exists (ms0 ++ ms2). eapply play_app_zero; eassumption.
      + rewrite (pinned_pin (S p) a (rev c) Hpin).
        change (rev (a :: pinned (pred (S p)) (rev c))) with (rev (pinned p (rev c)) ++ [a]).
        destruct (proj1 (IH p Hgc)) as (ms2 & P2). exists ms2.
        apply (play_under_a_pebble _ _ _ _ _ P2 eq_refl (free_reach p (rev c)) a Hgc).
        * intros x Hx. apply free_reach_covers; [rewrite rev_length; apply Hgc|apply -> in_rev; assumption].
        * rewrite (free_play_frontier _ _ _ _ _ P2 eq_refl Hgc _ (le_n _)). lia. }
    split; [exact Ha|]. apply the_pinned_board_reaches_the_free_reach; assumption.
Qed.

(* Every board walks to its pinned pebbles by free moves. *)
Theorem every_board_walks_to_its_pinned_pebbles : forall sp c, good sp c ->
  exists ms, play sp c ms 0 (rev (pinned sp (rev c))).
Proof. intros sp c Hg. exact (proj1 (normal_form c sp Hg)). Qed.

(* The free reach is the farthest square a board reaches without a merge. *)
Theorem the_free_reach_is_exact : forall sp c, good sp c ->
  (forall ms c' x, play sp c ms 0 c' -> In x c' -> x <= free_reach sp (rev c)) /\
  (1 <= free_reach sp (rev c) ->
   exists ms c', play sp c ms 0 c' /\ In (free_reach sp (rev c)) c').
Proof.
  intros sp c Hg. split.
  - intros ms c' x H Hin. exact (no_free_play_passes_the_free_reach _ _ _ _ _ H Hg Hin).
  - exact (proj2 (normal_form c sp Hg)).
Qed.

(* Two boards are joined by free moves exactly when the same pebbles
   are pinned on both. *)
Theorem the_pinned_pebbles_name_the_class : forall sp c1 c2, good sp c1 -> good sp c2 ->
  ((exists ms, play sp c1 ms 0 c2) <-> pinned sp (rev c1) = pinned sp (rev c2)).
Proof.
  intros sp c1 c2 Hg1 Hg2. split.
  - intros (ms & H). symmetry. exact (free_moves_keep_the_pinned_pebbles _ _ _ _ H Hg1).
  - intros E. destruct (every_board_walks_to_its_pinned_pebbles sp c1 Hg1) as (ms1 & P1).
    destruct (every_board_walks_to_its_pinned_pebbles sp c2 Hg2) as (ms2 & P2).
    rewrite E in P1. exists (ms1 ++ undo ms2).
    eapply play_app_zero; [exact P1|]. apply play_undo; assumption.
Qed.

(* A board is reached from the empty board without a merge exactly when
   none of its pebbles is pinned. *)
Corollary boards_reached_for_free_have_no_pinned_pebble : forall sp c, good sp c ->
  ((exists ms, play sp [] ms 0 c) <-> pinned sp (rev c) = []).
Proof.
  intros sp c Hg.
  destruct (the_pinned_pebbles_name_the_class sp [] c (good_empty sp) Hg) as [H1 H2].
  split; intro H; [symmetry; apply H1; assumption|apply H2; symmetry; exact H].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 12. The linear-time law in one statement.                      *)
(* ------------------------------------------------------------------ *)

Theorem linear_time_law : forall sp M, 2 <= sp ->
  (exists ms c', play sp [] ms M c' /\ visits sp ms (tri sp + (sp - 1) * M) /\
     length ms + sp = 2 * (tri sp + (sp - 1) * M)) /\
  (forall ms c' N, play sp [] ms M c' -> visits sp ms N -> length ms + sp = 2 * N ->
     N <= tri sp + (sp - 1) * M).
Proof.
  intros sp M Hsp. split.
  - destruct (linear_time_schedule sp M Hsp) as [ms [c' [P [Hin Hl]]]].
    exists ms, c'. repeat split; [assumption| |assumption].
    exists ms, [], M, c'. rewrite app_nil_r. repeat split; assumption.
  - intros ms c' N P V Ht. eapply linear_time_ceiling; eassumption.
Qed.

(* With a single pebble a play of exactly 2N - 1 moves cannot merge, so
   the schedule of Part 8 needs at least two pebbles. *)
Theorem one_pebble_linear_time_spends_no_merge : forall ms M c' N,
  play 1 [] ms M c' -> visits 1 ms N -> length ms + 1 = 2 * N -> M = 0.
Proof.
  intros ms M c' N P V Ht.
  pose proof (linear_time_ceiling _ _ _ _ _ P V Ht) as Hc. simpl in Hc.
  destruct V as [ms1 [ms2 [M1 [c1 [_ [P1 Hin]]]]]].
  pose proof (play_good _ _ _ _ _ P1 (good_empty 1)) as [_ [Hp _]].
  specialize (Hp _ Hin).
  assert (Hlen : length ms = 1) by lia.
  destruct ms as [|m [|m' ms]]; simpl in Hlen; try lia.
  inversion P as [|c m0 c1' w ms0 M0 c2 Hm Hp0]; subst.
  inversion Hp0; subst. inversion Hm; subst; [lia|lia|contradiction].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 13. The time law between the walls: splitting a play.          *)
(* A play is cut at a square j into its moves at or below j and its    *)
(* moves above j, and each half is a play of the same game.            *)
(* ------------------------------------------------------------------ *)

Definition sq (m : move) : nat :=
  match m with Place k => k | Unplace k => k | Merge k => k end.

Definition exec (m : move) (c : list nat) : list nat :=
  match m with Place k => ins k c | Unplace k => del k c | Merge k => del k c end.

(* The boards a play passes through after its first move. *)
Fixpoint trace (c : list nat) (ms : list move) : list (list nat) :=
  match ms with [] => [] | m :: r => exec m c :: trace (exec m c) r end.

Fixpoint mcount (ms : list move) : nat :=
  match ms with
  | [] => 0
  | Merge _ :: r => S (mcount r)
  | _ :: r => mcount r
  end.

Lemma mstep_exec : forall sp c m c1 w, mstep sp c m c1 w -> c1 = exec m c.
Proof. intros sp c m c1 w H; destruct H; reflexivity. Qed.

Lemma mstep_mcount : forall sp c m c1 w r, mstep sp c m c1 w -> mcount (m :: r) = w + mcount r.
Proof. intros sp c m c1 w r H; destruct H; reflexivity. Qed.

Lemma play_mcount : forall sp c ms M c', play sp c ms M c' -> M = mcount ms.
Proof.
  intros sp c ms M c' H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; [reflexivity|].
  rewrite (mstep_mcount _ _ _ _ _ ms Hm). lia.
Qed.

Lemma mcount_app : forall a b, mcount (a ++ b) = mcount a + mcount b.
Proof.
  induction a as [|m a IH]; intros b; simpl; [reflexivity|].
  destruct m; rewrite IH; reflexivity.
Qed.

Lemma trace_good : forall sp c ms M c', play sp c ms M c' -> good sp c ->
  Forall (good sp) (trace c ms).
Proof.
  intros sp c ms M c' H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hg; simpl; [constructor|].
  rewrite <- (mstep_exec _ _ _ _ _ Hm).
  pose proof (mstep_good _ _ _ _ _ Hm Hg) as Hg1. constructor; auto.
Qed.

Lemma trace_last : forall sp c ms M c', play sp c ms M c' -> ms <> [] -> In c' (trace c ms).
Proof.
  intros sp c ms M c' H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hne; [congruence|].
  simpl. rewrite <- (mstep_exec _ _ _ _ _ Hm).
  destruct ms as [|m' ms']; [inversion Hp; subst; left; reflexivity|].
  right; apply IH; discriminate.
Qed.

(* A play whose boards never hold more than q pebbles is a play with q pebbles. *)
Lemma play_tight : forall sp q c ms M c', play sp c ms M c' ->
  Forall (fun B => length B <= q) (trace c ms) -> play q c ms M c'.
Proof.
  intros sp q c ms M c' H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros HF; [constructor|].
  simpl in HF. rewrite <- (mstep_exec _ _ _ _ _ Hm) in HF. inversion HF as [|B l HB HF']; subst.
  econstructor; [|apply IH; assumption].
  destruct Hm as [c k Hk1 Hn Hl Hlen|c k Hin Hl|c k Hin Hk2 Hn].
  - constructor; try assumption. rewrite length_ins in HB by assumption. lia.
  - constructor; assumption.
  - constructor; assumption.
Qed.

(* Cutting a play where its trace is cut. *)
Lemma trace_split : forall l1 sp c ms M c' x l2, play sp c ms M c' -> trace c ms = l1 ++ x :: l2 ->
  exists ms1 ms2 M1 M2, ms = ms1 ++ ms2 /\ play sp c ms1 M1 x /\ play sp x ms2 M2 c' /\
    M = M1 + M2 /\ trace c ms1 = l1 ++ [x] /\ trace x ms2 = l2 /\ ms1 <> [].
Proof.
  induction l1 as [|y l1 IH]; intros sp c ms M c' x l2 Hp Ht.
  - destruct Hp as [c|c m c1 w ms M c2 Hm Hp]; simpl in Ht; [discriminate|].
    pose proof (mstep_exec _ _ _ _ _ Hm) as E. injection Ht as E1 E2. subst.
    exists [m], ms, w, M. repeat split; try assumption.
    + apply play_one; assumption.
    + discriminate.
  - destruct Hp as [c|c m c1 w ms M c2 Hm Hp]; simpl in Ht; [discriminate|].
    pose proof (mstep_exec _ _ _ _ _ Hm) as E. injection Ht as E1 E2. subst y.
    rewrite <- E in E2.
    destruct (IH _ _ _ _ _ _ _ Hp E2) as (ms1 & ms2 & M1 & M2 & -> & P1 & P2 & -> & T1 & T2 & _).
    exists (m :: ms1), ms2, (w + M1), M2. repeat split; try assumption.
    + econstructor; eassumption.
    + lia.
    + simpl. rewrite <- E, T1. reflexivity.
    + discriminate.
Qed.

(* The last element of a list with a decidable property. *)
Lemma last_such : forall (A : Type) (P : A -> Prop), (forall x, {P x} + {~ P x}) ->
  forall l, Exists P l -> exists l1 x l2, l = l1 ++ x :: l2 /\ P x /\ Forall (fun y => ~ P y) l2.
Proof.
  intros A P Pdec; induction l as [|y r IH]; intros HE; [inversion HE|].
  destruct (Exists_dec P r Pdec) as [Hr|Hr].
  - destruct (IH Hr) as (l1 & x & l2 & -> & Hx & Hl2).
    exists (y :: l1), x, l2; repeat split; assumption.
  - exists [], y, r; repeat split.
    + inversion HE; subst; [assumption|contradiction].
    + apply Forall_Exists_neg; assumption.
Qed.

Lemma least_true : forall (Q : nat -> Prop), (forall j, {Q j} + {~ Q j}) -> forall n, Q n -> ~ Q 0 ->
  exists m, 1 <= m <= n /\ Q m /\ ~ Q (m - 1).
Proof.
  intros Q Qdec; induction n as [|n IH]; intros Hn H0; [contradiction|].
  destruct (Qdec n) as [Hq|Hq].
  - destruct (IH Hq H0) as (m & Hm & Hqm & Hnm). exists m; repeat split; try assumption; lia.
  - exists (S n); repeat split; try lia; try assumption.
    replace (S n - 1) with n by lia; assumption.
Qed.

(* ---------- the low squares ---------- *)

Definition lowb (j : nat) (c : list nat) : list nat := filter (fun x => x <=? j) c.
Definition lowm (j : nat) (ms : list move) : list move := filter (fun m => sq m <=? j) ms.

Lemma in_lowb : forall j c x, In x (lowb j c) <-> In x c /\ x <= j.
Proof. intros j c x; unfold lowb; rewrite filter_In, Nat.leb_le; tauto. Qed.

Lemma sorted_lowb : forall j c, StronglySorted lt c -> StronglySorted lt (lowb j c).
Proof. intros; apply sorted_filter; assumption. Qed.

Lemma length_lowb : forall j c, length (lowb j c) <= length c.
Proof.
  intros j c; unfold lowb; induction c as [|x r IH]; simpl; [lia|].
  destruct (x <=? j); simpl; lia.
Qed.

Lemma lowb_ins_low : forall j k c, StronglySorted lt c -> k <= j -> lowb j (ins k c) = ins k (lowb j c).
Proof.
  intros j k c Hs Hk; apply sorted_ext.
  - apply sorted_lowb, sorted_ins; assumption.
  - apply sorted_ins, sorted_lowb; assumption.
  - intros x; rewrite in_lowb, !in_ins, in_lowb. intuition lia.
Qed.

Lemma lowb_ins_high : forall j k c, StronglySorted lt c -> j < k -> lowb j (ins k c) = lowb j c.
Proof.
  intros j k c Hs Hk; apply sorted_ext.
  - apply sorted_lowb, sorted_ins; assumption.
  - apply sorted_lowb; assumption.
  - intros x; rewrite !in_lowb, in_ins. intuition lia.
Qed.

Lemma lowb_del_low : forall j k c, StronglySorted lt c -> lowb j (del k c) = del k (lowb j c).
Proof.
  intros j k c Hs; apply sorted_ext.
  - apply sorted_lowb, sorted_del; assumption.
  - apply sorted_del, sorted_lowb; assumption.
  - intros x; rewrite in_lowb, !in_del, in_lowb. tauto.
Qed.

Lemma lowb_del_high : forall j k c, StronglySorted lt c -> j < k -> lowb j (del k c) = lowb j c.
Proof.
  intros j k c Hs Hk; apply sorted_ext.
  - apply sorted_lowb, sorted_del; assumption.
  - apply sorted_lowb; assumption.
  - intros x; rewrite !in_lowb, in_del. intuition lia.
Qed.

Lemma mstep_low : forall sp c m c1 w j, mstep sp c m c1 w -> good sp c ->
  (sq m <= j -> mstep sp (lowb j c) m (lowb j c1) w) /\ (j < sq m -> lowb j c1 = lowb j c).
Proof.
  intros sp c m c1 w j H [Hs [Hp Hl]].
  destruct H as [c k Hk1 Hn Hpr Hlen|c k Hin Hpr|c k Hin Hk2 Hn]; simpl; split; intros Hj.
  - apply mstep_place_eq.
    + assumption.
    + rewrite in_lowb; tauto.
    + destruct Hpr as [->|Hpr]; [left; reflexivity|right; apply in_lowb; split; [assumption|lia]].
    + pose proof (length_lowb j c); lia.
    + apply lowb_ins_low; assumption.
  - apply lowb_ins_high; assumption.
  - apply mstep_unplace_eq.
    + apply in_lowb; split; assumption.
    + destruct Hpr as [->|Hpr]; [left; reflexivity|right; apply in_lowb; split; [assumption|lia]].
    + apply lowb_del_low; assumption.
  - apply lowb_del_high; assumption.
  - apply mstep_merge_eq.
    + apply in_lowb; split; assumption.
    + assumption.
    + rewrite in_lowb; tauto.
    + apply lowb_del_low; assumption.
  - apply lowb_del_high; assumption.
Qed.

Lemma good_lowb : forall sp j c, good sp c -> good sp (lowb j c).
Proof.
  intros sp j c [Hs [Hp Hl]]; repeat split.
  - apply sorted_lowb; assumption.
  - intros x Hx; apply in_lowb in Hx; apply Hp; tauto.
  - pose proof (length_lowb j c); lia.
Qed.

Lemma play_low : forall sp c ms M c' j, play sp c ms M c' -> good sp c ->
  play sp (lowb j c) (lowm j ms) (mcount (lowm j ms)) (lowb j c').
Proof.
  intros sp c ms M c' j H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hg; simpl; [constructor|].
  destruct (mstep_low _ _ _ _ _ j Hm Hg) as [Hlo Hhi].
  pose proof (mstep_good _ _ _ _ _ Hm Hg) as Hg1.
  destruct (sq m <=? j) eqn:E.
  - apply Nat.leb_le in E. rewrite (mstep_mcount _ _ _ _ _ (lowm j ms) (Hlo E)).
    econstructor; [apply Hlo; assumption|apply IH; assumption].
  - apply Nat.leb_gt in E. rewrite <- (Hhi E). apply IH; assumption.
Qed.

Lemma trace_low : forall sp c ms M c' j (P : list nat -> Prop), play sp c ms M c' -> good sp c ->
  Forall (fun B => P (lowb j B)) (trace c ms) -> Forall P (trace (lowb j c) (lowm j ms)).
Proof.
  intros sp c ms M c' j P H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hg HF; simpl; [constructor|].
  destruct (mstep_low _ _ _ _ _ j Hm Hg) as [Hlo Hhi].
  pose proof (mstep_good _ _ _ _ _ Hm Hg) as Hg1.
  simpl in HF. rewrite <- (mstep_exec _ _ _ _ _ Hm) in HF. inversion HF as [|B l HB HF']; subst.
  destruct (sq m <=? j) eqn:E.
  - apply Nat.leb_le in E. simpl. rewrite <- (mstep_exec _ _ _ _ _ (Hlo E)).
    constructor; [assumption|apply IH; assumption].
  - apply Nat.leb_gt in E. rewrite <- (Hhi E). apply IH; assumption.
Qed.

Lemma lowm_app : forall j a b, lowm j (a ++ b) = lowm j a ++ lowm j b.
Proof. intros; unfold lowm; apply filter_app. Qed.

Lemma lowm_all_or_shorter : forall j ms, Forall (fun m => sq m <= j) ms \/ length (lowm j ms) < length ms.
Proof.
  intros j ms; induction ms as [|m r IH]; [left; constructor|].
  simpl. destruct (sq m <=? j) eqn:E.
  - destruct IH as [IH|IH]; [left; constructor; [apply Nat.leb_le; assumption|assumption]|right; simpl; lia].
  - right. pose proof (filter_length_le (fun m => sq m <=? j) r). unfold lowm. lia.
Qed.

Lemma lowm_id : forall j ms, Forall (fun m => sq m <= j) ms -> lowm j ms = ms.
Proof.
  intros j ms H; induction H as [|m r Hm Hr IH]; [reflexivity|].
  simpl. apply Nat.leb_le in Hm. rewrite Hm, IH. reflexivity.
Qed.

Lemma mcount_lowm_le : forall j ms, mcount (lowm j ms) <= mcount ms.
Proof.
  intros j ms; induction ms as [|m r IH]; simpl; [lia|].
  destruct (sq m <=? j); destruct m; simpl; lia.
Qed.

(* A play whose moves all sit at or below j keeps its boards at or below j. *)
Lemma trace_bounded : forall sp c ms M c' j, play sp c ms M c' -> Forall (fun m => sq m <= j) ms ->
  bounded c j -> Forall (fun B => bounded B j) (trace c ms) /\ bounded c' j.
Proof.
  intros sp c ms M c' j H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros HF Hb; simpl.
  - split; [constructor|assumption].
  - inversion HF as [|m' l Hm' HF']; subst.
    assert (Hb1 : bounded c1 j).
    { destruct Hm; simpl in Hm'; intros x Hx.
      - apply in_ins in Hx; destruct Hx as [->|Hx]; [assumption|apply Hb; assumption].
      - apply in_del in Hx; apply Hb; tauto.
      - apply in_del in Hx; apply Hb; tauto. }
    rewrite <- (mstep_exec _ _ _ _ _ Hm). destruct (IH HF' Hb1) as [IH1 IH2].
    split; [constructor; assumption|assumption].
Qed.

Lemma lowb_bounded : forall j c, bounded c j -> lowb j c = c.
Proof.
  intros j c Hb; unfold lowb; induction c as [|x r IH]; [reflexivity|].
  simpl. assert (Hx : x <= j) by (apply Hb; left; reflexivity).
  apply Nat.leb_le in Hx. rewrite Hx, IH; [reflexivity|].
  intros y Hy; apply Hb; right; assumption.
Qed.

(* ---------- the high squares, moved down by j ---------- *)

Definition highb (j : nat) (c : list nat) : list nat :=
  map (fun x => x - j) (filter (fun x => j <? x) c).

Definition highm1 (j : nat) (m : move) : move :=
  match m with
  | Place k => Place (k - j)
  | Unplace k => Unplace (k - j)
  | Merge k => if k =? S j then Unplace 1 else Merge (k - j)
  end.

Definition highm (j : nat) (ms : list move) : list move :=
  map (highm1 j) (filter (fun m => j <? sq m) ms).

Lemma in_highb : forall j c y, In y (highb j c) <-> 1 <= y /\ In (y + j) c.
Proof.
  intros j c y; unfold highb; rewrite in_map_iff; split.
  - intros (x & <- & Hx). apply filter_In in Hx. destruct Hx as [Hx Hj]. apply Nat.ltb_lt in Hj.
    split; [lia|]. replace (x - j + j) with x by lia. assumption.
  - intros [Hy Hin]. exists (y + j); split; [lia|]. apply filter_In; split; [assumption|].
    apply Nat.ltb_lt; lia.
Qed.

Lemma sorted_highb : forall j c, StronglySorted lt c -> StronglySorted lt (highb j c).
Proof.
  intros j c H; induction H as [|x r Hr IH Hf]; [constructor|].
  unfold highb; simpl. destruct (j <? x) eqn:E; [|exact IH].
  apply Nat.ltb_lt in E. simpl. constructor; [exact IH|].
  apply Forall_forall; intros y Hy. apply in_highb in Hy. destruct Hy as [Hy1 Hy2].
  rewrite Forall_forall in Hf. specialize (Hf _ Hy2). lia.
Qed.

Lemma length_low_high : forall j c, length (lowb j c) + length (highb j c) = length c.
Proof.
  intros j c; unfold lowb, highb; rewrite map_length; induction c as [|x r IH]; [reflexivity|].
  simpl. destruct (x <=? j) eqn:E1; destruct (j <? x) eqn:E2; simpl; try lia.
  - apply Nat.leb_le in E1; apply Nat.ltb_lt in E2; lia.
  - apply Nat.leb_gt in E1; apply Nat.ltb_ge in E2; lia.
Qed.

Lemma highb_ins_high : forall j k c, StronglySorted lt c -> j < k ->
  highb j (ins k c) = ins (k - j) (highb j c).
Proof.
  intros j k c Hs Hk; apply sorted_ext.
  - apply sorted_highb, sorted_ins; assumption.
  - apply sorted_ins, sorted_highb; assumption.
  - intros x; rewrite in_highb, !in_ins, in_highb. intuition lia.
Qed.

Lemma highb_ins_low : forall j k c, StronglySorted lt c -> k <= j -> highb j (ins k c) = highb j c.
Proof.
  intros j k c Hs Hk; apply sorted_ext.
  - apply sorted_highb, sorted_ins; assumption.
  - apply sorted_highb; assumption.
  - intros x; rewrite !in_highb, in_ins. intuition lia.
Qed.

Lemma highb_del_high : forall j k c, StronglySorted lt c -> j < k ->
  highb j (del k c) = del (k - j) (highb j c).
Proof.
  intros j k c Hs Hk; apply sorted_ext.
  - apply sorted_highb, sorted_del; assumption.
  - apply sorted_del, sorted_highb; assumption.
  - intros x; rewrite in_highb, !in_del, in_highb. intuition lia.
Qed.

Lemma highb_del_low : forall j k c, StronglySorted lt c -> k <= j -> highb j (del k c) = highb j c.
Proof.
  intros j k c Hs Hk; apply sorted_ext.
  - apply sorted_highb, sorted_del; assumption.
  - apply sorted_highb; assumption.
  - intros x; rewrite !in_highb, in_del. intuition lia.
Qed.

Lemma mstep_high : forall sp c m c1 w j, mstep sp c m c1 w -> good sp c ->
  (j < sq m -> mstep sp (highb j c) (highm1 j m) (highb j c1) (mcount [highm1 j m])) /\
  (sq m <= j -> highb j c1 = highb j c).
Proof.
  intros sp c m c1 w j H [Hs [Hp Hl]].
  destruct H as [c k Hk1 Hn Hpr Hlen|c k Hin Hpr|c k Hin Hk2 Hn]; simpl; split; intros Hj.
  - apply mstep_place_eq.
    + lia.
    + rewrite in_highb. replace (k - j + j) with k by lia. tauto.
    + destruct Hpr as [->|Hpr]; [left; lia|].
      destruct (Nat.eq_dec (k - 1) j) as [E|E]; [left; lia|right].
      apply in_highb. split; [lia|]. replace (k - j - 1 + j) with (k - 1) by lia. assumption.
    + pose proof (length_low_high j c); lia.
    + apply highb_ins_high; assumption.
  - apply highb_ins_low; assumption.
  - apply mstep_unplace_eq.
    + apply in_highb. split; [lia|]. replace (k - j + j) with k by lia. assumption.
    + destruct Hpr as [->|Hpr]; [left; lia|].
      destruct (Nat.eq_dec (k - 1) j) as [E|E]; [left; lia|right].
      apply in_highb. split; [lia|]. replace (k - j - 1 + j) with (k - 1) by lia. assumption.
    + apply highb_del_high; assumption.
  - apply highb_del_low; assumption.
  - destruct (Nat.eqb_spec k (S j)) as [E|E].
    + apply mstep_unplace_eq.
      * apply in_highb. split; [lia|]. replace (1 + j) with k by lia. assumption.
      * left; reflexivity.
      * rewrite highb_del_high by (assumption || lia). replace (k - j) with 1 by lia. reflexivity.
    + apply mstep_merge_eq.
      * apply in_highb. split; [lia|]. replace (k - j + j) with k by lia. assumption.
      * lia.
      * rewrite in_highb. replace (k - j - 1 + j) with (k - 1) by lia. tauto.
      * apply highb_del_high; assumption.
  - apply highb_del_low; assumption.
Qed.

Lemma highm_cons : forall j m ms,
  highm j (m :: ms) = if j <? sq m then highm1 j m :: highm j ms else highm j ms.
Proof. intros j m ms; unfold highm; simpl; destruct (j <? sq m); reflexivity. Qed.

Lemma play_high : forall sp c ms M c' j, play sp c ms M c' -> good sp c ->
  play sp (highb j c) (highm j ms) (mcount (highm j ms)) (highb j c').
Proof.
  intros sp c ms M c' j H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hg; [constructor|].
  destruct (mstep_high _ _ _ _ _ j Hm Hg) as [Hhi Hlo].
  pose proof (mstep_good _ _ _ _ _ Hm Hg) as Hg1.
  rewrite highm_cons. destruct (j <? sq m) eqn:E.
  - apply Nat.ltb_lt in E.
    rewrite (mstep_mcount _ _ _ _ _ (highm j ms) (Hhi E)).
    econstructor; [apply Hhi; assumption|apply IH; assumption].
  - apply Nat.ltb_ge in E. rewrite <- (Hlo E). apply IH; assumption.
Qed.

Lemma trace_high : forall sp c ms M c' j (P : list nat -> Prop), play sp c ms M c' -> good sp c ->
  Forall (fun B => P (highb j B)) (trace c ms) -> Forall P (trace (highb j c) (highm j ms)).
Proof.
  intros sp c ms M c' j P H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hg HF; [constructor|].
  destruct (mstep_high _ _ _ _ _ j Hm Hg) as [Hhi Hlo].
  pose proof (mstep_good _ _ _ _ _ Hm Hg) as Hg1.
  simpl in HF. rewrite <- (mstep_exec _ _ _ _ _ Hm) in HF. inversion HF as [|B l HB HF']; subst.
  rewrite highm_cons. destruct (j <? sq m) eqn:E.
  - apply Nat.ltb_lt in E. cbn [trace]. rewrite <- (mstep_exec _ _ _ _ _ (Hhi E)).
    constructor; [assumption|apply IH; assumption].
  - apply Nat.ltb_ge in E. rewrite <- (Hlo E). apply IH; assumption.
Qed.

Lemma length_low_high_moves : forall j ms, length (lowm j ms) + length (highm j ms) = length ms.
Proof.
  intros j ms; unfold lowm, highm; rewrite map_length; induction ms as [|m r IH]; [reflexivity|].
  simpl. destruct (sq m <=? j) eqn:E1; destruct (j <? sq m) eqn:E2; simpl; try lia.
  - apply Nat.leb_le in E1; apply Nat.ltb_lt in E2; lia.
  - apply Nat.leb_gt in E1; apply Nat.ltb_ge in E2; lia.
Qed.

Lemma mcount_low_high : forall j ms, mcount (lowm j ms) + mcount (highm j ms) <= mcount ms.
Proof.
  intros j ms; induction ms as [|m r IH]; [simpl; lia|].
  rewrite highm_cons. unfold lowm; cbn [filter]; fold (lowm j r).
  destruct (sq m <=? j) eqn:E1; destruct (j <? sq m) eqn:E2.
  - apply Nat.leb_le in E1; apply Nat.ltb_lt in E2; lia.
  - destruct m; simpl; lia.
  - destruct m as [k|k|k]; simpl; try lia. destruct (k =? S j); simpl; lia.
  - apply Nat.leb_gt in E1; apply Nat.ltb_ge in E2; lia.
Qed.

Lemma highb_bounded : forall j c, bounded c j -> highb j c = [].
Proof.
  intros j c Hb. destruct (highb j c) as [|y l] eqn:E; [reflexivity|].
  assert (Hy : In y (highb j c)) by (rewrite E; left; reflexivity).
  apply in_highb in Hy. destruct Hy as [Hy1 Hy2]. specialize (Hb _ Hy2). lia.
Qed.

Lemma highb_nil_bounded : forall j c, highb j c = [] -> bounded c j.
Proof.
  intros j c E x Hx. destruct (le_lt_dec x j) as [H|H]; [assumption|].
  assert (Hy : In (x - j) (highb j c)).
  { apply in_highb. split; [lia|]. replace (x - j + j) with x by lia. assumption. }
  rewrite E in Hy. destruct Hy.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 14. The time law between the walls: the floor.                 *)
(* The recipe is written as four relations; every play pays at least   *)
(* what the recipe asks.                                               *)
(* ------------------------------------------------------------------ *)

(* cost n p t: the recipe leaves one pebble alone on square n, with p pebbles and no merge, in t ticks. *)
Inductive cost : nat -> nat -> nat -> Prop :=
| cost_one : forall p, cost 1 (S p) 1
| cost_split : forall m g p t1 t2 t3,
    cost m (S (S p)) t1 -> cost m (S p) t2 -> cost g (S p) t3 ->
    cost (m + g) (S (S p)) (t1 + t2 + t3).

(* hold r p t: the recipe holds square r (or nothing, r = 0) with p pebbles and no merge in t ticks. *)
Inductive hold : nat -> nat -> nat -> Prop :=
| hold_zero : forall p, hold 0 p 0
| hold_split : forall m r p t1 t2, cost m (S p) t1 -> hold r p t2 -> hold (m + r) (S p) (t1 + t2).

(* kcost a p M t: one pebble alone on square a, p pebbles, M merges, t ticks. *)
Inductive kcost : nat -> nat -> nat -> nat -> Prop :=
| kcost_base : forall a p t, cost a p t -> kcost a p 0 t
| kcost_lift : forall a g p M t1 t2, kcost a (S p) M t1 -> cost g p t2 ->
    kcost (a + g) (S p) (S M) (t1 + t2 + 1).

(* hcost n p M t: square n held, p pebbles, M merges, t ticks. *)
Inductive hcost : nat -> nat -> nat -> nat -> Prop :=
| hcost_split : forall a r p M t1 t2, kcost a (S p) M t1 -> hold r p t2 ->
    hcost (a + r) (S p) M (t1 + t2).

Lemma cost_pos : forall n p t, cost n p t -> 1 <= n /\ 1 <= t /\ 1 <= p.
Proof. intros n p t H; induction H; lia. Qed.

Lemma cost_mono : forall n p t, cost n p t -> cost n (S p) t.
Proof. intros n p t H; induction H; [apply cost_one|apply cost_split; assumption]. Qed.

Lemma kcost_pos : forall a p M t, kcost a p M t -> 1 <= a /\ 1 <= t.
Proof.
  intros a p M t H; induction H as [a p t Hc|a g p M t1 t2 Hk IH Hc].
  - destruct (cost_pos _ _ _ Hc); lia.
  - lia.
Qed.

Lemma kcost_zero_inv : forall a p t, kcost a p 0 t -> cost a p t.
Proof. intros a p t H; inversion H; subst; assumption. Qed.

Lemma kcost_eq : forall a p M t a' M' t', kcost a p M t -> a = a' -> M = M' -> t = t' -> kcost a' p M' t'.
Proof. intros; subst; assumption. Qed.

Lemma hcost_eq : forall a p M t a' M' t', hcost a p M t -> a = a' -> M = M' -> t = t' -> hcost a' p M' t'.
Proof. intros; subst; assumption. Qed.

(* A merge spent on the low anchor after a high stretch with merges of its own. *)
Lemma kcost_join : forall b p M3 t3, kcost b p M3 t3 -> forall m M1 t1, kcost m (S p) M1 t1 ->
  kcost (m + b) (S p) (M1 + S M3) (t1 + t3 + 1).
Proof.
  intros b p M3 t3 H; induction H as [b p t3 Hc|b g p M t' w Hk IH Hc]; intros m M1 t1 K.
  - eapply kcost_eq; [apply (kcost_lift _ _ _ _ _ _ K Hc)|lia|lia|lia].
  - eapply kcost_eq; [apply (kcost_lift _ _ _ _ _ _ (IH _ _ _ K) (cost_mono _ _ _ Hc))|lia|lia|lia].
Qed.

(* The low anchor placed and removed without a merge, under a high stretch. *)
Lemma cost_join3 : forall b p M3 t3, kcost b p M3 t3 -> forall m t1 t2,
  cost m (S p) t1 -> cost m p t2 -> kcost (m + b) (S p) M3 (t1 + t2 + t3).
Proof.
  intros b p M3 t3 H; induction H as [b p t3 Hc|b g p M t' w Hk IH Hc]; intros m t1 t2 C1 C2.
  - destruct p as [|p]; [destruct (cost_pos _ _ _ Hc); lia|].
    apply kcost_base. apply cost_split; assumption.
  - eapply kcost_eq; [apply (kcost_lift _ _ _ _ _ _ (IH _ _ _ C1 C2) (cost_mono _ _ _ Hc))|lia|lia|lia].
Qed.

(* A high stretch with merges, folded into the low one. *)
Lemma absorb : forall b p M3 u, kcost b p M3 u -> forall p' m M1 t1 r v, p = S p' ->
  kcost m (S p) M1 t1 -> hold r p' v -> hcost (m + b + r) (S p) (M1 + M3) (t1 + u + v).
Proof.
  intros b p M3 u H; induction H as [b p u Hc|b g p M u' w Hk IH Hc]; intros p' m M1 t1 r v Ep K Hh.
  - subst p. eapply hcost_eq; [apply (hcost_split _ _ _ _ _ _ K (hold_split _ _ _ _ _ Hc Hh))|lia|lia|lia].
  - injection Ep as Ep; subst p.
    eapply hcost_eq;
      [apply (IH p' (m + g) (S M1) (t1 + w + 1) r v eq_refl (kcost_lift _ _ _ _ _ _ K (cost_mono _ _ _ Hc)) Hh)
      |lia|lia|lia].
Qed.

(* ---------- small facts about plays ---------- *)

Definition board_eq_dec : forall (a b : list nat), {a = b} + {a <> b} := list_eq_dec Nat.eq_dec.

Lemma nonnil_dec : forall (l : list nat), {l <> []} + {~ l <> []}.
Proof. intros [|x l]; [right; intros H; apply H; reflexivity|left; discriminate]. Qed.

Lemma qdec : forall j a (B : list nat),
  {lowb j B <> [] \/ B = [a]} + {~ (lowb j B <> [] \/ B = [a])}.
Proof.
  intros j a B. destruct (board_eq_dec B [a]) as [E|E]; [left; right; assumption|].
  destruct (board_eq_dec (lowb j B) []) as [E1|E1]; [right; intros [H|H]; contradiction|left; left; assumption].
Qed.

Lemma hdec : forall j (B : list nat), {B = [] \/ lowb j B <> []} + {~ (B = [] \/ lowb j B <> [])}.
Proof.
  intros j B. destruct (board_eq_dec B []) as [E|E]; [left; left; assumption|].
  destruct (board_eq_dec (lowb j B) []) as [E1|E1]; [right; intros [H|H]; contradiction|left; right; assumption].
Qed.

Lemma first_move : forall sp m c1 w, mstep sp [] m c1 w -> c1 = [1].
Proof.
  intros sp m c1 w H. inversion H as [c k Hk1 Hn Hpr Hlen|c k Hin Hpr|c k Hin Hk2 Hn]; subst.
  - destruct Hpr as [-> | []]. reflexivity.
  - destruct Hin.
  - destruct Hin.
Qed.

Lemma trace_first : forall sp ms M c', play sp [] ms M c' -> ms <> [] ->
  exists l, trace [] ms = [1] :: l.
Proof.
  intros sp ms M c' H Hne. inversion H as [|c m c1 w ms' M' c2 Hm Hp]; subst; [congruence|].
  simpl. rewrite <- (mstep_exec _ _ _ _ _ Hm). rewrite (first_move _ _ _ _ Hm). eexists; reflexivity.
Qed.

Lemma play_nonempty : forall sp c ms M c', play sp c ms M c' -> c <> c' -> 1 <= length ms.
Proof. intros sp c ms M c' H Hne; destruct H; [congruence|simpl; lia]. Qed.

Lemma play_single_inv : forall sp c mv M c', play sp c [mv] M c' -> mstep sp c mv c' M.
Proof.
  intros sp c mv M c' H. inversion H as [|c0 m c1 w ms M' c2 Hm Hp]; subst.
  inversion Hp; subst. rewrite Nat.add_0_r. assumption.
Qed.

Lemma play_cons_inv : forall sp c m ms M c', play sp c (m :: ms) M c' ->
  exists c1 w M', mstep sp c m c1 w /\ play sp c1 ms M' c' /\ M = w + M'.
Proof.
  intros sp c m ms M c' H. inversion H as [|c0 m0 c1 w ms0 M0 c2 Hm Hp]; subst.
  exists c1, w, M0; repeat split; assumption.
Qed.

Lemma length_undo : forall ms, length (undo ms) = length ms.
Proof. intros ms; unfold undo; rewrite rev_length, map_length; reflexivity. Qed.

Lemma bounded_nil : forall j, bounded [] j.
Proof. intros j x []. Qed.

Lemma lowb_step : forall m B, StronglySorted lt B -> 1 <= m -> lowb (m - 1) B = [] -> lowb m B <> [] ->
  lowb m B = [m].
Proof.
  intros m B Hs Hm H0 Hne.
  assert (Hall : forall x, In x (lowb m B) -> x = m).
  { intros x Hx. apply in_lowb in Hx. destruct Hx as [Hx Hle].
    destruct (Nat.eq_dec x m) as [|Hn]; [assumption|exfalso].
    assert (Hin : In x (lowb (m - 1) B)) by (apply in_lowb; split; [assumption|lia]).
    rewrite H0 in Hin. destruct Hin. }
  apply sorted_ext.
  - apply sorted_lowb; assumption.
  - repeat constructor.
  - intros x; split.
    + intros Hx. left. symmetry. apply Hall; assumption.
    + intros [<- | []]. destruct (lowb m B) as [|y l] eqn:E; [exfalso; apply Hne; reflexivity|].
      left. apply Hall. left; reflexivity.
Qed.

Lemma lowb_single_high : forall m a, m < a -> lowb m [a] = [].
Proof.
  intros m a H; unfold lowb; simpl. destruct (a <=? m) eqn:E; [apply Nat.leb_le in E; lia|reflexivity].
Qed.

Lemma lowb_single_low : forall m a, a <= m -> lowb m [a] = [a].
Proof.
  intros m a H; unfold lowb; simpl. apply Nat.leb_le in H. rewrite H. reflexivity.
Qed.

Lemma highb_single : forall m a, m < a -> highb m [a] = [a - m].
Proof.
  intros m a H; unfold highb; simpl. apply Nat.ltb_lt in H. rewrite H. reflexivity.
Qed.

(* The one move out of a board holding only m that stays at or below m and does not empty it. *)
Lemma move_out_of_single : forall sp m mo c2 w, mstep sp [m] mo c2 w -> sq mo <= m -> c2 <> [] ->
  2 <= m /\ c2 = [1; m].
Proof.
  intros sp m mo c2 w H Hsq Hne.
  inversion H as [c k Hk1 Hn Hpr Hlen|c k Hin Hpr|c k Hin Hk2 Hn]; subst; simpl in Hsq.
  - destruct Hpr as [-> | [E|[]]]; [|lia].
    assert (Hm : m <> 1) by (intros ->; apply Hn; left; reflexivity).
    split; [assert (In m [m]) by (left; reflexivity); lia|].
    simpl. destruct (Nat.ltb_spec 1 m); [reflexivity|lia].
  - destruct Hin as [-> | []]. exfalso; apply Hne. unfold del; simpl. rewrite Nat.eqb_refl. reflexivity.
  - destruct Hin as [-> | []]. exfalso; apply Hne. unfold del; simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* The one merge-free move into a board holding only m from a board at or below m. *)
Lemma move_into_single : forall sp m mi c0, mstep sp c0 mi [m] 0 -> good sp c0 -> sq mi <= m -> 2 <= m ->
  c0 = [1; m].
Proof.
  intros sp m mi c0 H [Hs [Hpos Hlen]] Hsq Hm.
  inversion H as [c k Hk1 Hn Hpr Hl E1 E2 E3 E4|c k Hin Hpr E1 E2 E3 E4|c k Hin Hk2 Hn E1 E2 E3 E4]; subst; simpl in Hsq.
  - assert (Hk : In k [m]) by (rewrite <- E3; apply in_ins; left; reflexivity).
    destruct Hk as [<- | []].
    assert (Hc0 : c0 = []).
    { destruct c0 as [|y l]; [reflexivity|exfalso].
      assert (Hy : In y [m]) by (rewrite <- E3; apply in_ins; right; left; reflexivity).
      destruct Hy as [<- | []]. apply Hn; left; reflexivity. }
    subst c0. destruct Hpr as [-> | []]. lia.
  - assert (Hmem : forall y, In y c0 <-> y = k \/ y = m).
    { intros y; split.
      - intros Hy. destruct (Nat.eq_dec y k) as [|Hne]; [left; assumption|right].
        assert (Hy' : In y [m]) by (rewrite <- E3; apply in_del; split; assumption).
        destruct Hy' as [<- | []]; reflexivity.
      - intros [-> | ->]; [assumption|].
        assert (Hy' : In m (del k c0)) by (rewrite E3; left; reflexivity).
        apply in_del in Hy'; tauto. }
    assert (Hkm : k <> m).
    { intros ->. assert (Hy' : In m (del m c0)) by (rewrite E3; left; reflexivity).
      apply in_del in Hy'. destruct Hy' as [_ Hy']. apply Hy'; reflexivity. }
    assert (Hk1 : k = 1).
    { destruct Hpr as [|Hpr]; [assumption|]. apply Hmem in Hpr. pose proof (Hpos k Hin). lia. }
    subst k. rewrite ?E3. apply sorted_ext; [assumption|repeat constructor; lia|].
    intros y; rewrite Hmem; simpl; intuition lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The floor for leaving one pebble alone on a square.                 *)
(* ------------------------------------------------------------------ *)

Theorem one_pebble_alone_costs_the_recipe : forall T sp ms M a, length ms = T -> play sp [] ms M [a] ->
  exists t M', kcost a sp M' t /\ t <= T /\ M' <= M.
Proof.
  induction T as [T IH] using lt_wf_ind. intros sp ms M a HT Hp.
  assert (Hga : good sp [a]) by (eapply play_good; [eassumption|apply good_empty]).
  assert (Ha1 : 1 <= a) by (destruct Hga as (_ & Hpos & _); apply Hpos; left; reflexivity).
  assert (HM : M = mcount ms) by (eapply play_mcount; eassumption).
  assert (Hsp1 : 1 <= sp) by (destruct Hga as (_ & _ & Hl); simpl in Hl; lia).
  assert (Hne : ms <> []) by (intros ->; inversion Hp).
  destruct (Nat.eq_dec a 1) as [-> | Ha2].
  { exists 1, 0. split; [apply kcost_base; destruct sp; [lia|apply cost_one]|].
    split; [|lia]. destruct ms; [congruence|simpl in HT; lia]. }
  assert (Hsp2 : 2 <= sp).
  { destruct (Nat.eq_dec sp 1) as [-> | ]; [|lia]. exfalso.
    assert (Hr : reaches 1 M a) by (exists [a]; split; [eapply play_reach; eassumption|left; reflexivity]).
    apply one_pebble_reaches_one_square in Hr. lia. }
  destruct sp as [|[|p]]; [lia|lia|].
  (* every move at or below a, or a shorter play *)
  destruct (lowm_all_or_shorter a ms) as [Hall|Hshort].
  2:{ pose proof (play_low _ _ _ _ _ a Hp (good_empty _)) as Hl.
      rewrite lowb_single_low in Hl by lia. change (lowb a []) with (@nil nat) in Hl.
      destruct (IH (length (lowm a ms)) ltac:(lia) _ _ _ _ eq_refl Hl) as (t & M' & Hk & Ht & HM').
      pose proof (mcount_lowm_le a ms).
      exists t, M'. repeat split; try assumption; lia. }
  destruct (trace_bounded _ _ _ _ _ a Hp Hall (bounded_nil a)) as [Hbd _].
  pose proof (trace_good _ _ _ _ _ Hp (good_empty _)) as Hgd.
  rewrite Forall_forall in Hbd, Hgd.
  (* the board never comes back to empty, or a shorter play *)
  destruct (in_dec board_eq_dec [] (trace [] ms)) as [Hin|Hnin].
  { apply in_split in Hin. destruct Hin as (l1 & l2 & Ht).
    destruct (trace_split _ _ _ _ _ _ _ _ Hp Ht) as (ms1 & ms2 & M1 & M2 & Ems & P1 & P2 & EM & _ & _ & Hne1).
    assert (Hl1 : length ms2 < T).
    { rewrite <- HT, Ems, app_length. destruct ms1; [congruence|simpl; lia]. }
    destruct (IH (length ms2) Hl1 _ _ _ _ eq_refl P2) as (t & M' & Hk & Ht' & HM').
    exists t, M'. repeat split; try assumption; lia. }
  (* the lowest pebble: the least m such that every board on the way has a pebble at or below m *)
  set (Q := fun j => Forall (fun B => lowb j B <> [] \/ B = [a]) (trace [] ms)).
  assert (Qdec : forall j, {Q j} + {~ Q j}) by (intros j; apply Forall_dec; apply qdec).
  assert (Qa : Q (a - 1)).
  { unfold Q. rewrite Forall_forall. intros B HB.
    destruct (board_eq_dec B [a]) as [E|E]; [right; assumption|left].
    intros Hnil. apply E.
    destruct (Hgd B HB) as (Hs & Hpos & _).
    assert (Hall' : forall x, In x B -> x = a).
    { intros x Hx. destruct (Nat.eq_dec x a); [assumption|exfalso].
      assert (Hin' : In x (lowb (a - 1) B)).
      { apply in_lowb; split; [assumption|]. pose proof (Hbd B HB x Hx). lia. }
      rewrite Hnil in Hin'. destruct Hin'. }
    apply sorted_ext; [assumption|repeat constructor|].
    intros x; split.
    - intros Hx; left; symmetry; apply Hall'; assumption.
    - intros [<- | []]. destruct B as [|y l]; [exfalso; apply Hnin; assumption|].
      left. apply Hall'. left; reflexivity. }
  assert (Q0 : ~ Q 0).
  { unfold Q. intros HQ. destruct (trace_first _ _ _ _ Hp Hne) as (l & El). rewrite El in HQ.
    inversion HQ as [|B l' HB _]; subst. destruct HB as [HB|HB].
    - apply HB. reflexivity.
    - injection HB as HB. lia. }
  destruct (least_true Q Qdec (a - 1) Qa Q0) as (m & Hm & Qm & Qm1).
  assert (HQm : forall B, In B (trace [] ms) -> lowb m B <> [] \/ B = [a]) by (apply Forall_forall; exact Qm).
  assert (HE : Exists (fun B => lowb m B = [m]) (trace [] ms)).
  { destruct (Forall_Exists_dec _ (qdec (m - 1) a) (trace [] ms)) as [HF|HEx]; [contradiction|].
    apply Exists_exists in HEx. destruct HEx as (B & HB & HnB). apply Exists_exists. exists B. split; [assumption|].
    destruct (HQm B HB) as [Hl|Hl]; [|exfalso; apply HnB; right; assumption].
    apply lowb_step; try lia; try assumption.
    - apply (Hgd B HB).
    - destruct (board_eq_dec (lowb (m - 1) B) []); [assumption|exfalso; apply HnB; left; assumption]. }
  destruct (last_such _ (fun B => lowb m B = [m]) (fun B => board_eq_dec (lowb m B) [m]) _ HE)
    as (l1 & x & l2 & Ht & Hx & Hl2).
  destruct (trace_split _ _ _ _ _ _ _ _ Hp Ht) as (ms1 & ms2 & M1 & M2 & Ems & P1 & P2 & EM & T1 & T2 & Hne1).
  assert (Hgx : good (S (S p)) x) by (eapply play_good; [exact P1|apply good_empty]).
  assert (Hin2 : forall B, In B l2 -> In B (trace [] ms)).
  { intros B HB. rewrite Ht. apply in_or_app; right; right; assumption. }
  (* the three plays inside the play *)
  pose proof (play_low _ _ _ _ _ m P1 (good_empty _)) as L1.
  change (lowb m []) with (@nil nat) in L1. rewrite Hx in L1.
  pose proof (play_low _ _ _ _ _ m P2 Hgx) as L2. rewrite Hx in L2.
  rewrite lowb_single_high in L2 by lia.
  pose proof (play_high _ _ _ _ _ m Hp (good_empty _)) as Hh.
  change (highb m []) with (@nil nat) in Hh. rewrite highb_single in Hh by lia.
  assert (Hhinv : Forall (fun B => length (highb m B) <= S p) (trace [] ms)).
  { rewrite Forall_forall. intros B HB. destruct (HQm B HB) as [Hl| ->].
    - pose proof (length_low_high m B). destruct (Hgd B HB) as (_ & _ & Hlen).
      destruct (lowb m B); [congruence|simpl in *; lia].
    - rewrite highb_single by lia. simpl. lia. }
  pose proof (trace_high _ _ _ _ _ m (fun B => length B <= S p) Hp (good_empty _) Hhinv) as TH.
  change (highb m []) with (@nil nat) in TH.
  pose proof (play_tight _ (S p) _ _ _ _ Hh TH) as Hh'.
  assert (Elm : lowm m ms = lowm m ms1 ++ lowm m ms2) by (rewrite Ems; apply lowm_app).
  pose proof (length_low_high_moves m ms) as HL. rewrite Elm, app_length in HL.
  pose proof (mcount_low_high m ms) as HMc. rewrite Elm, mcount_app in HMc.
  assert (Hn1 : 1 <= length (lowm m ms1)) by (eapply play_nonempty; [exact L1|discriminate]).
  assert (Hn2 : 1 <= length (lowm m ms2)) by (eapply play_nonempty; [exact L2|discriminate]).
  destruct (IH (length (highm m ms)) ltac:(lia) _ _ _ _ eq_refl Hh') as (t3 & M3 & K3 & Ht3 & HM3).
  destruct (IH (length (lowm m ms1)) ltac:(lia) _ _ _ _ eq_refl L1) as (t1 & M1' & K1 & Ht1 & HM1).
  (* a merge among the low moves after the cut *)
  destruct (Nat.eq_dec (mcount (lowm m ms2)) 0) as [Z2|NZ2].
  2:{ exists (t1 + t3 + 1), (M1' + S M3). split; [|split; lia].
      replace a with (m + (a - m)) by lia. apply (kcost_join _ _ _ _ K3 _ _ _ K1). }
  rewrite Z2 in L2.
  assert (Hgm : good (S (S p)) [m]) by (eapply play_good; [exact L1|apply good_empty]).
  pose proof (play_undo _ _ _ _ L2 Hgm) as U2.
  (* a merge among the low moves before the cut *)
  destruct (Nat.eq_dec (mcount (lowm m ms1)) 0) as [Z1|NZ1].
  2:{ assert (Hlu : length (undo (lowm m ms2)) < T) by (rewrite length_undo; lia).
      destruct (IH _ Hlu _ _ _ _ eq_refl U2) as (t2 & M2' & K2 & Ht2 & HM2).
      assert (M2' = 0) by lia. subst M2'. apply kcost_zero_inv in K2.
      rewrite length_undo in Ht2.
      destruct (kcost_pos _ _ _ _ K1) as [_ Ht1pos].
      exists (t2 + t3 + 1), (0 + S M3). split; [|split; lia].
      replace a with (m + (a - m)) by lia. apply (kcost_join _ _ _ _ K3). apply kcost_base; assumption. }
  (* no merge among the low moves *)
  assert (M1' = 0) by lia. subst M1'. apply kcost_zero_inv in K1.
  destruct (Forall_Exists_dec _ (fun B => nonnil_dec (highb m B)) l2) as [HF|HEx].
  - (* a high pebble is down the whole time after the cut *)
    assert (Hlinv : Forall (fun B => length (lowb m B) <= S p) (trace x ms2)).
    { rewrite T2. rewrite Forall_forall in HF |- *. intros B HB. specialize (HF B HB).
      pose proof (length_low_high m B). destruct (Hgd B (Hin2 B HB)) as (_ & _ & Hlen).
      destruct (highb m B); [congruence|simpl in *; lia]. }
    pose proof (trace_low _ _ _ _ _ m (fun B => length B <= S p) P2 Hgx Hlinv) as TL. rewrite Hx in TL.
    pose proof (play_tight _ (S p) _ _ _ _ L2 TL) as L2'.
    assert (Hgm' : good (S p) [m]).
    { destruct Hgm as (A1 & A2 & A3). repeat split; [assumption|assumption|simpl; lia]. }
    pose proof (play_undo _ _ _ _ L2' Hgm') as U2'.
    assert (Hlu : length (undo (lowm m ms2)) < T) by (rewrite length_undo; lia).
    destruct (IH _ Hlu _ _ _ _ eq_refl U2') as (t2 & M2' & K2 & Ht2 & HM2).
    assert (M2' = 0) by lia. subst M2'. apply kcost_zero_inv in K2. rewrite length_undo in Ht2.
    exists (t1 + t2 + t3), M3. split; [|split; lia].
    replace a with (m + (a - m)) by lia. apply (cost_join3 _ _ _ _ K3); assumption.
  - (* the high squares are empty at some later board: a shorter play *)
    apply Exists_exists in HEx. destruct HEx as (B & HB & HnB).
    assert (EB : highb m B = []) by (destruct (highb m B); [reflexivity|exfalso; apply HnB; discriminate]).
    assert (HBt : In B (trace [] ms)) by (apply Hin2; assumption).
    apply in_split in HB. destruct HB as (l2a & l2b & El2). rewrite <- T2 in El2.
    destruct (trace_split _ _ _ _ _ _ _ _ P2 El2)
      as (ms2a & ms2b & M2a & M2b & Ems2 & P2a & P2b & EM2 & T2a & T2b & Hne2a).
    pose proof (highb_nil_bounded _ _ EB) as HBb.
    pose proof (play_app _ _ _ _ _ _ _ _ P1 P2a) as Ppre.
    pose proof (play_low _ _ _ _ _ m Ppre (good_empty _)) as Lpre.
    change (lowb m []) with (@nil nat) in Lpre. rewrite (lowb_bounded _ _ HBb) in Lpre.
    pose proof (play_app _ _ _ _ _ _ _ _ Lpre P2b) as Pnew.
    assert (HTs : length ms1 + length ms2a + length ms2b = T).
    { rewrite <- HT, Ems, Ems2, !app_length. lia. }
    assert (HMs : M = mcount ms1 + mcount ms2a + mcount ms2b).
    { rewrite HM, Ems, Ems2, !mcount_app. lia. }
    pose proof (play_mcount _ _ _ _ _ P2b) as EM2b.
    destruct (lowm_all_or_shorter m (ms1 ++ ms2a)) as [Hlow|Hsh].
    2:{ assert (Hlt : length (lowm m (ms1 ++ ms2a) ++ ms2b) < T).
        { rewrite app_length. rewrite app_length in Hsh. lia. }
        destruct (IH _ Hlt _ _ _ _ eq_refl Pnew) as (t & M' & Hk & Ht' & HM').
        pose proof (mcount_lowm_le m (ms1 ++ ms2a)) as Hle. rewrite mcount_app in Hle.
        exists t, M'. split; [assumption|split; lia]. }
    apply Forall_app in Hlow. destruct Hlow as [Hlow1 Hlow2a].
    destruct (trace_bounded _ _ _ _ _ m P1 Hlow1 (bounded_nil m)) as [_ Hxb].
    assert (Ex : x = [m]) by (rewrite <- Hx; symmetry; apply lowb_bounded; assumption).
    subst x.
    (* the move out of [m] *)
    destruct ms2a as [|mo ms2a']; [congruence|].
    destruct (play_cons_inv _ _ _ _ _ _ P2a) as (c2 & w2 & M0 & Hmo & P2a' & EM0).
    assert (Hc2 : In c2 l2).
    { rewrite <- T2, Ems2. simpl. left. symmetry. eapply mstep_exec; eassumption. }
    assert (Hc2ne : c2 <> []).
    { intros ->. destruct (HQm [] (Hin2 _ Hc2)) as [H|H]; [apply H; reflexivity|discriminate]. }
    pose proof (Forall_inv Hlow2a) as Hsqo.
    destruct (move_out_of_single _ _ _ _ _ Hmo Hsqo Hc2ne) as [Hm2 Ec2]. subst c2.
    (* the move into [m] *)
    destruct (exists_last Hne1) as (ms1' & mi & Ems1). subst ms1.
    destruct (play_split _ _ _ _ _ _ P1) as (Ma & Mb & c0 & P1a & P1b & EMab).
    apply play_single_inv in P1b.
    apply Forall_app in Hlow1. destruct Hlow1 as [Hlow1' Hlowi].
    pose proof (Forall_inv Hlowi) as Hsqi.
    assert (Hgc0 : good (S (S p)) c0) by (eapply play_good; [exact P1a|apply good_empty]).
    assert (Mb = 0).
    { pose proof (play_mcount _ _ _ _ _ P1) as E. rewrite (lowm_id _ _ (proj2 (Forall_app _ _ _) (conj Hlow1' Hlowi))) in Z1.
      lia. }
    subst Mb.
    pose proof (move_into_single _ _ _ _ P1b Hgc0 Hsqi Hm2) as Ec0. subst c0.
    pose proof (play_app _ _ _ _ _ _ _ _ P1a (play_app _ _ _ _ _ _ _ _ P2a' P2b)) as Pcut.
    assert (Hlt : length (ms1' ++ ms2a' ++ ms2b) < T).
    { rewrite !app_length. rewrite !app_length in HTs. simpl in HTs. lia. }
    destruct (IH _ Hlt _ _ _ _ eq_refl Pcut) as (t & M' & Hk & Ht' & HM').
    pose proof (play_mcount _ _ _ _ _ P1a) as EMa. pose proof (play_mcount _ _ _ _ _ P2a') as EM0'.
    rewrite !mcount_app in HMs. simpl in HMs.
    exists t, M'. split; [assumption|split; [lia|]].
    assert (mcount (mo :: ms2a') = w2 + mcount ms2a') by (eapply mstep_mcount; eassumption).
    lia.
Qed.

Lemma hcost_inv : forall n p M t, hcost n p M t ->
  exists a r p' u v, n = a + r /\ p = S p' /\ t = u + v /\ kcost a (S p') M u /\ hold r p' v.
Proof.
  intros n p M t H. inversion H as [a r p' M' u v Hk Hh]; subst.
  exists a, r, p', u, v. repeat split; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The floor for holding a square.                                     *)
(* ------------------------------------------------------------------ *)

Theorem holding_a_square_costs_the_recipe : forall T sp ms M c' n,
  length ms = T -> play sp [] ms M c' -> In n c' ->
  exists t M', hcost n sp M' t /\ t <= T /\ M' <= M.
Proof.
  induction T as [T IH] using lt_wf_ind. intros sp ms M c' n HT Hp Hn.
  assert (Hgc : good sp c') by (eapply play_good; [eassumption|apply good_empty]).
  assert (Hn1 : 1 <= n) by (destruct Hgc as (_ & Hpos & _); apply Hpos; assumption).
  assert (HM : M = mcount ms) by (eapply play_mcount; eassumption).
  assert (Hne : ms <> []).
  { intros ->. inversion Hp as [c E1 E2 E3|]; subst. destruct Hn. }
  assert (Hsp1 : 1 <= sp).
  { destruct Hgc as (_ & _ & Hl). destruct c'; [destruct Hn|simpl in Hl; lia]. }
  destruct sp as [|p]; [lia|].
  destruct (lowm_all_or_shorter n ms) as [Hall|Hshort].
  2:{ pose proof (play_low _ _ _ _ _ n Hp (good_empty _)) as Hl. change (lowb n []) with (@nil nat) in Hl.
      assert (Hn' : In n (lowb n c')) by (apply in_lowb; split; [assumption|lia]).
      destruct (IH (length (lowm n ms)) ltac:(lia) _ _ _ _ _ eq_refl Hl Hn') as (t & M' & Hk & Ht & HM').
      pose proof (mcount_lowm_le n ms).
      exists t, M'. repeat split; try assumption; lia. }
  destruct (trace_bounded _ _ _ _ _ n Hp Hall (bounded_nil n)) as [Hbd _].
  pose proof (trace_good _ _ _ _ _ Hp (good_empty _)) as Hgd.
  rewrite Forall_forall in Hbd, Hgd.
  set (Q := fun j => Forall (fun B => B = [] \/ lowb j B <> []) (trace [] ms)).
  assert (Qdec : forall j, {Q j} + {~ Q j}) by (intros j; apply Forall_dec; apply hdec).
  assert (Qn : Q n).
  { unfold Q. rewrite Forall_forall. intros B HB. destruct B as [|y l]; [left; reflexivity|right].
    rewrite (lowb_bounded _ _ (Hbd _ HB)). discriminate. }
  assert (Q0 : ~ Q 0).
  { unfold Q. rewrite Forall_forall. intros HQ.
    pose proof (trace_last _ _ _ _ _ Hp Hne) as Hlast. destruct (HQ _ Hlast) as [E|E].
    - rewrite E in Hn. destruct Hn.
    - apply E. destruct (lowb 0 c') as [|y l] eqn:El; [reflexivity|exfalso].
      assert (Hy : In y (lowb 0 c')) by (rewrite El; left; reflexivity).
      apply in_lowb in Hy. destruct Hy as [Hy1 Hy2]. destruct Hgc as (_ & Hpos & _).
      specialize (Hpos _ Hy1). lia. }
  destruct (least_true Q Qdec n Qn Q0) as (m & Hm & Qm & Qm1).
  assert (HQm : forall B, In B (trace [] ms) -> B = [] \/ lowb m B <> []) by (apply Forall_forall; exact Qm).
  assert (HE : exists B, In B (trace [] ms) /\ lowb m B = [m]).
  { destruct (Forall_Exists_dec _ (hdec (m - 1)) (trace [] ms)) as [HF|HEx]; [contradiction|].
    apply Exists_exists in HEx. destruct HEx as (B & HB & HnB). exists B. split; [assumption|].
    destruct (HQm B HB) as [Hl|Hl]; [exfalso; apply HnB; left; assumption|].
    apply lowb_step; try lia; try assumption.
    - apply (Hgd B HB).
    - destruct (board_eq_dec (lowb (m - 1) B) []); [assumption|exfalso; apply HnB; right; assumption]. }
  destruct HE as (x & Hxin & Hx).
  apply in_split in Hxin. destruct Hxin as (l1 & l2 & Ht).
  destruct (trace_split _ _ _ _ _ _ _ _ Hp Ht) as (ms1 & ms2 & M1 & M2 & Ems & P1 & P2 & EM & T1 & T2 & Hne1).
  pose proof (play_low _ _ _ _ _ m P1 (good_empty _)) as L1.
  change (lowb m []) with (@nil nat) in L1. rewrite Hx in L1.
  pose proof (play_high _ _ _ _ _ m Hp (good_empty _)) as Hh. change (highb m []) with (@nil nat) in Hh.
  assert (Hhinv : Forall (fun B => length (highb m B) <= p) (trace [] ms)).
  { rewrite Forall_forall. intros B HB. destruct (HQm B HB) as [E|Hl].
    - rewrite E. simpl. lia.
    - pose proof (length_low_high m B). destruct (Hgd B HB) as (_ & _ & Hlen).
      destruct (lowb m B); [congruence|simpl in *; lia]. }
  pose proof (trace_high _ _ _ _ _ m (fun B => length B <= p) Hp (good_empty _) Hhinv) as TH.
  change (highb m []) with (@nil nat) in TH.
  pose proof (play_tight _ p _ _ _ _ Hh TH) as Hh'.
  assert (Elm : lowm m ms = lowm m ms1 ++ lowm m ms2) by (rewrite Ems; apply lowm_app).
  pose proof (length_low_high_moves m ms) as HL. rewrite Elm, app_length in HL.
  pose proof (mcount_low_high m ms) as HMc. rewrite Elm, mcount_app in HMc.
  assert (Hn1' : 1 <= length (lowm m ms1)) by (eapply play_nonempty; [exact L1|discriminate]).
  destruct (one_pebble_alone_costs_the_recipe _ _ _ _ _ eq_refl L1) as (t1 & M1' & K1 & Ht1 & HM1).
  destruct (Nat.eq_dec m n) as [Emn|Hmn].
  - rewrite Emn in *. exists (t1 + 0), M1'. split; [|split; lia].
    eapply hcost_eq; [apply (hcost_split _ _ _ _ _ _ K1 (hold_zero p))|lia|lia|lia].
  - assert (Hnh : In (n - m) (highb m c')).
    { apply in_highb; split; [lia|]. replace (n - m + m) with n by lia. assumption. }
    destruct (IH (length (highm m ms)) ltac:(lia) _ _ _ _ _ eq_refl Hh' Hnh) as (t3 & M3 & K3 & Ht3 & HM3).
    destruct (hcost_inv _ _ _ _ K3) as (a' & r & p' & u & v & En & Ep & Et & Ka & Hr).
    rewrite Ep in *.
    exists (t1 + u + v), (M1' + M3). split; [|split; lia].
    eapply hcost_eq; [apply (absorb _ _ _ _ Ka p' m M1' t1 r v eq_refl K1 Hr)|lia|lia|lia].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 15. The time law between the walls: the recipe can be played.  *)
(* ------------------------------------------------------------------ *)

Definition upb (b : nat) (c : list nat) : list nat := map (fun x => x + b) c.

Definition upm1 (b : nat) (m : move) : move :=
  match m with
  | Place k => Place (k + b)
  | Unplace k => Unplace (k + b)
  | Merge k => Merge (k + b)
  end.

Lemma in_upb : forall b c y, In y (upb b c) <-> exists x, In x c /\ y = x + b.
Proof.
  intros b c y; unfold upb; rewrite in_map_iff; split.
  - intros (x & E & Hx); exists x; split; [assumption|lia].
  - intros (x & Hx & E); exists x; split; [lia|assumption].
Qed.

Lemma upb_ins : forall b k c, upb b (ins k c) = ins (k + b) (upb b c).
Proof.
  intros b k c; induction c as [|x r IH]; [reflexivity|].
  simpl. destruct (Nat.ltb_spec k x); destruct (Nat.ltb_spec (k + b) (x + b)); try lia; [reflexivity|].
  destruct (Nat.eqb_spec k x); destruct (Nat.eqb_spec (k + b) (x + b)); try lia; [reflexivity|].
  simpl. rewrite IH. reflexivity.
Qed.

Lemma upb_del : forall b k c, upb b (del k c) = del (k + b) (upb b c).
Proof.
  intros b k c; unfold del; induction c as [|x r IH]; [reflexivity|].
  simpl. destruct (Nat.eqb_spec x k); destruct (Nat.eqb_spec (x + b) (k + b)); try lia; simpl; rewrite IH; reflexivity.
Qed.

Lemma ins_above_head : forall b k l, 1 <= k -> ins (k + b) (b :: l) = b :: ins (k + b) l.
Proof.
  intros b k l Hk; simpl.
  destruct (Nat.ltb_spec (k + b) b); [lia|]. destruct (Nat.eqb_spec (k + b) b); [lia|reflexivity].
Qed.

Lemma del_above_head : forall b k l, 1 <= k -> del (k + b) (b :: l) = b :: del (k + b) l.
Proof.
  intros b k l Hk; unfold del; simpl. destruct (Nat.eqb_spec b (k + b)); [lia|reflexivity].
Qed.

(* A play, moved up to sit on a pebble at b. *)
Lemma mstep_above : forall q c m c1 w b, mstep q c m c1 w -> good q c -> 1 <= b ->
  mstep (S q) (b :: upb b c) (upm1 b m) (b :: upb b c1) w.
Proof.
  intros q c m c1 w b H [Hs [Hpos Hlen]] Hb.
  destruct H as [c k Hk1 Hn Hpr Hl|c k Hin Hpr|c k Hin Hk2 Hn]; simpl.
  - apply mstep_place_eq.
    + lia.
    + intros [E|E]; [lia|]. apply in_upb in E. destruct E as (x & Hx & E).
      replace x with k in Hx by lia. contradiction.
    + right. destruct Hpr as [->|Hpr]; [left; lia|right].
      apply in_upb. exists (k - 1). split; [assumption|lia].
    + simpl. unfold upb. rewrite map_length. lia.
    + rewrite upb_ins. symmetry. apply ins_above_head. assumption.
  - pose proof (Hpos k Hin) as Hk1.
    apply mstep_unplace_eq.
    + right. apply in_upb. exists k. split; [assumption|reflexivity].
    + right. destruct Hpr as [->|Hpr]; [left; lia|right].
      apply in_upb. exists (k - 1). split; [assumption|lia].
    + rewrite upb_del. symmetry. apply del_above_head. assumption.
  - apply mstep_merge_eq.
    + right. apply in_upb. exists k. split; [assumption|reflexivity].
    + lia.
    + intros [E|E]; [lia|]. apply in_upb in E. destruct E as (x & Hx & E).
      replace x with (k - 1) in Hx by lia. contradiction.
    + rewrite upb_del. symmetry. apply del_above_head. lia.
Qed.

Lemma play_above : forall q c ms M c' b, play q c ms M c' -> good q c -> 1 <= b ->
  play (S q) (b :: upb b c) (map (upm1 b) ms) M (b :: upb b c').
Proof.
  intros q c ms M c' b H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros Hg Hb; simpl; [constructor|].
  econstructor; [apply mstep_above; eassumption|].
  apply IH; [eapply mstep_good; eassumption|assumption].
Qed.

(* A merge-free play, carried out under a pebble a that it never reaches. *)
Lemma play_under : forall p c ms M c' a, play p c ms M c' -> M = 0 -> good p c ->
  Forall (fun m => sq m < a) ms -> (forall x, In x c -> x < a) ->
  play (S p) (c ++ [a]) ms 0 (c' ++ [a]).
Proof.
  intros p c ms M c' a H; induction H as [c|c m c1 w ms M c2 Hm Hp IH]; intros HM Hg HF Hc; [constructor|].
  assert (Hw : w = 0) by lia. assert (HM0 : M = 0) by lia.
  inversion HF as [|m' l Hsq HF']; subst.
  assert (Hc1 : forall x, In x c1 -> x < a).
  { destruct Hm; simpl in Hsq; intros x Hx.
    - apply in_ins in Hx; destruct Hx as [->|Hx]; [assumption|apply Hc; assumption].
    - apply in_del in Hx; apply Hc; tauto.
    - apply in_del in Hx; apply Hc; tauto. }
  apply (play_cons (S p) (c ++ [a]) m (c1 ++ [a]) 0 ms 0 (c2 ++ [a])).
  - apply (mstep_under_a_pebble _ _ _ _ _ a Hm eq_refl Hc Hc1).
  - apply IH; [reflexivity|eapply mstep_good; eassumption|assumption|assumption].
Qed.

Lemma sq_inv_move : forall m, sq (inv_move m) = sq m.
Proof. intros [k|k|k]; reflexivity. Qed.

Lemma Forall_undo : forall (j : nat) ms, Forall (fun m => sq m <= j) ms -> Forall (fun m => sq m <= j) (undo ms).
Proof.
  intros j ms H. rewrite Forall_forall in *. intros m Hm. unfold undo in Hm.
  apply in_rev in Hm. apply in_map_iff in Hm. destruct Hm as (m0 & <- & Hm0).
  rewrite sq_inv_move. apply H; assumption.
Qed.

Lemma sq_upm1 : forall b m, sq (upm1 b m) = sq m + b.
Proof. intros b [k|k|k]; reflexivity. Qed.

Lemma del_head : forall a b, a <> b -> del a [a; b] = [b].
Proof.
  intros a b H; unfold del; simpl. rewrite Nat.eqb_refl. simpl.
  destruct (Nat.eqb_spec b a); [congruence|reflexivity].
Qed.

Theorem the_recipe_can_be_played : forall n p t, cost n p t ->
  exists ms, play p [] ms 0 [n] /\ length ms = t /\ Forall (fun m => sq m <= n) ms.
Proof.
  intros n p t H; induction H as [p|m g p t1 t2 t3 H1 IH1 H2 IH2 H3 IH3].
  - exists [Place 1]. split; [|split; [reflexivity|repeat constructor]].
    apply play_one. apply mstep_place_eq; [lia|intros []|left; reflexivity|simpl; lia|reflexivity].
  - destruct IH1 as (ms1 & P1 & L1 & F1). destruct IH2 as (ms2 & P2 & L2 & F2).
    destruct IH3 as (ms3 & P3 & L3 & F3).
    destruct (cost_pos _ _ _ H1) as (Hm1 & _ & _). destruct (cost_pos _ _ _ H3) as (Hg1 & _ & _).
    pose proof (play_above _ _ _ _ _ m P3 (good_empty _) Hm1) as PA. simpl in PA.
    pose proof (play_undo _ _ _ _ P2 (good_empty _)) as PU.
    assert (Hgm : good (S p) [m]) by (eapply play_good; [exact P2|apply good_empty]).
    assert (FU : Forall (fun mv => sq mv < g + m) (undo ms2)).
    { pose proof (Forall_undo _ _ F2) as FU. rewrite Forall_forall in *. intros mv Hmv. specialize (FU mv Hmv). lia. }
    assert (Hlt : forall x, In x [m] -> x < g + m) by (intros x [<- | []]; lia).
    pose proof (play_under _ _ _ _ _ (g + m) PU eq_refl Hgm FU Hlt) as PD. simpl in PD.
    exists (ms1 ++ map (upm1 m) ms3 ++ undo ms2). split; [|split].
    + replace (m + g) with (g + m) by lia.
      eapply play_app_zero; [exact P1|]. eapply play_app_zero; [exact PA|exact PD].
    + rewrite !app_length, map_length, length_undo. lia.
    + apply Forall_app; split; [|apply Forall_app; split].
      * rewrite Forall_forall in *. intros mv Hmv. specialize (F1 mv Hmv). lia.
      * rewrite Forall_forall in *. intros mv Hmv. apply in_map_iff in Hmv. destruct Hmv as (m0 & <- & Hm0).
        rewrite sq_upm1. specialize (F3 m0 Hm0). lia.
      * rewrite Forall_forall in *. intros mv Hmv. specialize (FU mv Hmv). lia.
Qed.

Theorem the_hold_recipe_can_be_played : forall r p t, hold r p t ->
  exists ms c', play p [] ms 0 c' /\ length ms = t /\ (r = 0 \/ In r c').
Proof.
  intros r p t H; induction H as [p|m r p t1 t2 Hc Hh IH].
  - exists [], []. split; [constructor|split; [reflexivity|left; reflexivity]].
  - destruct (the_recipe_can_be_played _ _ _ Hc) as (ms1 & P1 & L1 & _).
    destruct IH as (ms2 & c2 & P2 & L2 & Hr).
    destruct (cost_pos _ _ _ Hc) as (Hm1 & _ & _).
    pose proof (play_above _ _ _ _ _ m P2 (good_empty _) Hm1) as PA. simpl in PA.
    exists (ms1 ++ map (upm1 m) ms2), (m :: upb m c2). split; [|split].
    + eapply play_app_zero; [exact P1|exact PA].
    + rewrite app_length, map_length. lia.
    + right. destruct Hr as [-> | Hr]; [left; lia|right].
      apply in_upb. exists r. split; [assumption|lia].
Qed.

Theorem the_merge_recipe_can_be_played : forall a p M t, kcost a p M t ->
  exists ms M', play p [] ms M' [a] /\ length ms = t /\ M' <= M.
Proof.
  intros a p M t H; induction H as [a p t Hc|a g p M t1 t2 Hk IH Hc].
  - destruct (the_recipe_can_be_played _ _ _ Hc) as (ms & P & L & _).
    exists ms, 0. repeat split; [assumption|assumption|lia].
  - destruct IH as (ms1 & M1 & P1 & L1 & HM1).
    destruct (the_recipe_can_be_played _ _ _ Hc) as (ms2 & P2 & L2 & _).
    destruct (kcost_pos _ _ _ _ Hk) as [Ha1 _]. destruct (cost_pos _ _ _ Hc) as (Hg1 & _ & _).
    pose proof (play_above _ _ _ _ _ a P2 (good_empty _) Ha1) as PA. simpl in PA.
    destruct (Nat.eq_dec a 1) as [-> | Ha].
    + exists (ms1 ++ map (upm1 1) ms2 ++ [Unplace 1]), (M1 + (0 + 0)). split; [|split].
      * eapply play_app; [exact P1|]. eapply play_app; [exact PA|].
        apply play_one. apply mstep_unplace_eq; [left; reflexivity|left; reflexivity|].
        rewrite del_head by lia. f_equal. lia.
      * rewrite !app_length, map_length. simpl. lia.
      * lia.
    + exists (ms1 ++ map (upm1 a) ms2 ++ [Merge a]), (M1 + (0 + 1)). split; [|split].
      * eapply play_app; [exact P1|]. eapply play_app; [exact PA|].
        apply play_one. apply mstep_merge_eq; [left; reflexivity|lia| |].
        -- intros [E|[E|[]]]; lia.
        -- rewrite del_head by lia. f_equal. lia.
      * rewrite !app_length, map_length. simpl. lia.
      * lia.
Qed.

Theorem the_toll_recipe_can_be_played : forall n p M t, hcost n p M t ->
  exists ms M' c', play p [] ms M' c' /\ In n c' /\ length ms = t /\ M' <= M.
Proof.
  intros n p M t H; destruct H as [a r p M t1 t2 Hk Hh].
  destruct (the_merge_recipe_can_be_played _ _ _ _ Hk) as (ms1 & M1 & P1 & L1 & HM1).
  destruct (the_hold_recipe_can_be_played _ _ _ Hh) as (ms2 & c2 & P2 & L2 & Hr).
  destruct (kcost_pos _ _ _ _ Hk) as [Ha1 _].
  pose proof (play_above _ _ _ _ _ a P2 (good_empty _) Ha1) as PA. simpl in PA.
  exists (ms1 ++ map (upm1 a) ms2), (M1 + 0), (a :: upb a c2). split; [|split; [|split]].
  - eapply play_app; [exact P1|exact PA].
  - destruct Hr as [-> | Hr]; [left; lia|right]. apply in_upb. exists r. split; [assumption|lia].
  - rewrite app_length, map_length. lia.
  - lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The time law between the walls, in one statement.                   *)
(* ------------------------------------------------------------------ *)

Theorem time_space_merge_law : forall sp M n,
  (forall ms M0 c', play sp [] ms M0 c' -> M0 <= M -> In n c' ->
     exists t M', hcost n sp M' t /\ M' <= M /\ t <= length ms) /\
  (forall t M', hcost n sp M' t -> M' <= M ->
     exists ms M0 c', play sp [] ms M0 c' /\ M0 <= M /\ In n c' /\ length ms = t).
Proof.
  intros sp M n; split.
  - intros ms M0 c' Hp HM Hn.
    destruct (holding_a_square_costs_the_recipe _ _ _ _ _ _ eq_refl Hp Hn) as (t & M' & Hk & Ht & HM').
    exists t, M'. repeat split; [assumption|lia|assumption].
  - intros t M' Hk HM.
    destruct (the_toll_recipe_can_be_played _ _ _ _ Hk) as (ms & M0 & c' & Hp & Hn & Hl & HM0).
    exists ms, M0, c'. repeat split; [assumption|lia|assumption|assumption].
Qed.

(* Knill's theorem: one pebble alone on square n, no merges. *)
Theorem knill_recursion : forall sp n,
  (forall ms, play sp [] ms 0 [n] -> exists t, cost n sp t /\ t <= length ms) /\
  (forall t, cost n sp t -> exists ms, play sp [] ms 0 [n] /\ length ms = t).
Proof.
  intros sp n; split.
  - intros ms Hp.
    destruct (one_pebble_alone_costs_the_recipe _ _ _ _ _ eq_refl Hp) as (t & M' & Hk & Ht & HM').
    assert (M' = 0) by lia. subst M'. exists t. split; [apply kcost_zero_inv; assumption|assumption].
  - intros t Hc. destruct (the_recipe_can_be_played _ _ _ Hc) as (ms & P & L & _).
    exists ms. split; assumption.
Qed.

(* With no merges the bill for holding a square is the merge-free one. *)
Lemma hcost_zero_hold : forall n p t, hcost n p 0 t <-> (1 <= n /\ hold n p t).
Proof.
  intros n p t; split.
  - intros H. destruct (hcost_inv _ _ _ _ H) as (a & r & p' & u & v & -> & -> & -> & Hk & Hh).
    apply kcost_zero_inv in Hk. destruct (cost_pos _ _ _ Hk) as (Ha & _ & _).
    split; [lia|apply hold_split; assumption].
  - intros [Hn H]. inversion H as [p0|m r p0 t1 t2 Hc Hh]; subst; [lia|].
    apply hcost_split; [apply kcost_base; assumption|assumption].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 16. The projection proposition.                                *)
(* The game on a finite directed acyclic graph given by predecessor    *)
(* lists.  Sources (nodes with no predecessor) are held for free and   *)
(* never stored.  A directed path of non-source nodes v_1, ..., v_N    *)
(* (v_j is [nth (j - 1) path 0]) projects every graph play onto a      *)
(* strip play, square j standing for v_j.                              *)
(* ------------------------------------------------------------------ *)

Section Projection.

Variable preds : nat -> list nat.

Definition covered (C : list nat) (u : nat) : Prop := preds u = [] \/ In u C.

Inductive gmstep (sp : nat) : list nat -> move -> list nat -> nat -> Prop :=
| gmstep_place : forall C v, preds v <> [] -> ~ In v C ->
    (forall u, In u (preds v) -> covered C u) -> length C < sp ->
    gmstep sp C (Place v) (v :: C) 0
| gmstep_unplace : forall C v, In v C -> (forall u, In u (preds v) -> covered C u) ->
    gmstep sp C (Unplace v) (del v C) 0
| gmstep_merge : forall C v, In v C -> (exists u, In u (preds v) /\ ~ covered C u) ->
    gmstep sp C (Merge v) (del v C) 1.

Inductive gplay (sp : nat) : list nat -> list move -> nat -> list nat -> Prop :=
| gplay_nil : forall C, gplay sp C [] 0 C
| gplay_cons : forall C m C1 w ms M C2, gmstep sp C m C1 w -> gplay sp C1 ms M C2 ->
    gplay sp C (m :: ms) (w + M) C2.

Definition gvisits (sp : nat) (ms : list move) (x : nat) : Prop :=
  exists ms1 ms2 M1 C1, ms = ms1 ++ ms2 /\ gplay sp [] ms1 M1 C1 /\ In x C1.

Variable path : list nat.
Hypothesis path_nodup : NoDup path.
Hypothesis path_not_sources : forall v, In v path -> preds v <> [].
Hypothesis path_linked : forall i, S i < length path ->
  In (nth i path 0) (preds (nth (S i) path 0)).

Definition proj (C : list nat) : list nat :=
  filter (fun j => memb (nth (j - 1) path 0) C) (seq 1 (length path)).

Lemma in_proj : forall C i,
  In i (proj C) <-> 1 <= i <= length path /\ In (nth (i - 1) path 0) C.
Proof.
  intros C i; unfold proj; rewrite filter_In, in_seq, memb_spec; split;
    intros [H1 H2]; split; auto; lia.
Qed.

Lemma seq_sorted : forall n a, StronglySorted lt (seq a n).
Proof.
  induction n as [|n IH]; intros a; simpl; constructor; auto.
  apply Forall_forall; intros x Hx; apply in_seq in Hx; lia.
Qed.

Lemma proj_sorted : forall C, StronglySorted lt (proj C).
Proof. intros C; apply sorted_filter, seq_sorted. Qed.

Lemma proj_empty : proj [] = [].
Proof.
  unfold proj. generalize (seq 1 (length path)); intros l.
  induction l; simpl; auto.
Qed.

Lemma path_index : forall i j, i < length path -> j < length path ->
  nth i path 0 = nth j path 0 -> i = j.
Proof. intros; apply (proj1 (NoDup_nth path 0) path_nodup); assumption. Qed.

Lemma proj_same : forall C1 C2,
  (forall u, In u path -> (In u C1 <-> In u C2)) -> proj C1 = proj C2.
Proof.
  intros C1 C2 H; apply sorted_ext; try apply proj_sorted.
  intros i; rewrite !in_proj. split; intros [Hi Hn]; split; auto;
    apply H; auto; apply nth_In; lia.
Qed.

Lemma map_nodup_inj : forall (f : nat -> nat) l, NoDup l ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup (map f l).
Proof.
  intros f l Hl; induction Hl as [|x l Hx Hl IH]; intros Hinj; simpl; constructor.
  - intros Hin; apply in_map_iff in Hin as [y [Hy Hyl]].
    assert (y = x) by (apply Hinj; simpl; auto). subst; contradiction.
  - apply IH; intros a b Ha Hb; apply Hinj; simpl; auto.
Qed.

Lemma proj_length : forall C, NoDup C -> length (proj C) <= length C.
Proof.
  intros C HC.
  rewrite <- (map_length (fun j => nth (j - 1) path 0)).
  apply NoDup_incl_length.
  - apply map_nodup_inj.
    + apply NoDup_filter, seq_NoDup.
    + intros x y Hx Hy E. apply in_proj in Hx; apply in_proj in Hy.
      assert (x - 1 = y - 1) by (apply path_index; [lia|lia|assumption]). lia.
  - intros u Hu; apply in_map_iff in Hu as [j [<- Hj]]; apply in_proj in Hj; tauto.
Qed.

Lemma proj_cons : forall n C, n < length path ->
  proj (nth n path 0 :: C) = ins (S n) (proj C).
Proof.
  intros n C Hn. apply sorted_ext; [apply proj_sorted|apply sorted_ins, proj_sorted|].
  intros i; rewrite in_ins, !in_proj; simpl. split.
  - intros [Hi [E|Hc]]; [left|right; auto].
    assert (n = i - 1) by (apply path_index; [lia|lia|assumption]). lia.
  - intros [->|[Hi Hc]]; [split; [lia|left; f_equal; lia]|auto].
Qed.

Lemma proj_del : forall n C, n < length path ->
  proj (del (nth n path 0) C) = del (S n) (proj C).
Proof.
  intros n C Hn. apply sorted_ext; [apply proj_sorted|apply sorted_del, proj_sorted|].
  intros i; rewrite in_del, !in_proj, in_del. split.
  - intros [Hi [Hc Hne]]; split; [auto|]. intros ->; apply Hne; f_equal; lia.
  - intros [[Hi Hc] Hne]; split; [auto|split; [auto|]].
    intros E; apply path_index in E; [lia|lia|lia].
Qed.

Lemma gmstep_nodup : forall sp C m C1 w, gmstep sp C m C1 w -> NoDup C -> NoDup C1.
Proof.
  intros sp C m C1 w H HC; destruct H; [constructor; assumption|apply NoDup_filter; assumption..].
Qed.

(* A path node that is held in the graph game is held on the strip. *)
Lemma linked_held : forall C n, S n < length path ->
  covered C (nth n path 0) -> In (S n) (proj C).
Proof.
  intros C n Hn [Hs|Hc].
  - exfalso; apply (path_not_sources (nth n path 0)); [apply nth_In; lia|assumption].
  - apply in_proj; split; [lia|]. replace (S n - 1) with n by lia; assumption.
Qed.

Lemma gplay_nodup : forall sp C ms M C', gplay sp C ms M C' -> NoDup C -> NoDup C'.
Proof. intros sp C ms M C' H; induction H; eauto using gmstep_nodup. Qed.

Lemma gmstep_projects : forall sp C m C1 w, gmstep sp C m C1 w -> NoDup C ->
  exists pms w', play sp (proj C) pms w' (proj C1) /\ w' <= w /\ length pms <= 1.
Proof.
  intros sp C m C1 w H HC.
  assert (Hoff : forall v C', ~ In v path -> (forall u, u <> v -> (In u C' <-> In u C)) ->
            exists pms w', play sp (proj C) pms w' (proj C') /\ w' <= w /\ length pms <= 1).
  { intros v C' Hv HE. exists [], 0. rewrite (proj_same C' C); [split; [constructor|simpl; lia]|].
    intros u Hu; apply HE; intros ->; contradiction. }
  assert (Hj : forall n, n < length path -> In (S n) (proj C) <-> In (nth n path 0) C).
  { intros n Hn; rewrite in_proj; replace (S n - 1) with n by lia; split; [tauto|split; [lia|auto]]. }
  destruct H as [C v Hns Hn Hcov Hl|C v Hin Hcov|C v Hin Hex].
  - destruct (in_dec Nat.eq_dec v path) as [Hp|Hp].
    + destruct (In_nth _ _ 0 Hp) as [n [Hnl <-]].
      exists [Place (S n)], 0. split; [|simpl; lia].
      apply play_one, mstep_place_eq; [lia| | |pose proof (proj_length C HC); lia|apply proj_cons; auto].
      * rewrite Hj; auto.
      * destruct n as [|n]; [left; reflexivity|right; replace (S (S n) - 1) with (S n) by lia].
        apply linked_held; [lia|]. apply Hcov, path_linked; lia.
    + apply (Hoff v); auto. intros u Hu; simpl; split; [intros [E|E]; [congruence|auto]|auto].
  - destruct (in_dec Nat.eq_dec v path) as [Hp|Hp].
    + destruct (In_nth _ _ 0 Hp) as [n [Hnl <-]].
      exists [Unplace (S n)], 0. split; [|simpl; lia].
      apply play_one, mstep_unplace_eq; [rewrite Hj; auto| |apply proj_del; auto].
      destruct n as [|n]; [left; reflexivity|right; replace (S (S n) - 1) with (S n) by lia].
      apply linked_held; [lia|]. apply Hcov, path_linked; lia.
    + apply (Hoff v); auto. intros u Hu; rewrite in_del; tauto.
  - destruct (in_dec Nat.eq_dec v path) as [Hp|Hp].
    + destruct (In_nth _ _ 0 Hp) as [n [Hnl <-]].
      destruct (Nat.eq_dec n 0) as [->|Hn0].
      * exists [Unplace 1], 0. split; [|simpl; lia].
        apply play_one, mstep_unplace_eq; [rewrite Hj; auto|left; reflexivity|apply proj_del; auto].
      * destruct (in_dec Nat.eq_dec n (proj C)) as [Hin'|Hout].
        -- exists [Unplace (S n)], 0. split; [|simpl; lia].
           apply play_one, mstep_unplace_eq; [rewrite Hj; auto| |apply proj_del; auto].
           right; replace (S n - 1) with n by lia; exact Hin'.
        -- exists [Merge (S n)], 1. split; [|simpl; lia].
           apply play_one, mstep_merge_eq; [rewrite Hj; auto|lia| |apply proj_del; auto].
           replace (S n - 1) with n by lia; exact Hout.
    + apply (Hoff v); auto. intros u Hu; rewrite in_del; tauto.
Qed.

Theorem a_path_plays_the_strip : forall sp C ms M C', gplay sp C ms M C' -> NoDup C ->
  exists pms M', play sp (proj C) pms M' (proj C') /\ M' <= M /\ length pms <= length ms.
Proof.
  intros sp C ms M C' H; induction H as [C|C m C1 w ms M C2 Hm Hp IH]; intros HC.
  - exists [], 0; split; [constructor|simpl; lia].
  - destruct (gmstep_projects _ _ _ _ _ Hm HC) as [p1 [w' [P1 [Hw Hl1]]]].
    destruct (IH (gmstep_nodup _ _ _ _ _ Hm HC)) as [p2 [M' [P2 [HM Hl2]]]].
    exists (p1 ++ p2), (w' + M'); split; [eapply play_app; eassumption|].
    rewrite app_length; simpl; lia.
Qed.

Lemma gmstep_det : forall sp C m C1 w1 C2 w2,
  gmstep sp C m C1 w1 -> gmstep sp C m C2 w2 -> C1 = C2 /\ w1 = w2.
Proof.
  intros sp C m C1 w1 C2 w2 H1 H2; destruct H1; inversion H2; subst; auto.
Qed.

Lemma gplay_split : forall sp ms1 ms2 C M C2, gplay sp C (ms1 ++ ms2) M C2 ->
  exists M1 M2 C1, gplay sp C ms1 M1 C1 /\ gplay sp C1 ms2 M2 C2 /\ M = M1 + M2.
Proof.
  induction ms1 as [|m ms1 IH]; intros ms2 C M C2 H; simpl in H.
  - exists 0, M, C; repeat split; [constructor|assumption].
  - inversion H as [|C0 m0 C1 w ms0 M0 C3 Hm Hp]; subst.
    destruct (IH _ _ _ _ Hp) as [M1 [M2 [C1' [P1 [P2 E]]]]].
    exists (w + M1), M2, C1'; repeat split; [econstructor; eassumption|assumption|lia].
Qed.

Lemma gplay_det : forall sp C ms M1 C1 M2 C2,
  gplay sp C ms M1 C1 -> gplay sp C ms M2 C2 -> C1 = C2 /\ M1 = M2.
Proof.
  intros sp C ms M1 C1 M2 C2 H1; revert M2 C2; induction H1; intros M2' C2' H2.
  - inversion H2; subst; auto.
  - inversion H2 as [|C' m' C1' w' ms' M' C2'' Hm' Hp']; subst.
    destruct (gmstep_det _ _ _ _ _ _ _ H Hm') as [<- <-].
    destruct (IHgplay _ _ Hp') as [-> ->]; auto.
Qed.

(* A graph play holding v_j at its end gives a strip play reaching j with
   no more merges. *)
Theorem a_path_inherits_the_merge_wall : forall sp ms M C' j,
  gplay sp [] ms M C' -> 1 <= j <= length path -> In (nth (j - 1) path 0) C' ->
  exists M', M' <= M /\ reaches sp M' j.
Proof.
  intros sp ms M C' j H Hj Hin.
  destruct (a_path_plays_the_strip _ _ _ _ _ H (NoDup_nil _)) as [pms [M' [P [HM _]]]].
  rewrite proj_empty in P. exists M'; split; [assumption|].
  exists (proj C'); split; [eapply play_reach; eassumption|apply in_proj; auto].
Qed.

(* A graph play of length T that visits v_N forces 2N <= T + S. *)
Theorem a_path_inherits_the_time_floor : forall sp ms M C' j,
  gplay sp [] ms M C' -> 1 <= j <= length path -> gvisits sp ms (nth (j - 1) path 0) ->
  2 * j <= length ms + sp.
Proof.
  intros sp ms M C' j H Hj [ms1 [ms2 [M1 [C1 [-> [P1 Hin]]]]]].
  destruct (gplay_split _ _ _ _ _ _ H) as [M1' [M2 [C1' [Q1 [Q2 _]]]]].
  destruct (gplay_det _ _ _ _ _ _ _ P1 Q1) as [<- _].
  destruct (a_path_plays_the_strip _ _ _ _ _ Q1 (NoDup_nil _)) as [p1 [N1 [R1 [_ L1]]]].
  destruct (a_path_plays_the_strip _ _ _ _ _ Q2
              (gplay_nodup _ _ _ _ _ Q1 (NoDup_nil _))) as [p2 [N2 [R2 [_ L2]]]].
  rewrite proj_empty in R1.
  assert (Hv : visits sp (p1 ++ p2) j).
  { exists p1, p2, N1, (proj C1); repeat split; [assumption|apply in_proj; auto]. }
  pose proof (time_lower_bound _ _ _ _ _ (play_app _ _ _ _ _ _ _ _ R1 R2) Hv).
  rewrite app_length in *; lia.
Qed.

(* With three pebbles and at most four merges the path inherits the
   exact strip wall of Part 9. *)
Theorem a_path_inherits_the_three_pebble_wall : forall ms M C' j,
  M <= 4 -> gplay 3 [] ms M C' -> 1 <= j <= length path -> In (nth (j - 1) path 0) C' ->
  j <= 7 + 2 * M.
Proof.
  intros ms M C' j HM H Hj Hin.
  destruct (a_path_inherits_the_merge_wall _ _ _ _ _ H Hj Hin) as [M' [HM' R]].
  destruct (space_merge_law_three_pebbles M' ltac:(lia)) as [_ Hup].
  specialize (Hup _ R); lia.
Qed.

(* With two or more pebbles and any number of merges the path inherits
   the strip wall of Part 10. *)
Theorem a_path_inherits_the_wall : forall sp ms M C' j, 2 <= sp ->
  gplay sp [] ms M C' -> 1 <= j <= length path -> In (nth (j - 1) path 0) C' ->
  j <= 2 ^ sp - 1 + M * 2 ^ (sp - 2).
Proof.
  intros sp ms M C' j Hsp H Hj Hin.
  destruct (a_path_inherits_the_merge_wall _ _ _ _ _ H Hj Hin) as [M' [HM' R]].
  exact (space_merge_wall_within_budget sp M M' j Hsp HM' R).
Qed.

(* A graph play that ends holding v_j pays at least the strip's bill for
   square j. *)
Theorem a_path_inherits_the_time_law : forall sp ms M C' j,
  gplay sp [] ms M C' -> 1 <= j <= length path -> In (nth (j - 1) path 0) C' ->
  exists t M', hcost j sp M' t /\ M' <= M /\ t <= length ms.
Proof.
  intros sp ms M C' j H Hj Hin.
  destruct (a_path_plays_the_strip _ _ _ _ _ H (NoDup_nil _)) as [pms [M' [P [HM HL]]]].
  rewrite proj_empty in P.
  assert (Hin' : In j (proj C')) by (apply in_proj; auto).
  destruct (holding_a_square_costs_the_recipe _ _ _ _ _ _ eq_refl P Hin') as (t & M'' & Hk & Ht & HM'').
  exists t, M''. repeat split; [assumption|lia|lia].
Qed.

End Projection.

(* ------------------------------------------------------------------ *)
(* Part 17. Wide graphs: the toll that comes from the function.        *)
(* ------------------------------------------------------------------ *)

From Coq Require Import ZArith.
From Coq Require Import Sorting.Permutation.

(* A step sends at most n boards to one. *)
Definition at_most_to_one {X Y : Type} (n : nat) (f : X -> Y) : Prop :=
  forall l y, NoDup l -> (forall x, In x l -> f x = y) -> length l <= n.

Lemma filter_split_length : forall (X : Type) (p : X -> bool) (l : list X),
  length l = length (filter p l) + length (filter (fun x => negb (p x)) l).
Proof.
  intros X p l; induction l as [|x l IH]; simpl; [reflexivity|].
  destruct (p x); simpl; lia.
Qed.

(* Boards that land in a list of m places, at most a to a place, number at most a times m. *)
Lemma piles_count : forall (X Y : Type) (dec : forall y y' : Y, {y = y'} + {y <> y'})
    (a : nat) (f : X -> Y),
  at_most_to_one a f ->
  forall (m : list Y) (l : list X), NoDup l -> (forall x, In x l -> In (f x) m) ->
  length l <= a * length m.
Proof.
  intros X Y dec a f Hf m; induction m as [|y m IH]; intros l Hnd Hin.
  - destruct l as [|x l]; simpl; [lia|]. exfalso; exact (Hin x (or_introl eq_refl)).
  - set (p := fun x => if dec (f x) y then true else false).
    rewrite (filter_split_length X p l).
    assert (H1 : length (filter p l) <= a).
    { apply (Hf _ y); [apply NoDup_filter; exact Hnd|].
      intros x Hx; apply filter_In in Hx; destruct Hx as [_ Hx]; unfold p in Hx.
      destruct (dec (f x) y); [assumption|discriminate]. }
    assert (H2 : length (filter (fun x => negb (p x)) l) <= a * length m).
    { apply IH; [apply NoDup_filter; exact Hnd|].
      intros x Hx; apply filter_In in Hx; destruct Hx as [Hx Hp]; unfold p in Hp.
      destruct (dec (f x) y) as [E|E]; [discriminate|].
      destruct (Hin x Hx) as [E'|E']; [exfalso; apply E; symmetry; exact E'|exact E']. }
    simpl; lia.
Qed.

Lemma steps_compose : forall (X Y Z : Type) (dec : forall y y' : Y, {y = y'} + {y <> y'})
    (a b : nat) (f : X -> Y) (g : Y -> Z),
  at_most_to_one a f -> at_most_to_one b g -> at_most_to_one (a * b) (fun x => g (f x)).
Proof.
  intros X Y Z dec a b f g Hf Hg l z Hnd Hall.
  assert (Hm : length (nodup dec (map f l)) <= b).
  { apply (Hg _ z); [apply NoDup_nodup|].
    intros y Hy; apply nodup_In in Hy; apply in_map_iff in Hy.
    destruct Hy as (x & <- & Hx); exact (Hall x Hx). }
  assert (Hl : length l <= a * length (nodup dec (map f l))).
  { apply (piles_count X Y dec a f Hf); [exact Hnd|].
    intros x Hx; apply nodup_In; apply in_map; exact Hx. }
  nia.
Qed.

(* Run a list of steps, first to last. *)
Fixpoint run_steps {X : Type} (gs : list (X -> X)) (x : X) : X :=
  match gs with
  | [] => x
  | g :: r => run_steps r (g x)
  end.

(* Steps that each send at most two boards to one send, together, at most 2^(their number) to one. *)
Theorem a_chain_of_halvings : forall (X : Type) (dec : forall x x' : X, {x = x'} + {x <> x'})
    (gs : list (X -> X)),
  Forall (at_most_to_one 2) gs -> at_most_to_one (2 ^ length gs) (run_steps gs).
Proof.
  intros X dec gs; induction gs as [|g r IH]; intros Hall.
  - intros l y Hnd Hy; simpl.
    destruct l as [|x [|x' l]]; simpl; [lia|lia|exfalso].
    inversion Hnd as [|? ? Hni _]; subst. apply Hni; left.
    simpl in Hy. rewrite (Hy x (or_introl eq_refl)).
    apply Hy; right; left; reflexivity.
  - inversion Hall as [|? ? Hg Hr]; subst.
    change (at_most_to_one (2 ^ S (length r)) (fun x => run_steps r (g x))).
    rewrite Nat.pow_succ_r'.
    apply (steps_compose X X X dec); [exact Hg|exact (IH Hr)].
Qed.

(* So a run of steps that sends every one of a list of distinct boards to the same board has at least
   as many halvings in it as the list needs: for a sorter the list is the n! orders of n distinct keys. *)
Theorem a_sorter_pays_for_every_order : forall (X : Type) (dec : forall x x' : X, {x = x'} + {x <> x'})
    (gs : list (X -> X)) (orders : list X) (sorted : X),
  Forall (at_most_to_one 2) gs -> NoDup orders ->
  (forall x, In x orders -> run_steps gs x = sorted) ->
  length orders <= 2 ^ length gs.
Proof.
  intros X dec gs orders sorted Hall Hnd Hs.
  exact (a_chain_of_halvings X dec gs Hall orders sorted Hnd Hs).
Qed.

(* A comparator puts the smaller of two keys first: it sends at most two pairs to one. *)
Definition comparator (p : nat * nat) : nat * nat := (Nat.min (fst p) (snd p), Nat.max (fst p) (snd p)).

Theorem a_comparator_merges_two : at_most_to_one 2 comparator.
Proof.
  intros l [u v] Hnd Hall.
  assert (Hincl : incl l [(u, v); (v, u)]).
  { intros [a b] Hin. specialize (Hall _ Hin). unfold comparator in Hall; simpl in Hall.
    injection Hall as H1 H2. simpl.
    destruct (Nat.le_ge_cases a b) as [L|L].
    - rewrite Nat.min_l in H1 by exact L. rewrite Nat.max_r in H2 by exact L. left; congruence.
    - rewrite Nat.min_r in H1 by exact L. rewrite Nat.max_l in H2 by exact L. right; left; congruence. }
  exact (NoDup_incl_length Hnd Hincl).
Qed.

(* A comparator on two registers of a bigger machine: the other registers ride along. *)
Theorem a_step_beside_idle_registers : forall (A B : Type) (n : nat) (f : A -> A),
  at_most_to_one n f -> at_most_to_one n (fun p : A * B => (f (fst p), snd p)).
Proof.
  intros A B n f Hf l [u r] Hnd Hall.
  rewrite <- (map_length fst l).
  apply (Hf _ u).
  - assert (Hsnd : forall p, In p l -> snd p = r).
    { intros p Hp. specialize (Hall p Hp). congruence. }
    clear Hall. induction l as [|p l IH]; simpl; [constructor|].
    inversion Hnd as [|? ? Hni Hnd']; subst. constructor.
    + intros Hin. apply in_map_iff in Hin. destruct Hin as (q & Hq & Hql).
      apply Hni. destruct p as [p1 p2], q as [q1 q2]. simpl in Hq.
      pose proof (Hsnd (p1, p2) (or_introl eq_refl)) as E1.
      pose proof (Hsnd (q1, q2) (or_intror Hql)) as E2. simpl in E1, E2. subst. exact Hql.
    + apply IH; [exact Hnd'|]. intros q Hq; apply Hsnd; right; exact Hq.
  - intros a Ha. apply in_map_iff in Ha. destruct Ha as (p & <- & Hp).
    specialize (Hall p Hp). congruence.
Qed.

(* A butterfly over the whole numbers forgets nothing: its two outputs give back its two inputs. *)
Theorem a_butterfly_forgets_nothing : forall w a b a' b' : Z,
  (w <> 0 -> a + w * b = a' + w * b' -> a - w * b = a' - w * b' -> a = a' /\ b = b')%Z.
Proof.
  intros w a b a' b' Hw H1 H2.
  assert (Ha : a = a') by lia. subst a'.
  split; [reflexivity|].
  apply (Z.mul_reg_l _ _ w Hw). lia.
Qed.

(* On numbers that wrap around at 2m the plain butterfly sends two pairs to one. *)
Theorem a_wraparound_butterfly_merges : forall m a b : Z,
  (0 < m ->
   ((a + m) + (b + m)) mod (2 * m) = (a + b) mod (2 * m) /\
   ((a + m) - (b + m)) mod (2 * m) = (a - b) mod (2 * m))%Z.
Proof.
  intros m a b Hm; split.
  - replace (a + m + (b + m))%Z with (a + b + 1 * (2 * m))%Z by lia.
    apply Z_mod_plus_full.
  - f_equal; lia.
Qed.

(* The n! orders of the keys 1 to n, built by putting key n into every gap of an order of the others. *)
Fixpoint inserts (x : nat) (p : list nat) : list (list nat) :=
  match p with
  | [] => [[x]]
  | y :: r => (x :: p) :: map (cons y) (inserts x r)
  end.

Fixpoint orders_of (n : nat) : list (list nat) :=
  match n with
  | 0 => [[]]
  | S m => flat_map (inserts (S m)) (orders_of m)
  end.

Lemma length_inserts : forall x p, length (inserts x p) = S (length p).
Proof.
  intros x p; induction p as [|y r IH]; simpl; [reflexivity|].
  rewrite map_length, IH; reflexivity.
Qed.

Lemma inserts_perm : forall x p q, In q (inserts x p) -> Permutation q (x :: p).
Proof.
  intros x p; induction p as [|z r IH]; intros q Hq; simpl in Hq.
  - destruct Hq as [<- | []]. apply Permutation_refl.
  - destruct Hq as [<- | Hq]; [apply Permutation_refl|].
    apply in_map_iff in Hq. destruct Hq as (q' & <- & Hq').
    eapply Permutation_trans; [apply perm_skip; apply (IH _ Hq')|apply perm_swap].
Qed.

Lemma filter_absent : forall x l, ~ In x l -> filter (fun y => negb (y =? x)) l = l.
Proof.
  intros x l; induction l as [|y r IH]; intros Hx; simpl; [reflexivity|].
  destruct (y =? x) eqn:E.
  - apply Nat.eqb_eq in E. exfalso; apply Hx; left; exact E.
  - simpl. rewrite IH; [reflexivity|]. intros H; apply Hx; right; exact H.
Qed.

Lemma strip_inserts : forall x p q, ~ In x p -> In q (inserts x p) ->
  filter (fun y => negb (y =? x)) q = p.
Proof.
  intros x p; induction p as [|z r IH]; intros q Hx Hq; simpl in Hq.
  - destruct Hq as [<- | []]. simpl. rewrite Nat.eqb_refl. reflexivity.
  - destruct Hq as [<- | Hq].
    + change (filter (fun y => negb (y =? x)) (x :: z :: r)) with
        (if negb (x =? x) then x :: filter (fun y => negb (y =? x)) (z :: r)
         else filter (fun y => negb (y =? x)) (z :: r)).
      rewrite Nat.eqb_refl. simpl negb. cbv iota. apply filter_absent; exact Hx.
    + apply in_map_iff in Hq. destruct Hq as (q' & <- & Hq').
      simpl. destruct (z =? x) eqn:E.
      * apply Nat.eqb_eq in E. exfalso; apply Hx; left; exact E.
      * simpl. rewrite (IH q'); [reflexivity| |exact Hq']. intros H; apply Hx; right; exact H.
Qed.

Lemma nodup_map_cons : forall (z : nat) (L : list (list nat)), NoDup L -> NoDup (map (cons z) L).
Proof.
  intros z L H; induction H as [|q L Hni Hnd IH]; simpl; constructor; [|exact IH].
  intros Hin. apply in_map_iff in Hin. destruct Hin as (q' & E & Hq').
  injection E as E. subst. exact (Hni Hq').
Qed.

Lemma nodup_inserts : forall x p, ~ In x p -> NoDup (inserts x p).
Proof.
  intros x p; induction p as [|z r IH]; intros Hx; simpl.
  - constructor; [intros []|constructor].
  - constructor.
    + intros Hin. apply in_map_iff in Hin. destruct Hin as (q' & E & _).
      injection E as E _. apply Hx; left; exact E.
    + apply nodup_map_cons. apply IH. intros H; apply Hx; right; exact H.
Qed.

Lemma nodup_append : forall (A : Type) (l l' : list A),
  NoDup l -> NoDup l' -> (forall a, In a l -> ~ In a l') -> NoDup (l ++ l').
Proof.
  intros A l l' H; induction H as [|a l Hni Hnd IH]; intros Hl' Hd; simpl; [exact Hl'|].
  constructor.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (Hni Hin)|].
    exact (Hd a (or_introl eq_refl) Hin).
  - apply IH; [exact Hl'|]. intros b Hb; apply Hd; right; exact Hb.
Qed.

Lemma orders_facts : forall n p, In p (orders_of n) -> Permutation p (seq 1 n).
Proof.
  induction n as [|m IH]; intros p Hp; simpl in Hp.
  - destruct Hp as [<- | []]. apply Permutation_refl.
  - apply in_flat_map in Hp. destruct Hp as (p0 & Hp0 & Hp).
    eapply Permutation_trans; [apply (inserts_perm _ _ _ Hp)|].
    replace (S m) with (m + 1) at 2 by lia. rewrite seq_app.
    eapply Permutation_trans; [apply perm_skip; apply (IH _ Hp0)|].
    simpl. apply Permutation_cons_append.
Qed.

Lemma orders_small : forall n p, In p (orders_of n) -> ~ In (S n) p.
Proof.
  intros n p Hp Hin.
  apply (Permutation_in _ (orders_facts n p Hp)) in Hin.
  apply in_seq in Hin. lia.
Qed.

Lemma nodup_orders : forall n, NoDup (orders_of n).
Proof.
  induction n as [|m IH]; simpl; [constructor; [intros []|constructor]|].
  assert (Hs : forall p, In p (orders_of m) -> ~ In (S m) p) by (apply orders_small).
  revert IH Hs. generalize (orders_of m) as L.
  induction L as [|a L IHL]; intros Hnd Hs; simpl; [constructor|].
  inversion Hnd as [|? ? Hni Hnd']; subst.
  apply nodup_append.
  - apply nodup_inserts. apply Hs; left; reflexivity.
  - apply IHL; [exact Hnd'|]. intros p Hp; apply Hs; right; exact Hp.
  - intros q Hq Hq'. apply in_flat_map in Hq'. destruct Hq' as (b & Hb & Hqb).
    apply Hni.
    rewrite <- (strip_inserts (S m) a q (Hs a (or_introl eq_refl)) Hq).
    rewrite (strip_inserts (S m) b q (Hs b (or_intror Hb)) Hqb). exact Hb.
Qed.

Lemma length_orders : forall n, length (orders_of n) = fact n.
Proof.
  induction n as [|m IH]; simpl; [reflexivity|].
  assert (Hl : forall p, In p (orders_of m) -> length p = m).
  { intros p Hp. rewrite (Permutation_length (orders_facts m p Hp)). apply seq_length. }
  rewrite <- IH. revert Hl. generalize (orders_of m) as L.
  induction L as [|a L IHL]; intros Hl; simpl; [lia|].
  rewrite app_length, length_inserts, (Hl a (or_introl eq_refl)).
  rewrite IHL by (intros p Hp; apply Hl; right; exact Hp). lia.
Qed.

(* The comparison bound as a count of merges: steps on rows of numbers, each sending at most two rows
   to one, that send every order of the keys 1 to n to the same row, number at least log2 of n!. *)
Theorem sorting_takes_the_halvings_of_the_orders : forall (n : nat) (gs : list (list nat -> list nat))
    (sorted : list nat),
  Forall (at_most_to_one 2) gs ->
  (forall p, Permutation p (seq 1 n) -> run_steps gs p = sorted) ->
  fact n <= 2 ^ length gs.
Proof.
  intros n gs sorted Hall Hs.
  rewrite <- length_orders.
  apply (a_sorter_pays_for_every_order _ (list_eq_dec Nat.eq_dec) gs (orders_of n) sorted Hall).
  - apply nodup_orders.
  - intros p Hp. apply Hs. apply orders_facts; exact Hp.
Qed.

(* A comparator on registers i and j of a row: the larger key goes to register j. *)
Definition other (i j k : nat) : nat := if k =? i then j else if k =? j then i else k.

Definition swap_at (i j : nat) (l : list nat) : list nat :=
  map (fun k => nth (other i j k) l 0) (seq 0 (length l)).

Definition compare_at (i j : nat) (l : list nat) : list nat :=
  if (i <? length l) && (j <? length l) && (nth j l 0 <? nth i l 0) then swap_at i j l else l.

Lemma other_twice : forall i j k, other i j (other i j k) = k.
Proof.
  intros i j k; unfold other.
  destruct (k =? i) eqn:E1.
  - apply Nat.eqb_eq in E1. destruct (j =? i) eqn:E3.
    + apply Nat.eqb_eq in E3. lia.
    + rewrite Nat.eqb_refl. lia.
  - destruct (k =? j) eqn:E2.
    + rewrite Nat.eqb_refl. apply Nat.eqb_eq in E2. lia.
    + rewrite E1, E2. reflexivity.
Qed.

Lemma length_swap_at : forall i j l, length (swap_at i j l) = length l.
Proof. intros; unfold swap_at; rewrite map_length, seq_length; reflexivity. Qed.

Lemma nth_swap_at : forall i j l k, k < length l ->
  nth k (swap_at i j l) 0 = nth (other i j k) l 0.
Proof.
  intros i j l k Hk. unfold swap_at.
  rewrite (nth_indep _ 0 ((fun k => nth (other i j k) l 0) 0))
    by (rewrite map_length, seq_length; exact Hk).
  rewrite (map_nth (fun k => nth (other i j k) l 0)).
  rewrite seq_nth by exact Hk. reflexivity.
Qed.

Lemma swap_at_twice : forall i j l, i < length l -> j < length l ->
  swap_at i j (swap_at i j l) = l.
Proof.
  intros i j l Hi Hj. apply (nth_ext _ _ 0 0).
  - rewrite !length_swap_at; reflexivity.
  - intros k Hk. rewrite !length_swap_at in Hk.
    assert (Ho : other i j k < length l).
    { unfold other. destruct (k =? i); [exact Hj|]. destruct (k =? j); [exact Hi|exact Hk]. }
    rewrite nth_swap_at by (rewrite length_swap_at; exact Hk).
    rewrite nth_swap_at by exact Ho.
    rewrite other_twice. reflexivity.
Qed.

Theorem a_comparator_on_a_row_merges_two : forall i j, at_most_to_one 2 (compare_at i j).
Proof.
  intros i j l y Hnd Hall.
  assert (Hincl : incl l [y; swap_at i j y]).
  { intros x Hx. specialize (Hall x Hx). unfold compare_at in Hall.
    destruct ((i <? length x) && (j <? length x) && (nth j x 0 <? nth i x 0)) eqn:E.
    - right; left. apply andb_true_iff in E. destruct E as [E _].
      apply andb_true_iff in E. destruct E as [Ei Ej].
      apply Nat.ltb_lt in Ei. apply Nat.ltb_lt in Ej.
      rewrite <- Hall. apply swap_at_twice; assumption.
    - left; symmetry; exact Hall. }
  exact (NoDup_incl_length Hnd Hincl).
Qed.

(* A network of comparators that sorts every order of n keys has at least log2 of n! comparators. *)
Theorem a_sorting_network_has_the_halvings : forall (n : nat) (net : list (nat * nat))
    (sorted : list nat),
  (forall p, Permutation p (seq 1 n) ->
     run_steps (map (fun c => compare_at (fst c) (snd c)) net) p = sorted) ->
  fact n <= 2 ^ length net.
Proof.
  intros n net sorted Hs.
  rewrite <- (map_length (fun c => compare_at (fst c) (snd c)) net).
  apply (sorting_takes_the_halvings_of_the_orders n _ sorted); [|exact Hs].
  apply Forall_forall. intros g Hg. apply in_map_iff in Hg. destruct Hg as (c & <- & _).
  apply a_comparator_on_a_row_merges_two.
Qed.

(* The five-comparator sorter of four keys, run by Coq on one order. *)
Example five_comparators_sort_four :
  run_steps (map (fun c => compare_at (fst c) (snd c)) [(0, 1); (2, 3); (0, 2); (1, 3); (1, 2)])
    [3; 1; 4; 2] = [1; 2; 3; 4].
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Part 18. The price list.                                            *)
(* ------------------------------------------------------------------ *)

(* The first n prices of a list, added up. *)
Definition psum (l : list nat) (n : nat) : nat := list_sum (firstn n l).

(* A list whose prices never fall. *)
Definition rising (l : list nat) : Prop := StronglySorted le l.

Lemma psum_zero : forall l, psum l 0 = 0.
Proof. intros l; reflexivity. Qed.

Lemma psum_nil : forall n, psum [] n = 0.
Proof. intros n; unfold psum; rewrite firstn_nil; reflexivity. Qed.

Lemma psum_cons : forall x l n, psum (x :: l) (S n) = x + psum l n.
Proof. intros; reflexivity. Qed.

Lemma psum_step : forall l n, n < length l -> psum l (S n) = psum l n + nth n l 0.
Proof.
  induction l as [|x l IH]; intros n Hn; simpl in Hn; [lia|].
  destruct n as [|n]; [rewrite psum_cons, !psum_zero; simpl; lia|].
  rewrite !psum_cons, IH by lia. simpl. lia.
Qed.

Lemma rising_head_le : forall x l k, rising (x :: l) -> k < length (x :: l) -> x <= nth k (x :: l) 0.
Proof.
  intros x l k H Hk. destruct k as [|k]; simpl; [lia|].
  inversion H as [|? ? _ Hall]; subst.
  rewrite Forall_forall in Hall. apply Hall. apply nth_In. simpl in Hk. lia.
Qed.

Lemma rising_tail : forall x l, rising (x :: l) -> rising l.
Proof. intros x l H; inversion H; assumption. Qed.

Lemma rising_app_r : forall l1 l2, rising (l1 ++ l2) -> rising l2.
Proof.
  induction l1 as [|x l1 IH]; intros l2 H; simpl in H; [exact H|].
  apply IH. exact (rising_tail _ _ H).
Qed.

Lemma rising_snoc : forall l x, rising l -> (forall z, In z l -> z <= x) -> rising (l ++ [x]).
Proof.
  induction l as [|y l IH]; intros x H Hx; simpl.
  - constructor; constructor.
  - inversion H as [|? ? Hl Hall]; subst. constructor.
    + apply IH; [exact Hl|]. intros z Hz; apply Hx; right; exact Hz.
    + apply Forall_app; split; [exact Hall|]. constructor; [|constructor].
      apply Hx; left; reflexivity.
Qed.

(* Two rising lists with the same prices are the same list. *)
Lemma rising_unique : forall l l', rising l -> rising l' -> Permutation l l' -> l = l'.
Proof.
  induction l as [|a l IH]; intros l' H H' HP.
  - apply Permutation_nil in HP. symmetry; exact HP.
  - destruct l' as [|b l'].
    + apply Permutation_sym in HP. apply Permutation_nil in HP. discriminate.
    + assert (Hab : a = b).
      { inversion H as [|? ? _ Ha]; inversion H' as [|? ? _ Hb]; subst.
        rewrite Forall_forall in Ha, Hb.
        assert (In a (b :: l')) by (apply (Permutation_in _ HP); left; reflexivity).
        assert (In b (a :: l)) by (apply (Permutation_in _ (Permutation_sym HP)); left; reflexivity).
        assert (b <= a) by (destruct H0 as [E|E]; [lia|exact (Hb _ E)]).
        assert (a <= b) by (destruct H1 as [E|E]; [lia|exact (Ha _ E)]).
        lia. }
      subst b. f_equal. apply IH.
      * exact (rising_tail _ _ H).
      * exact (rising_tail _ _ H').
      * exact (Permutation_cons_inv HP).
Qed.

(* Sorting two rising lists together; on a tie the first list goes first. *)
Fixpoint mrg (X : list nat) : list nat -> list nat :=
  match X with
  | [] => fun Y => Y
  | x :: X' =>
      fix aux (Y : list nat) : list nat :=
        match Y with
        | [] => x :: X'
        | y :: Y' => if x <=? y then x :: mrg X' Y else y :: aux Y'
        end
  end.

Lemma mrg_nil_l : forall Y, mrg [] Y = Y.
Proof. reflexivity. Qed.

Lemma mrg_nil_r : forall X, mrg X [] = X.
Proof. intros [|x X]; reflexivity. Qed.

Lemma mrg_cons : forall x X y Y,
  mrg (x :: X) (y :: Y) = if x <=? y then x :: mrg X (y :: Y) else y :: mrg (x :: X) Y.
Proof. reflexivity. Qed.

Lemma mrg_ind : forall (P : list nat -> list nat -> Prop),
  (forall Y, P [] Y) -> (forall X, P X []) ->
  (forall x X y Y, x <= y -> P X (y :: Y) -> P (x :: X) (y :: Y)) ->
  (forall x X y Y, y < x -> P (x :: X) Y -> P (x :: X) (y :: Y)) ->
  forall X Y, P X Y.
Proof.
  intros P H1 H2 H3 H4. induction X as [|x X IHX]; [exact H1|].
  induction Y as [|y Y IHY]; [apply H2|].
  destruct (le_lt_dec x y) as [L|L]; [apply H3; [exact L|apply IHX]|apply H4; [exact L|exact IHY]].
Qed.

Lemma mrg_le : forall x X y Y, x <= y -> mrg (x :: X) (y :: Y) = x :: mrg X (y :: Y).
Proof. intros. rewrite mrg_cons. apply Nat.leb_le in H. rewrite H. reflexivity. Qed.

Lemma mrg_gt : forall x X y Y, y < x -> mrg (x :: X) (y :: Y) = y :: mrg (x :: X) Y.
Proof. intros. rewrite mrg_cons. apply Nat.leb_gt in H. rewrite H. reflexivity. Qed.

Lemma mrg_perm : forall X Y, Permutation (mrg X Y) (X ++ Y).
Proof.
  apply (mrg_ind (fun X Y => Permutation (mrg X Y) (X ++ Y))).
  - intros Y; apply Permutation_refl.
  - intros X; rewrite mrg_nil_r, app_nil_r; apply Permutation_refl.
  - intros x X y Y L IH. rewrite mrg_le by exact L. simpl. apply perm_skip. exact IH.
  - intros x X y Y L IH. rewrite mrg_gt by exact L.
    eapply Permutation_trans; [apply perm_skip; exact IH|].
    apply (Permutation_middle (x :: X) Y y).
Qed.

Lemma mrg_length : forall X Y, length (mrg X Y) = length X + length Y.
Proof. intros. rewrite (Permutation_length (mrg_perm X Y)). apply app_length. Qed.

Lemma mrg_rising : forall X Y, rising X -> rising Y -> rising (mrg X Y).
Proof.
  apply (mrg_ind (fun X Y => rising X -> rising Y -> rising (mrg X Y))).
  - intros Y _ H; exact H.
  - intros X H _; rewrite mrg_nil_r; exact H.
  - intros x X y Y L IH HX HY. rewrite mrg_le by exact L.
    inversion HX as [|? ? HX' HaX]; subst. constructor; [apply IH; assumption|].
    apply (Permutation_Forall (Permutation_sym (mrg_perm X (y :: Y)))).
    apply Forall_app; split; [exact HaX|].
    inversion HY as [|? ? _ HaY]; subst. constructor; [exact L|].
    eapply Forall_impl; [|exact HaY]. intros; simpl in *; lia.
  - intros x X y Y L IH HX HY. rewrite mrg_gt by exact L.
    inversion HY as [|? ? HY' HaY]; subst. constructor; [apply IH; assumption|].
    apply (Permutation_Forall (Permutation_sym (mrg_perm (x :: X) Y))).
    apply Forall_app; split; [|exact HaY].
    inversion HX as [|? ? _ HaX]; subst. constructor; [lia|].
    eapply Forall_impl; [|exact HaX]. intros; simpl in *; lia.
Qed.

(* Any m prices off the front of one list and r off the front of the other cost at least the
   m + r cheapest of the two lists together. *)
Lemma mrg_cheapest : forall X Y, rising X -> rising Y ->
  forall m r, m <= length X -> r <= length Y ->
  psum (mrg X Y) (m + r) <= psum X m + psum Y r.
Proof.
  apply (mrg_ind (fun X Y => rising X -> rising Y -> forall m r, m <= length X -> r <= length Y ->
    psum (mrg X Y) (m + r) <= psum X m + psum Y r)).
  - intros Y _ _ m r Hm _. simpl in Hm. replace m with 0 by lia. simpl. lia.
  - intros X _ _ m r _ Hr. simpl in Hr. replace r with 0 by lia.
    rewrite mrg_nil_r, Nat.add_0_r, psum_zero. lia.
  - intros x X y Y L IH HX HY m r Hm Hr. rewrite mrg_le by exact L.
    pose proof (rising_tail _ _ HX) as HX'.
    destruct m as [|m].
    + destruct r as [|r]; [rewrite !psum_zero; lia|].
      change (0 + S r) with (S r). rewrite psum_cons, psum_zero.
      assert (Hr' : r <= length (y :: Y)) by lia.
      specialize (IH HX' HY 0 r (Nat.le_0_l _) Hr').
      change (0 + r) with r in IH. rewrite psum_zero in IH.
      assert (Hr'' : r < length (y :: Y)) by lia.
      rewrite (psum_step (y :: Y) r Hr'').
      pose proof (rising_head_le y Y r HY Hr''). lia.
    + change (S m + r) with (S (m + r)). rewrite !psum_cons.
      assert (Hm' : m <= length X) by (simpl in Hm; lia).
      specialize (IH HX' HY m r Hm' Hr). lia.
  - intros x X y Y L IH HX HY m r Hm Hr. rewrite mrg_gt by exact L.
    pose proof (rising_tail _ _ HY) as HY'.
    destruct r as [|r].
    + destruct m as [|m]; [rewrite !psum_zero; lia|].
      rewrite Nat.add_0_r, psum_cons, psum_zero.
      assert (Hm' : m <= length (x :: X)) by lia.
      specialize (IH HX HY' m 0 Hm' (Nat.le_0_l _)). rewrite Nat.add_0_r, psum_zero in IH.
      assert (Hm'' : m < length (x :: X)) by lia.
      rewrite (psum_step (x :: X) m Hm'').
      pose proof (rising_head_le x X m HX Hm''). lia.
    + replace (m + S r) with (S (m + r)) by lia. rewrite !psum_cons.
      assert (Hr' : r <= length Y) by (simpl in Hr; lia).
      specialize (IH HX HY' m r Hm Hr'). lia.
Qed.

(* The n cheapest of the two lists together are some prices off the front of each. *)
Lemma mrg_split : forall X Y n, n <= length X + length Y ->
  exists i j, i + j = n /\ i <= length X /\ j <= length Y /\
    psum (mrg X Y) n = psum X i + psum Y j.
Proof.
  apply (mrg_ind (fun X Y => forall n, n <= length X + length Y ->
    exists i j, i + j = n /\ i <= length X /\ j <= length Y /\
      psum (mrg X Y) n = psum X i + psum Y j)).
  - intros Y n Hn. exists 0, n. simpl in *. repeat split; lia.
  - intros X n Hn. exists n, 0. rewrite mrg_nil_r, psum_zero. simpl in *. repeat split; lia.
  - intros x X y Y L IH n Hn. rewrite mrg_le by exact L.
    destruct n as [|n]; [exists 0, 0; rewrite !psum_zero; repeat split; simpl; lia|].
    destruct (IH n ltac:(simpl in *; lia)) as (i & j & E & Hi & Hj & Hs).
    exists (S i), j. rewrite !psum_cons, Hs. repeat split; simpl in *; lia.
  - intros x X y Y L IH n Hn. rewrite mrg_gt by exact L.
    destruct n as [|n]; [exists 0, 0; rewrite !psum_zero; repeat split; simpl; lia|].
    destruct (IH n ltac:(simpl in *; lia)) as (i & j & E & Hi & Hj & Hs).
    exists i, (S j). rewrite !psum_cons, Hs. repeat split; simpl in *; lia.
Qed.

(* A list that starts with the cheapest price of all keeps its head. *)
Lemma mrg_head : forall x X Y, (forall y, In y Y -> x <= y) -> mrg (x :: X) Y = x :: mrg X Y.
Proof.
  intros x X [|y Y] H; [rewrite !mrg_nil_r; reflexivity|].
  apply mrg_le. apply H; left; reflexivity.
Qed.

(* Term-by-term sums of two lists, as far as the shorter one goes. *)
Fixpoint zipadd (c A : list nat) : list nat :=
  match c, A with
  | x :: c', a :: A' => (x + a) :: zipadd c' A'
  | _, _ => []
  end.

Lemma zipadd_snoc : forall c A2 a Ak x, length A2 = length c ->
  zipadd (c ++ [x]) (A2 ++ a :: Ak) = zipadd c (A2 ++ a :: Ak) ++ [x + a].
Proof.
  induction c as [|y c IH]; intros [|b A2] a Ak x H; simpl in *; try discriminate; [reflexivity|].
  f_equal. apply IH. lia.
Qed.

Lemma zipadd_full : forall c A x, length A <= length c -> zipadd (c ++ [x]) A = zipadd c A.
Proof.
  induction c as [|y c IH]; intros [|a A] x H; simpl in *; try lia; try reflexivity.
  f_equal. apply IH. lia.
Qed.

Lemma zipadd_length : forall c A, length (zipadd c A) = Nat.min (length c) (length A).
Proof.
  induction c as [|y c IH]; intros [|a A]; simpl; try reflexivity. rewrite IH; reflexivity.
Qed.

Lemma zipadd_all : forall x a c A, Forall (le x) c -> Forall (le a) A -> Forall (le (x + a)) (zipadd c A).
Proof.
  intros x a; induction c as [|y c IH]; intros [|b A] Hc HA'; simpl; try constructor.
  - inversion Hc; inversion HA'; subst; lia.
  - inversion Hc; inversion HA'; subst. apply IH; assumption.
Qed.

Lemma zipadd_rising : forall c A, rising c -> rising A -> rising (zipadd c A).
Proof.
  induction c as [|y c IH]; intros [|b A] Hc HA'; simpl; try constructor.
  - apply IH; [exact (rising_tail _ _ Hc)|exact (rising_tail _ _ HA')].
  - inversion Hc; inversion HA'; subst. apply zipadd_all; assumption.
Qed.

Lemma zipadd_psum : forall c A m, m <= length c -> m <= length A ->
  psum (zipadd c A) m = psum c m + psum A m.
Proof.
  induction c as [|y c IH]; intros [|b A] m Hc HA'; simpl in *;
    try (replace m with 0 by lia; rewrite !psum_zero; reflexivity).
  destruct m as [|m]; [rewrite !psum_zero; reflexivity|].
  rewrite !psum_cons, IH by lia. lia.
Qed.

Lemma rising_head_in : forall x l y, rising (x :: l) -> In y l -> x <= y.
Proof.
  intros x l y H Hy. inversion H as [|? ? _ Hall]; subst.
  rewrite Forall_forall in Hall. exact (Hall y Hy).
Qed.

(* The cheaper of the next unused price and the next waiting sum; a tie goes to the sum. *)
Definition pick (As Q : list nat) : option (nat * list nat * list nat) :=
  match As, Q with
  | [], [] => None
  | x :: As', [] => Some (x, As', [])
  | [], q :: Q' => Some (q, [], Q')
  | x :: As', q :: Q' => if x <? q then Some (x, As', Q) else Some (q, As, Q')
  end.

Lemma pick_some : forall As Q x As' Q', rising As -> rising Q -> pick As Q = Some (x, As', Q') ->
  ((As = x :: As' /\ Q' = Q) \/ (Q = x :: Q' /\ As' = As)) /\
  (forall y, In y As' -> x <= y) /\ (forall y, In y Q' -> x <= y).
Proof.
  intros [|a As] [|q Q] x As' Q' HAs HQ Hp; simpl in Hp; try discriminate.
  - injection Hp as <- <- <-. split; [right; split; reflexivity|].
    split; [intros y []|]. intros y Hy; exact (rising_head_in _ _ _ HQ Hy).
  - injection Hp as <- <- <-. split; [left; split; reflexivity|].
    split; [|intros y []]. intros y Hy; exact (rising_head_in _ _ _ HAs Hy).
  - destruct (a <? q) eqn:E; injection Hp as <- <- <-.
    + apply Nat.ltb_lt in E. split; [left; split; reflexivity|]. split.
      * intros y Hy; exact (rising_head_in _ _ _ HAs Hy).
      * intros y [<- | Hy]; [lia|]. pose proof (rising_head_in _ _ _ HQ Hy). lia.
    + apply Nat.ltb_ge in E. split; [right; split; reflexivity|]. split.
      * intros y [<- | Hy]; [lia|]. pose proof (rising_head_in _ _ _ HAs Hy). lia.
      * intros y Hy; exact (rising_head_in _ _ _ HQ Hy).
Qed.

Lemma pick_length : forall As Q x As' Q', pick As Q = Some (x, As', Q') ->
  length As' + length Q' + 1 = length As + length Q.
Proof.
  intros [|a As] [|q Q] x As' Q' Hp; simpl in Hp; try discriminate.
  - injection Hp as <- <- <-. simpl; lia.
  - injection Hp as <- <- <-. simpl; lia.
  - destruct (a <? q); injection Hp as <- <- <-; simpl; lia.
Qed.

Lemma pick_none : forall As Q, pick As Q = None -> As = [] /\ Q = [].
Proof.
  intros [|a As] [|q Q] Hp; simpl in Hp; try discriminate; [split; reflexivity|].
  destruct (a <? q); discriminate.
Qed.

(* Build the next list from the list A before it: As are the prices of A still unused, Ak the
   prices of A still to be added to an output, Q the sums waiting, out the list so far. *)
Fixpoint grow_aux (fuel : nat) (As Ak Q out : list nat) : list nat :=
  match fuel with
  | 0 => out
  | S f =>
      match pick As Q with
      | None => out
      | Some (x, As', Q') =>
          match Ak with
          | [] => grow_aux f As' [] Q' (out ++ [x])
          | a :: Ak' => grow_aux f As' Ak' (Q' ++ [x + a]) (out ++ [x])
          end
      end
  end.

Definition grow (A : list nat) : list nat := grow_aux (2 * length A) A A [] [].

Section Grow.
Variable A : list nat.
Hypothesis HA : rising A.

Definition ginv (As Ak Q out : list nat) : Prop :=
  exists A1 A2 B1,
    A = A1 ++ As /\ A = A2 ++ Ak /\ zipadd out A = B1 ++ Q /\
    Permutation out (A1 ++ B1) /\ rising out /\
    (forall z y, In z out -> In y (As ++ Q) -> z <= y) /\
    (length A2 = length out \/ (Ak = [] /\ length A <= length out)).

Lemma ginv_step : forall As Ak Q out x As' Q',
  ginv As Ak Q out -> pick As Q = Some (x, As', Q') ->
  match Ak with
  | [] => ginv As' [] Q' (out ++ [x])
  | a :: Ak' => ginv As' Ak' (Q' ++ [x + a]) (out ++ [x])
  end.
Proof.
  intros As Ak Q out x As' Q' (A1 & A2 & B1 & EA1 & EA2 & EB & HP & Hr & Hle & Hlen) Hpick.
  assert (HrAs : rising As) by (apply (rising_app_r A1); rewrite <- EA1; exact HA).
  assert (HrQ : rising Q).
  { apply (rising_app_r B1). rewrite <- EB. apply zipadd_rising; assumption. }
  destruct (pick_some _ _ _ _ _ HrAs HrQ Hpick) as (Hsrc & HbA & HbQ).
  assert (Hx : forall z, In z out -> z <= x).
  { intros z Hz. apply (Hle z x Hz). apply in_or_app.
    destruct Hsrc as [[E _] | [E _]]; rewrite E; [left|right]; left; reflexivity. }
  assert (Hr' : rising (out ++ [x])) by (apply rising_snoc; assumption).
  assert (HJ : forall Qn, (forall y, In y Qn -> x <= y) ->
            forall z y, In z (out ++ [x]) -> In y (As' ++ Qn) -> z <= y).
  { intros Qn HQn z y Hz Hy.
    assert (x <= y) by (apply in_app_or in Hy; destruct Hy as [Hy|Hy]; [exact (HbA y Hy)|exact (HQn y Hy)]).
    apply in_app_or in Hz. destruct Hz as [Hz | [<- | []]]; [pose proof (Hx z Hz)|]; lia. }
  assert (HPA : forall L, Permutation out (A1 ++ L) -> Permutation (out ++ [x]) ((A1 ++ [x]) ++ L)).
  { intros L HL. rewrite <- app_assoc. simpl.
    eapply Permutation_trans; [apply Permutation_app_tail; exact HL|].
    rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_sym, Permutation_cons_append. }
  assert (HPB : Permutation (out ++ [x]) (A1 ++ B1 ++ [x])).
  { rewrite app_assoc. apply Permutation_app_tail. exact HP. }
  destruct Ak as [|a Ak'].
  - assert (HlenA : length A <= length out).
    { destruct Hlen as [E | [_ E]]; [|exact E]. rewrite EA2, app_nil_r. lia. }
    assert (EZ : zipadd (out ++ [x]) A = B1 ++ Q) by (rewrite zipadd_full by exact HlenA; exact EB).
    assert (Hlen' : length A2 = length (out ++ [x]) \/ ([] = @nil nat /\ length A <= length (out ++ [x]))).
    { right; split; [reflexivity|]. rewrite app_length; simpl; lia. }
    destruct Hsrc as [[EAs EQ] | [EQ EAs]]; subst.
    + exists (A1 ++ [x]), A2, B1.
      split; [rewrite <- app_assoc; exact EA1|]. split; [exact EA2|]. split; [exact EZ|].
      split; [apply HPA; exact HP|]. split; [exact Hr'|].
      split; [apply HJ; exact HbQ|exact Hlen'].
    + exists A1, A2, (B1 ++ [x]).
      split; [exact EA1|]. split; [exact EA2|].
      split; [rewrite EZ, <- app_assoc; reflexivity|].
      split; [exact HPB|]. split; [exact Hr'|].
      split; [apply HJ; exact HbQ|exact Hlen'].
  - assert (HlenA : length A2 = length out) by (destruct Hlen as [E | [E _]]; [exact E|discriminate]).
    assert (EZ : zipadd (out ++ [x]) A = (B1 ++ Q) ++ [x + a]).
    { rewrite EA2. rewrite zipadd_snoc by exact HlenA. rewrite <- EA2, EB. reflexivity. }
    assert (EA2' : A = (A2 ++ [a]) ++ Ak') by (rewrite <- app_assoc; exact EA2).
    assert (Hlen' : length (A2 ++ [a]) = length (out ++ [x]) \/
                    (Ak' = [] /\ length A <= length (out ++ [x]))).
    { left. rewrite !app_length; simpl; lia. }
    assert (HQn : forall y, In y (Q' ++ [x + a]) -> x <= y).
    { intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | [<- | []]]; [exact (HbQ y Hy)|lia]. }
    destruct Hsrc as [[EAs EQ] | [EQ EAs]]; subst.
    + exists (A1 ++ [x]), (A2 ++ [a]), B1.
      split; [rewrite <- app_assoc; exact EA1|]. split; [exact EA2'|].
      split; [rewrite EZ, <- app_assoc; reflexivity|].
      split; [apply HPA; exact HP|]. split; [exact Hr'|].
      split; [apply HJ; exact HQn|exact Hlen'].
    + exists A1, (A2 ++ [a]), (B1 ++ [x]).
      split; [exact EA1|]. split; [exact EA2'|].
      split; [rewrite EZ, <- !app_assoc; reflexivity|].
      split; [exact HPB|]. split; [exact Hr'|].
      split; [apply HJ; exact HQn|exact Hlen'].
Qed.

Lemma grow_aux_spec : forall fuel As Ak Q out,
  ginv As Ak Q out -> fuel = length As + length Q + length Ak ->
  rising (grow_aux fuel As Ak Q out) /\
  Permutation (grow_aux fuel As Ak Q out) (A ++ zipadd (grow_aux fuel As Ak Q out) A).
Proof.
  induction fuel as [|f IH]; intros As Ak Q out Hinv Hf.
  - destruct As; [|simpl in Hf; lia]. destruct Q; [|simpl in Hf; lia].
    destruct Hinv as (A1 & A2 & B1 & EA1 & _ & EB & HP & Hr & _ & _).
    rewrite app_nil_r in EA1, EB. subst A1. simpl. rewrite EB. split; assumption.
  - simpl. destruct (pick As Q) as [[[x As'] Q']|] eqn:Ep.
    + pose proof (ginv_step _ _ _ _ _ _ _ Hinv Ep) as Hs.
      pose proof (pick_length _ _ _ _ _ Ep) as Hl.
      destruct Ak as [|a Ak'].
      * apply IH; [exact Hs|]. simpl in *; lia.
      * apply IH; [exact Hs|]. rewrite app_length. simpl in *; lia.
    + exfalso. destruct (pick_none _ _ Ep) as [-> ->].
      destruct Hinv as (A1 & A2 & B1 & EA1 & EA2 & _ & HP & _ & _ & Hlen).
      rewrite app_nil_r in EA1. subst A1.
      pose proof (Permutation_length HP) as HL. rewrite app_length in HL.
      pose proof (f_equal (@length nat) EA2) as HL2. rewrite app_length in HL2.
      simpl in Hf. destruct Hlen as [E | [E _]]; [lia|]. subst Ak. simpl in Hf. lia.
Qed.

Lemma grow_spec : rising (grow A) /\ Permutation (grow A) (A ++ zipadd (grow A) A).
Proof.
  apply grow_aux_spec; [|simpl; lia].
  exists [], [], [].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply perm_nil|]. split; [constructor|].
  split; [intros z y []|left; reflexivity].
Qed.

End Grow.

(* What the built list looks like when the list before it starts 1 and goes on with prices of 2 or more. *)
Lemma grow_shape : forall A', Forall (le 2) A' -> rising (1 :: A') ->
  exists r, grow (1 :: A') = 1 :: r /\ Forall (le 2) r /\ rising (1 :: r) /\
    length (1 :: r) = 2 * length (1 :: A') /\
    1 :: r = mrg (zipadd (1 :: r) (1 :: A')) (1 :: A') /\
    r = 2 :: mrg (zipadd r A') A'.
Proof.
  intros A' HA2 HA.
  destruct (grow_spec (1 :: A') HA) as [Hr HP].
  destruct (grow (1 :: A')) as [|h r] eqn:E.
  { exfalso. apply Permutation_nil in HP. discriminate. }
  assert (H1in : In 1 (h :: r)).
  { apply (Permutation_in _ (Permutation_sym HP)). left; reflexivity. }
  assert (Hh1 : h <= 1).
  { destruct H1in as [<- | Hin]; [lia|]. exact (rising_head_in _ _ _ Hr Hin). }
  assert (Hz : Forall (le 2) (zipadd r A')).
  { apply (zipadd_all 0 2); [|exact HA2]. apply Forall_forall; intros; lia. }
  assert (Hh2 : 1 <= h).
  { assert (Hin : In h ((1 :: A') ++ zipadd (h :: r) (1 :: A'))).
    { apply (Permutation_in _ HP). left; reflexivity. }
    simpl in Hin. rewrite Forall_forall in HA2, Hz.
    destruct Hin as [Hin | Hin]; [lia|]. apply in_app_or in Hin.
    destruct Hin as [Hin | [Hin | Hin]]; [pose proof (HA2 _ Hin)|lia|pose proof (Hz _ Hin)]; lia. }
  assert (h = 1) by lia. subst h.
  exists r. split; [reflexivity|].
  assert (HP' : Permutation r (A' ++ 2 :: zipadd r A')).
  { simpl in HP. exact (Permutation_cons_inv HP). }
  assert (Hr2 : Forall (le 2) r).
  { apply (Permutation_Forall (Permutation_sym HP')). apply Forall_app; split; [exact HA2|].
    constructor; [lia|exact Hz]. }
  split; [exact Hr2|]. split; [exact Hr|].
  assert (Hlen : length (1 :: r) = 2 * length (1 :: A')).
  { pose proof (Permutation_length HP) as HL. rewrite app_length, zipadd_length in HL.
    destruct (Nat.min_spec (length (1 :: r)) (length (1 :: A'))) as [[L1 L2] | [L1 L2]];
      rewrite L2 in HL; lia. }
  split; [exact Hlen|].
  assert (Heq : 1 :: r = mrg (zipadd (1 :: r) (1 :: A')) (1 :: A')).
  { apply rising_unique; [exact Hr| |].
    - apply mrg_rising; [apply zipadd_rising; assumption|exact HA].
    - eapply Permutation_trans; [exact HP|].
      eapply Permutation_trans; [apply Permutation_app_comm|apply Permutation_sym, mrg_perm]. }
  split; [exact Heq|].
  simpl zipadd in Heq. change (1 + 1) with 2 in Heq.
  rewrite mrg_gt in Heq by lia.
  rewrite mrg_head in Heq.
  - injection Heq as Heq. exact Heq.
  - intros y Hy. rewrite Forall_forall in HA2. exact (HA2 y Hy).
Qed.

(* The price list for leaving one penny alone with s pennies. *)
Fixpoint prices (s : nat) : list nat :=
  match s with
  | 0 => []
  | S p => match p with 0 => [1] | S _ => grow (prices p) end
  end.

Lemma prices_well : forall p, exists r, prices (S p) = 1 :: r /\ Forall (le 2) r /\ rising (1 :: r).
Proof.
  induction p as [|p IH].
  - exists []. split; [reflexivity|]. split; constructor; constructor.
  - destruct IH as (A' & EA & HA2 & HA).
    change (prices (S (S p))) with (grow (prices (S p))). rewrite EA.
    destruct (grow_shape A' HA2 HA) as (r & E & Hr2 & Hr & _).
    exists r. split; [exact E|]. split; assumption.
Qed.

Lemma prices_rising : forall s, rising (prices s).
Proof.
  intros [|p]; [constructor|].
  destruct (prices_well p) as (r & E & _ & Hr). rewrite E. exact Hr.
Qed.

Lemma prices_length : forall p, length (prices (S p)) = 2 ^ p.
Proof.
  induction p as [|p IH]; [reflexivity|].
  destruct (prices_well p) as (A' & EA & HA2 & HA).
  change (prices (S (S p))) with (grow (prices (S p))). rewrite EA in *.
  destruct (grow_shape A' HA2 HA) as (r & E & _ & _ & Hlen & _).
  rewrite E, Hlen, IH. simpl. lia.
Qed.

Lemma psum_one : forall r n, 1 <= n -> psum (1 :: r) n = 1 + psum r (n - 1).
Proof. intros r [|n] H; [lia|]. rewrite psum_cons. replace (S n - 1) with n by lia. reflexivity. Qed.

(* Knill's lemma, the floor: leaving one penny alone on square n costs at least the first n prices. *)
Theorem one_penny_alone_pays_the_prices : forall n s t, cost n s t ->
  n <= length (prices s) /\ psum (prices s) n <= t.
Proof.
  intros n s t H; induction H as [p | m g p t1 t2 t3 H1 IH1 H2 IH2 H3 IH3].
  - destruct (prices_well p) as (r & E & _ & _). rewrite E. simpl. rewrite psum_cons, psum_zero. lia.
  - destruct IH1 as [L1 S1]. destruct IH2 as [L2 S2]. destruct IH3 as [L3 S3].
    destruct (prices_well p) as (A' & EA & HA2 & HA).
    change (prices (S (S p))) with (grow (prices (S p))) in *. rewrite EA in *.
    destruct (grow_shape A' HA2 HA) as (r & E & Hr2 & Hr & Hlen & Heq & _).
    rewrite E in *. split; [lia|].
    assert (HB : length (zipadd (1 :: r) (1 :: A')) = length (1 :: A')).
    { rewrite zipadd_length. apply Nat.min_r. lia. }
    pose proof (mrg_cheapest (zipadd (1 :: r) (1 :: A')) (1 :: A')
                  (zipadd_rising _ _ Hr HA) HA m g ltac:(lia) L3) as Hc.
    rewrite <- Heq in Hc. rewrite zipadd_psum in Hc by assumption. lia.
Qed.

(* Knill's lemma, the recipe: the first n prices are enough. *)
Theorem the_prices_leave_one_penny_alone : forall p n, 1 <= n <= length (prices (S p)) ->
  cost n (S p) (psum (prices (S p)) n).
Proof.
  induction p as [|p IHp].
  - intros n Hn. simpl in Hn. replace n with 1 by lia. apply (cost_one 0).
  - destruct (prices_well p) as (A' & EA & HA2 & HA).
    change (prices (S (S p))) with (grow (prices (S p))). rewrite EA in *.
    destruct (grow_shape A' HA2 HA) as (r & E & Hr2 & Hr & Hlen & Heq & Hr').
    rewrite E. clear E.
    intros n; induction n as [n IHn] using lt_wf_ind; intros Hn.
    destruct n as [|[|n']]; [lia| |].
    + rewrite psum_cons, psum_zero. apply (cost_one (S p)).
    + assert (Hn' : n' <= length (zipadd r A') + length A').
      { rewrite Hr' in Hn. simpl in Hn. rewrite mrg_length in Hn. lia. }
      destruct (mrg_split (zipadd r A') A' n' Hn') as (j & i & Eij & Hj & Hi & Hs).
      assert (Hjr : j <= length r /\ j <= length A').
      { rewrite zipadd_length in Hj. split; lia. }
      assert (Hsum : psum (1 :: r) (S (S n')) =
                     psum (1 :: r) (S j) + psum (1 :: A') (S j) + psum (1 :: A') (S i)).
      { rewrite (psum_cons 1 r (S n')). rewrite Hr' at 1. rewrite psum_cons, Hs.
        rewrite zipadd_psum by lia. rewrite !psum_cons. lia. }
      rewrite Hsum. replace (S (S n')) with (S j + S i) by lia.
      apply cost_split.
      * apply IHn; [lia|]. simpl. simpl in Hn. lia.
      * apply IHp. simpl. lia.
      * apply IHp. simpl. lia.
Qed.

(* The list for a run that only has to hold its square: the lists for p, p - 1, ..., 1 pennies. *)
Fixpoint hprices (p : nat) : list nat :=
  match p with
  | 0 => []
  | S q => mrg (prices (S q)) (hprices q)
  end.

(* A list with its first price raised by one: the tick the lift takes. *)
Definition raised (l : list nat) : list nat :=
  match l with
  | [] => []
  | x :: r => S x :: r
  end.

(* One penny left alone with M marks: the list for p pennies and M raised copies of the list before. *)
Fixpoint kprices (p M : nat) : list nat :=
  match M with
  | 0 => prices p
  | S M' => mrg (kprices p M') (raised (prices (pred p)))
  end.

(* The whole price list for p pennies and M marks. *)
Definition tprices (p M : nat) : list nat := mrg (kprices p M) (hprices (pred p)).

Lemma hprices_S : forall p, hprices (S p) = mrg (prices (S p)) (hprices p).
Proof. reflexivity. Qed.

Lemma kprices_S : forall p M, kprices (S p) (S M) = mrg (kprices (S p) M) (raised (prices p)).
Proof. reflexivity. Qed.

Lemma kprices_any : forall p M, kprices p (S M) = mrg (kprices p M) (raised (prices (pred p))).
Proof. reflexivity. Qed.

Lemma tprices_S : forall p M, tprices (S p) M = mrg (kprices (S p) M) (hprices p).
Proof. reflexivity. Qed.

Arguments prices : simpl never.
Arguments hprices : simpl never.
Arguments kprices : simpl never.
Arguments tprices : simpl never.
Arguments mrg : simpl never.

Lemma hprices_rising : forall p, rising (hprices p).
Proof.
  induction p as [|p IH]; [constructor|]. rewrite hprices_S.
  apply mrg_rising; [apply prices_rising|exact IH].
Qed.

Lemma prices_pos : forall s y, In y (prices s) -> 1 <= y.
Proof.
  intros [|p] y Hy; [destruct Hy|].
  destruct (prices_well p) as (r & E & Hr2 & _). rewrite E in Hy.
  rewrite Forall_forall in Hr2. destruct Hy as [<- | Hy]; [lia|]. pose proof (Hr2 y Hy). lia.
Qed.

Lemma hprices_pos : forall p y, In y (hprices p) -> 1 <= y.
Proof.
  induction p as [|p IH]; intros y Hy; [destruct Hy|]. rewrite hprices_S in Hy.
  apply (Permutation_in _ (mrg_perm _ _)) in Hy. apply in_app_or in Hy.
  destruct Hy as [Hy | Hy]; [exact (prices_pos _ _ Hy)|exact (IH _ Hy)].
Qed.

Lemma raised_shape : forall s, rising (raised (prices s)) /\
  (forall y, In y (raised (prices s)) -> 2 <= y) /\
  length (raised (prices s)) = length (prices s) /\
  (forall g, 1 <= g -> g <= length (prices s) ->
     psum (raised (prices s)) g = psum (prices s) g + 1).
Proof.
  intros [|p].
  - simpl. split; [constructor|]. split; [intros y []|]. split; [reflexivity|]. intros; lia.
  - destruct (prices_well p) as (r & E & Hr2 & Hr). rewrite E. simpl raised.
    split; [|split; [|split]].
    + constructor; [exact (rising_tail _ _ Hr)|exact Hr2].
    + rewrite Forall_forall in Hr2. intros y [<- | Hy]; [lia|exact (Hr2 y Hy)].
    + reflexivity.
    + intros [|g] Hg _; [lia|]. rewrite !psum_cons. lia.
Qed.

Lemma kprices_rising : forall p M, rising (kprices p M).
Proof.
  intros p M; induction M as [|M IH]; [apply prices_rising|]. rewrite kprices_any.
  apply mrg_rising; [exact IH|]. apply raised_shape.
Qed.

Lemma kprices_head : forall p M, exists k, kprices (S p) M = 1 :: k.
Proof.
  intros p M; induction M as [|M [k IH]].
  - destruct (prices_well p) as (r & E & _). exists r. exact E.
  - rewrite kprices_S, IH. exists (mrg k (raised (prices p))).
    apply mrg_head. intros y Hy.
    destruct (raised_shape p) as (_ & H2 & _). pose proof (H2 y Hy). lia.
Qed.

(* More marks never make a prefix dearer. *)
Lemma kprices_more : forall p d M a, a <= length (kprices p M) ->
  a <= length (kprices p (d + M)) /\ psum (kprices p (d + M)) a <= psum (kprices p M) a.
Proof.
  intros p d; induction d as [|d IH]; intros M a Ha; [simpl; lia|].
  destruct (IH M a Ha) as [L Sx]. change (S d + M) with (S (d + M)). rewrite kprices_any.
  split; [rewrite mrg_length; lia|].
  pose proof (mrg_cheapest (kprices p (d + M)) (raised (prices (pred p)))
                (kprices_rising _ _) (proj1 (raised_shape _)) a 0 L (Nat.le_0_l _)) as Hc.
  rewrite Nat.add_0_r, psum_zero in Hc. lia.
Qed.

Lemma hold_pays_the_prices : forall n p t, hold n p t ->
  n <= length (hprices p) /\ psum (hprices p) n <= t.
Proof.
  intros n p t H; induction H as [p | m r p t1 t2 Hc Hh [L Sx]].
  - split; [lia|]. rewrite psum_zero; lia.
  - destruct (one_penny_alone_pays_the_prices _ _ _ Hc) as [L1 S1].
    rewrite hprices_S. split; [rewrite mrg_length; lia|].
    pose proof (mrg_cheapest _ _ (prices_rising (S p)) (hprices_rising p) m r L1 L). lia.
Qed.

Lemma one_penny_alone_with_marks_pays_the_prices : forall a p M t, kcost a p M t ->
  a <= length (kprices p M) /\ psum (kprices p M) a <= t.
Proof.
  intros a p M t H; induction H as [a p t Hc | a g p M t1 t2 Hk [L Sx] Hc].
  - exact (one_penny_alone_pays_the_prices _ _ _ Hc).
  - destruct (one_penny_alone_pays_the_prices _ _ _ Hc) as [L2 S2].
    destruct (cost_pos _ _ _ Hc) as (Hg & _).
    destruct (raised_shape p) as (HrR & _ & HlR & HsR).
    rewrite kprices_S. split; [rewrite mrg_length; lia|].
    assert (Lg : g <= length (raised (prices p))) by lia.
    pose proof (mrg_cheapest _ _ (kprices_rising (S p) M) HrR a g L Lg) as Hm.
    rewrite (HsR g Hg L2) in Hm. lia.
Qed.

Lemma a_run_pays_the_prices : forall n p M' t M, hcost n p M' t -> M' <= M ->
  n <= length (tprices p M) /\ psum (tprices p M) n <= t.
Proof.
  intros n p M' t M H HM; destruct H as [a r p M' t1 t2 Hk Hh].
  destruct (one_penny_alone_with_marks_pays_the_prices _ _ _ _ Hk) as [L1 S1].
  destruct (hold_pays_the_prices _ _ _ Hh) as [L2 S2].
  destruct (kprices_more (S p) (M - M') M' a L1) as [L3 S3].
  replace (M - M' + M') with M in * by lia.
  rewrite tprices_S. split; [rewrite mrg_length; lia|].
  pose proof (mrg_cheapest _ _ (kprices_rising (S p) M) (hprices_rising p) a r L3 L2). lia.
Qed.

Lemma the_prices_hold_a_square : forall p n, n <= length (hprices p) ->
  hold n p (psum (hprices p) n).
Proof.
  induction p as [|p IH]; intros n Hn.
  - simpl in Hn. replace n with 0 by lia. apply hold_zero.
  - destruct n as [|n]; [rewrite psum_zero; apply hold_zero|].
    destruct (prices_well p) as (r & E & _ & _).
    rewrite hprices_S in *. rewrite E in *.
    rewrite mrg_head in * by (intros y Hy; exact (hprices_pos _ _ Hy)).
    simpl length in Hn. rewrite mrg_length in Hn.
    destruct (mrg_split r (hprices p) n ltac:(lia)) as (i & j & Eij & Hi & Hj & Hs).
    rewrite psum_cons, Hs.
    replace (1 + (psum r i + psum (hprices p) j)) with (psum (1 :: r) (S i) + psum (hprices p) j)
      by (rewrite psum_cons; lia).
    replace (S n) with (S i + j) by lia.
    apply hold_split; [|apply IH; exact Hj].
    rewrite <- E. apply the_prices_leave_one_penny_alone. rewrite E. simpl. lia.
Qed.

Lemma the_prices_leave_one_penny_alone_with_marks : forall p M a,
  1 <= a <= length (kprices (S p) M) ->
  exists M', M' <= M /\ kcost a (S p) M' (psum (kprices (S p) M) a).
Proof.
  intros p M; induction M as [|M IH]; intros a Ha.
  - exists 0. split; [lia|]. apply kcost_base. apply the_prices_leave_one_penny_alone. exact Ha.
  - destruct (kprices_head p M) as (k & Ek).
    destruct (raised_shape p) as (_ & H2 & HlR & HsR).
    rewrite kprices_S in *. rewrite Ek in *.
    rewrite mrg_head in * by (intros y Hy; pose proof (H2 y Hy); lia).
    destruct a as [|a]; [lia|].
    simpl length in Ha. rewrite mrg_length in Ha.
    destruct (mrg_split k (raised (prices p)) a ltac:(lia)) as (i & j & Eij & Hi & Hj & Hs).
    rewrite psum_cons, Hs.
    destruct (IH (S i) ltac:(simpl; lia)) as (M' & HM' & Hk).
    destruct j as [|j].
    + exists M'. split; [lia|]. rewrite psum_zero.
      replace (S a) with (S i) by lia.
      replace (1 + (psum k i + 0)) with (psum (1 :: k) (S i)) by (rewrite psum_cons; lia).
      exact Hk.
    + destruct p as [|p]; [simpl in Hj; lia|].
      exists (S M'). split; [lia|].
      rewrite (HsR (S j)) by lia.
      replace (1 + (psum k i + (psum (prices (S p)) (S j) + 1)))
        with (psum (1 :: k) (S i) + psum (prices (S p)) (S j) + 1) by (rewrite psum_cons; lia).
      replace (S a) with (S i + S j) by lia.
      apply kcost_lift; [exact Hk|].
      apply the_prices_leave_one_penny_alone. lia.
Qed.

Lemma the_prices_make_a_run : forall p M n, 1 <= n <= length (tprices (S p) M) ->
  exists M', M' <= M /\ hcost n (S p) M' (psum (tprices (S p) M) n).
Proof.
  intros p M n Hn. rewrite tprices_S in *.
  destruct (kprices_head p M) as (k & Ek). rewrite Ek in *.
  rewrite mrg_head in * by (intros y Hy; exact (hprices_pos _ _ Hy)).
  destruct n as [|n]; [lia|].
  simpl length in Hn. rewrite mrg_length in Hn.
  destruct (mrg_split k (hprices p) n ltac:(lia)) as (i & j & Eij & Hi & Hj & Hs).
  destruct (the_prices_leave_one_penny_alone_with_marks p M (S i)) as (M' & HM' & Hk).
  { rewrite Ek. simpl. lia. }
  exists M'. split; [exact HM'|].
  rewrite psum_cons, Hs. rewrite Ek in Hk.
  replace (1 + (psum k i + psum (hprices p) j)) with (psum (1 :: k) (S i) + psum (hprices p) j)
    by (rewrite psum_cons; lia).
  replace (S n) with (S i + j) by lia.
  apply hcost_split; [exact Hk|]. apply the_prices_hold_a_square. exact Hj.
Qed.

(* The time law as a price list: with S pennies and at most M marks, the fewest ticks that hold
   square n are the n cheapest prices on the list. *)
Theorem the_fewest_ticks_are_the_cheapest_prices : forall p M n,
  (forall ms M0 c', play (S p) [] ms M0 c' -> M0 <= M -> In n c' ->
     n <= length (tprices (S p) M) /\ psum (tprices (S p) M) n <= length ms) /\
  (1 <= n <= length (tprices (S p) M) ->
     exists ms M0 c', play (S p) [] ms M0 c' /\ M0 <= M /\ In n c' /\
       length ms = psum (tprices (S p) M) n).
Proof.
  intros p M n. destruct (time_space_merge_law (S p) M n) as [Hlow Hup]. split.
  - intros ms M0 c' Hplay HM Hin.
    destruct (Hlow ms M0 c' Hplay HM Hin) as (t & M' & Hh & HM' & Ht).
    destruct (a_run_pays_the_prices _ _ _ _ M Hh HM') as [L Sx]. split; [exact L|lia].
  - intros Hn. destruct (the_prices_make_a_run p M n Hn) as (M' & HM' & Hh).
    exact (Hup _ _ Hh HM').
Qed.

(* What the list is: the lists for S, S - 1, ..., 1 pennies and M raised copies of the list for
   S - 1, sorted together. *)
Fixpoint stack (s : nat) : list nat :=
  match s with
  | 0 => []
  | S q => prices (S q) ++ stack q
  end.

Lemma stack_S : forall q, stack (S q) = prices (S q) ++ stack q.
Proof. reflexivity. Qed.

Arguments stack : simpl never.

Lemma hprices_stack : forall p, Permutation (hprices p) (stack p).
Proof.
  induction p as [|p IH]; [apply Permutation_refl|].
  rewrite hprices_S, stack_S.
  eapply Permutation_trans; [apply mrg_perm|]. apply Permutation_app_head. exact IH.
Qed.

Lemma kprices_copies : forall p M,
  Permutation (kprices (S p) M) (prices (S p) ++ concat (repeat (raised (prices p)) M)).
Proof.
  intros p M; induction M as [|M IH].
  - simpl repeat. simpl concat. rewrite app_nil_r. apply Permutation_refl.
  - rewrite kprices_S. simpl repeat. simpl concat.
    eapply Permutation_trans; [apply mrg_perm|].
    eapply Permutation_trans; [apply Permutation_app_tail; exact IH|].
    rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
Qed.

Theorem the_price_list_is_the_lists_sorted_together : forall p M,
  rising (tprices (S p) M) /\
  Permutation (tprices (S p) M) (stack (S p) ++ concat (repeat (raised (prices p)) M)).
Proof.
  intros p M. rewrite tprices_S. split.
  - apply mrg_rising; [apply kprices_rising|apply hprices_rising].
  - eapply Permutation_trans; [apply mrg_perm|].
    eapply Permutation_trans;
      [apply Permutation_app; [apply kprices_copies|apply hprices_stack]|].
    rewrite stack_S, <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
Qed.

(* The rule that builds one list: the list before it, sorted together with the term-by-term sums
   of the new list and the list before it. *)
Theorem the_rule_that_builds_a_price_list : forall p,
  prices (S (S p)) = mrg (zipadd (prices (S (S p))) (prices (S p))) (prices (S p)) /\
  length (prices (S p)) = 2 ^ p.
Proof.
  intros p. split; [|apply prices_length].
  destruct (prices_well p) as (A' & EA & HA2 & HA).
  change (prices (S (S p))) with (grow (prices (S p))). rewrite EA.
  destruct (grow_shape A' HA2 HA) as (r & E & _ & _ & _ & Heq & _).
  rewrite E. exact Heq.
Qed.

Lemma stack_length : forall s, length (stack s) + 1 = 2 ^ s.
Proof.
  induction s as [|s IH]; [reflexivity|].
  rewrite stack_S, app_length, prices_length. simpl. lia.
Qed.

Lemma concat_repeat_length : forall (l : list nat) M, length (concat (repeat l M)) = M * length l.
Proof.
  intros l M; induction M as [|M IH]; [reflexivity|].
  simpl repeat. simpl concat. rewrite app_length, IH. lia.
Qed.

(* The first wall is the length of the list. *)
Theorem the_price_list_is_as_long_as_the_wall : forall p M,
  length (tprices (S (S p)) M) + 1 = 2 ^ (S (S p)) + M * 2 ^ p.
Proof.
  intros p M.
  rewrite (Permutation_length (proj2 (the_price_list_is_the_lists_sorted_together (S p) M))).
  rewrite app_length, concat_repeat_length.
  destruct (raised_shape (S p)) as (_ & _ & Hl & _). rewrite Hl, prices_length.
  pose proof (stack_length (S (S p))). lia.
Qed.

(* The second wall is the number of prices that are 1 or 2. *)
Definition cheap (l : list nat) : nat := length (filter (fun x => x <=? 2) l).

Lemma cheap_app : forall l l', cheap (l ++ l') = cheap l + cheap l'.
Proof. intros; unfold cheap; rewrite filter_app, app_length; reflexivity. Qed.

Lemma cheap_perm : forall l l', Permutation l l' -> cheap l = cheap l'.
Proof.
  intros l l' H; induction H as [|x l l' H IH|x y l|l l' l'' H1 IH1 H2 IH2]; unfold cheap in *; simpl.
  - reflexivity.
  - destruct (x <=? 2); simpl; lia.
  - destruct (x <=? 2); destruct (y <=? 2); reflexivity.
  - lia.
Qed.

Lemma cheap_none : forall l, Forall (le 3) l -> cheap l = 0.
Proof.
  intros l H; induction H as [|x l Hx H IH]; [reflexivity|].
  unfold cheap in *; simpl. destruct (x <=? 2) eqn:E; [apply Nat.leb_le in E; lia|exact IH].
Qed.

Lemma cheap_cons : forall x l, x <= 2 -> cheap (x :: l) = S (cheap l).
Proof. intros x l H; unfold cheap; simpl. apply Nat.leb_le in H. rewrite H. reflexivity. Qed.

Lemma prices_cheap : forall p, cheap (prices (S p)) = S p.
Proof.
  induction p as [|p IH]; [reflexivity|].
  destruct (prices_well p) as (A' & EA & HA2 & HA).
  change (prices (S (S p))) with (grow (prices (S p))). rewrite EA in *.
  destruct (grow_shape A' HA2 HA) as (r & E & Hr2 & _ & _ & _ & Hr').
  rewrite E, Hr'. rewrite !cheap_cons by lia.
  rewrite (cheap_perm _ _ (mrg_perm _ _)), cheap_app.
  rewrite cheap_cons in IH by lia.
  rewrite (cheap_none (zipadd r A')).
  - lia.
  - eapply Forall_impl; [|apply (zipadd_all 2 2); assumption]. intros; simpl in *; lia.
Qed.

Lemma raised_cheap : forall p, cheap (raised (prices p)) = p.
Proof.
  intros [|p]; [reflexivity|].
  pose proof (prices_cheap p) as H.
  destruct (prices_well p) as (r & E & _ & _). rewrite E in *. simpl raised.
  rewrite cheap_cons in * by lia. lia.
Qed.

Lemma stack_cheap : forall s, 2 * cheap (stack s) = s * (s + 1).
Proof.
  induction s as [|s IH]; [reflexivity|].
  rewrite stack_S, cheap_app, prices_cheap. lia.
Qed.

Lemma concat_repeat_cheap : forall l M, cheap (concat (repeat l M)) = M * cheap l.
Proof.
  intros l M; induction M as [|M IH]; [reflexivity|].
  simpl repeat. simpl concat. rewrite cheap_app, IH. lia.
Qed.

Theorem the_cheap_prices_are_the_wall_at_pace_two : forall p M,
  2 * cheap (tprices (S p) M) = S p * (S p + 1) + 2 * (M * p).
Proof.
  intros p M.
  rewrite (cheap_perm _ _ (proj2 (the_price_list_is_the_lists_sorted_together p M))).
  rewrite cheap_app, concat_repeat_cheap, raised_cheap.
  pose proof (stack_cheap (S p)). lia.
Qed.

(* A play that has to end clean, one penny alone on its square and the rest in hand, pays the cheapest
   prices of a shorter list: the list for its own pennies and, for each mark, one more copy of the list
   before it with its 1 raised to 2. *)
Theorem a_clean_finish_pays_its_own_prices : forall p M a,
  (forall ms M0, play (S p) [] ms M0 [a] -> M0 <= M ->
     a <= length (kprices (S p) M) /\ psum (kprices (S p) M) a <= length ms) /\
  (1 <= a <= length (kprices (S p) M) ->
     exists ms M0, play (S p) [] ms M0 [a] /\ M0 <= M /\
       length ms = psum (kprices (S p) M) a).
Proof.
  intros p M a. split.
  - intros ms M0 Hp HM.
    destruct (one_pebble_alone_costs_the_recipe (length ms) (S p) ms M0 a eq_refl Hp)
      as (t & M' & Hk & Ht & HM').
    destruct (one_penny_alone_with_marks_pays_the_prices _ _ _ _ Hk) as [L1 S1].
    destruct (kprices_more (S p) (M - M') M' a L1) as [L2 S2].
    replace (M - M' + M') with M in * by lia. split; [exact L2|lia].
  - intros Ha.
    destruct (the_prices_leave_one_penny_alone_with_marks p M a Ha) as (M' & HM' & Hk).
    destruct (the_merge_recipe_can_be_played _ _ _ _ Hk) as (ms & M'' & Hp & Hl & HM'').
    exists ms, M''. split; [exact Hp|]. split; [lia|exact Hl].
Qed.

(* Its wall is the length of that list: 2^(S-1) squares, and 2^(S-2) more for every mark. *)
Theorem a_clean_finish_has_its_own_wall : forall p M,
  length (kprices (S (S p)) M) = 2 ^ (S p) + M * 2 ^ p.
Proof.
  intros p M. rewrite (Permutation_length (kprices_copies (S p) M)).
  rewrite app_length, concat_repeat_length.
  destruct (raised_shape (S p)) as (_ & _ & Hl & _). rewrite Hl, !prices_length. simpl. lia.
Qed.

(* The lists for one to four pennies, and three pennies with one mark, worked out by Coq. *)
Example the_first_price_lists :
  prices 1 = [1] /\ prices 2 = [1; 2] /\ prices 3 = [1; 2; 2; 4] /\
  prices 4 = [1; 2; 2; 2; 4; 4; 4; 6] /\
  tprices 3 0 = [1; 1; 1; 2; 2; 2; 4] /\ tprices 3 1 = [1; 1; 1; 2; 2; 2; 2; 2; 4] /\
  kprices 3 1 = [1; 2; 2; 2; 2; 4].
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Part 19. Any graph: two ticks a node.                               *)
(* The game of Part 16 on any finite directed acyclic graph.  A play   *)
(* that reaches a goal places every stored node the goal is computed   *)
(* from, so twice their number is at most the ticks plus the pebbles.  *)
(* At that pace each of them is placed once, nothing else is placed,   *)
(* and the board is full when the play stops.                          *)
(* ------------------------------------------------------------------ *)

Section AnyGraph.

Variable preds : nat -> list nat.

(* [needs v w]: w is v, or a stored node that v is computed from. *)
Inductive needs : nat -> nat -> Prop :=
| needs_self : forall v, preds v <> [] -> needs v v
| needs_step : forall v u w, In u (preds v) -> needs u w -> needs v w.

Fixpoint placed (ms : list move) : list nat :=
  match ms with
  | [] => []
  | Place v :: ms' => v :: placed ms'
  | _ :: ms' => placed ms'
  end.

Lemma placed_app : forall ms1 ms2, placed (ms1 ++ ms2) = placed ms1 ++ placed ms2.
Proof.
  induction ms1 as [|m ms1 IH]; intros ms2; simpl; [reflexivity|].
  destruct m; simpl; rewrite ?IH; reflexivity.
Qed.

Lemma del_length_nodup : forall v C, NoDup C -> In v C -> S (length (del v C)) = length C.
Proof.
  intros v C H; induction H as [|x l Hx Hl IH]; intros Hin; [destruct Hin|].
  unfold del; simpl. destruct (x =? v) eqn:E; simpl.
  - apply Nat.eqb_eq in E; subst x. fold (del v l). rewrite del_notin; auto.
  - apply Nat.eqb_neq in E. destruct Hin as [->|Hin]; [congruence|].
    fold (del v l). rewrite IH; auto.
Qed.

Lemma del_length_le : forall v C, length (del v C) <= length C.
Proof. intros v C; unfold del; induction C as [|x l IH]; simpl; [lia|]. destruct (negb (x =? v)); simpl; lia. Qed.

(* Each placement adds a pebble and each removal takes one away. *)
Lemma gplay_counts : forall sp C ms M C', gplay preds sp C ms M C' -> NoDup C ->
  length C' + length ms = length C + 2 * length (placed ms).
Proof.
  intros sp C ms M C' H; induction H as [C|C m C1 w ms M C2 Hm Hp IH]; intros HC; [simpl; lia|].
  specialize (IH (gmstep_nodup _ _ _ _ _ _ Hm HC)).
  destruct Hm as [C v Hns Hn Hcov Hl|C v Hin Hcov|C v Hin Hex]; simpl in *.
  - lia.
  - pose proof (del_length_nodup v C HC Hin). lia.
  - pose proof (del_length_nodup v C HC Hin). lia.
Qed.

Lemma gplay_within : forall sp C ms M C', gplay preds sp C ms M C' ->
  length C <= sp -> length C' <= sp.
Proof.
  intros sp C ms M C' H; induction H as [C|C m C1 w ms M C2 Hm Hp IH]; intros HC; [assumption|].
  apply IH. destruct Hm as [C v Hns Hn Hcov Hl|C v Hin Hcov|C v Hin Hex]; simpl.
  - lia.
  - pose proof (del_length_le v C); lia.
  - pose proof (del_length_le v C); lia.
Qed.

(* A node on the board was there at the start or was placed, and when it
   was placed everything it is computed from was held. *)
Lemma gplay_held : forall sp C ms M C' v, gplay preds sp C ms M C' -> In v C' ->
  In v C \/
  (In v (placed ms) /\
   exists ms1 ms2 M1 C1, ms = ms1 ++ ms2 /\ gplay preds sp C ms1 M1 C1 /\
     forall u, In u (preds v) -> covered preds C1 u).
Proof.
  intros sp C ms M C' v H; induction H as [C|C m C1 w ms M C2 Hm Hp IH]; intros Hin; [left; assumption|].
  destruct (IH Hin) as [H1|[Hpl [ms1 [ms2 [M1 [C3 [-> [P Hc]]]]]]]].
  - destruct Hm as [C x Hns Hn Hcov Hl|C x Hin' Hcov|C x Hin' Hex].
    + destruct H1 as [->|H1]; [|left; assumption].
      right; split; [simpl; left; reflexivity|].
      exists [], (Place v :: ms), 0, C; repeat split; [constructor|assumption].
    + left; apply in_del in H1; tauto.
    + left; apply in_del in H1; tauto.
  - right; split.
    + destruct m; simpl; auto.
    + exists (m :: ms1), ms2, (w + M1), C3; repeat split; [econstructor; eassumption|assumption].
Qed.

Lemma gvisits_placed : forall sp ms v, gvisits preds sp ms v -> In v (placed ms).
Proof.
  intros sp ms v [ms1 [ms2 [M1 [C1 [-> [P Hin]]]]]].
  destruct (gplay_held _ _ _ _ _ _ P Hin) as [[]|[Hpl _]].
  rewrite placed_app; apply in_or_app; left; assumption.
Qed.

(* What a visited node is computed from was visited before it. *)
Lemma gvisits_input : forall sp ms v u, gvisits preds sp ms v ->
  In u (preds v) -> preds u <> [] -> gvisits preds sp ms u.
Proof.
  intros sp ms v u [ms1 [ms2 [M1 [C1 [-> [P Hin]]]]]] Hu Hns.
  destruct (gplay_held _ _ _ _ _ _ P Hin) as [[]|[_ [ma [mb [Ma [Ca [-> [Pa Hc]]]]]]]].
  exists ma, (mb ++ ms2), Ma, Ca; repeat split; [rewrite app_assoc; reflexivity|assumption|].
  destruct (Hc u Hu) as [E|E]; [contradiction|assumption].
Qed.

Lemma needs_stored : forall v w, needs v w -> preds v <> [].
Proof. intros v w H; destruct H as [v Hv|v u w Hu _]; [assumption|intros E; rewrite E in Hu; destruct Hu]. Qed.

Lemma gvisits_needs : forall sp ms v w, needs v w -> gvisits preds sp ms v -> gvisits preds sp ms w.
Proof.
  intros sp ms v w H; induction H as [v Hv|v u w Hu Hn IH]; intros Hv'; [assumption|].
  apply IH. eapply gvisits_input; [eassumption|assumption|eapply needs_stored; eassumption].
Qed.

(* The time floor on any graph: a play that reaches the goal takes at
   least two ticks for every node the goal needs, less the pebbles. *)
Theorem any_graph_takes_two_ticks_a_node : forall sp ms M C' goal need,
  gplay preds sp [] ms M C' -> gvisits preds sp ms goal -> NoDup need ->
  (forall w, In w need -> needs goal w) ->
  2 * length need <= length ms + sp.
Proof.
  intros sp ms M C' goal need P Hg Hnd Hall.
  assert (Hincl : incl need (placed ms)).
  { intros w Hw. eapply gvisits_placed, gvisits_needs; [apply Hall; exact Hw|exact Hg]. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hlen.
  pose proof (gplay_counts _ _ _ _ _ P (NoDup_nil _)) as Hc. simpl in Hc.
  pose proof (gplay_within _ _ _ _ _ P ltac:(simpl; lia)) as Hw.
  lia.
Qed.

(* At that pace nothing is placed twice, nothing is placed that the goal
   does not need, and the board is full at the end. *)
Theorem at_the_fastest_pace_every_node_is_placed_once : forall sp ms M C' goal need,
  gplay preds sp [] ms M C' -> gvisits preds sp ms goal -> NoDup need ->
  (forall w, In w need -> needs goal w) ->
  length ms + sp = 2 * length need ->
  NoDup (placed ms) /\ incl (placed ms) need /\ length C' = sp.
Proof.
  intros sp ms M C' goal need P Hg Hnd Hall Heq.
  assert (Hincl : incl need (placed ms)).
  { intros w Hw. eapply gvisits_placed, gvisits_needs; [apply Hall; exact Hw|exact Hg]. }
  pose proof (NoDup_incl_length Hnd Hincl) as Hlen.
  pose proof (gplay_counts _ _ _ _ _ P (NoDup_nil _)) as Hc. simpl in Hc.
  pose proof (gplay_within _ _ _ _ _ P ltac:(simpl; lia)) as Hw.
  assert (Hle : length (placed ms) <= length need) by lia.
  repeat split.
  - eapply NoDup_incl_NoDup; eassumption.
  - apply NoDup_length_incl; assumption.
  - lia.
Qed.

(* A budget of marks is only a ceiling: a play within one budget is a
   play within every larger one, and with no ceiling the game is the
   ordinary pebble game, with a ceiling of nought the reversible one. *)
Definition greaches (sp M : nat) (goal : nat) : Prop :=
  exists ms M0 C', gplay preds sp [] ms M0 C' /\ M0 <= M /\ In goal C'.

Theorem more_marks_never_hurt : forall sp M M' goal, M <= M' ->
  greaches sp M goal -> greaches sp M' goal.
Proof.
  intros sp M M' goal HM [ms [M0 [C' [P [H0 Hin]]]]]; exists ms, M0, C'; repeat split; [assumption|lia|assumption].
Qed.

Lemma gmstep_more_room : forall sp sp' C m C1 w, sp <= sp' ->
  gmstep preds sp C m C1 w -> gmstep preds sp' C m C1 w.
Proof.
  intros sp sp' C m C1 w Hs H; destruct H; [apply gmstep_place; auto; lia|apply gmstep_unplace; auto|apply gmstep_merge; auto].
Qed.

Theorem more_pennies_never_hurt : forall sp sp' M goal, sp <= sp' ->
  greaches sp M goal -> greaches sp' M goal.
Proof.
  intros sp sp' M goal Hs [ms [M0 [C' [P [H0 Hin]]]]]; exists ms, M0, C'; repeat split; [|assumption|assumption].
  clear H0 Hin; induction P; [constructor|econstructor; [eapply gmstep_more_room; eassumption|assumption]].
Qed.

End AnyGraph.

(* ------------------------------------------------------------------ *)
(* Part 20. The room a tree takes.                                     *)
(* The complete binary tree of height h in heap order: the root is 1,  *)
(* the children of v are 2v and 2v + 1, the leaves are the nodes from  *)
(* 2^h up to 2^(h+1) - 1 and are worked out from the source 0.  No     *)
(* play puts a pebble on the root with h + 1 pebbles, whatever its     *)
(* merges.  The proof keeps one fact true of every board: either some  *)
(* path from the root down to a leaf holds no pebble, or the board is  *)
(* full and taking any one pebble off opens such a path.               *)
(* ------------------------------------------------------------------ *)

Section TreeRoom.

Variable h : nat.

Local Arguments Nat.mul : simpl never.
Local Arguments Nat.pow : simpl never.
Local Arguments Nat.div : simpl never.

Definition tpreds (v : nat) : list nat :=
  if (v =? 0) || (2 ^ (S h) <=? v) then []
  else if v <? 2 ^ h then [2 * v; 2 * v + 1] else [0].

(* [blocked k v C]: every path from v down k levels meets a pebble. *)
Fixpoint blocked (k v : nat) (C : list nat) : bool :=
  memb v C ||
  match k with 0 => false | S k' => blocked k' (2 * v) C && blocked k' (2 * v + 1) C end.

(* [desc k v x]: x lies at most k levels below v. *)
Definition descb (k v x : nat) : bool := existsb (fun j => x / 2 ^ j =? v) (seq 0 (S k)).

Lemma descb_spec : forall k v x, descb k v x = true <-> exists j, j <= k /\ x / 2 ^ j = v.
Proof.
  intros k v x; unfold descb; rewrite existsb_exists; split.
  - intros [j [Hj E]]; apply in_seq in Hj; apply Nat.eqb_eq in E; exists j; split; [lia|assumption].
  - intros [j [Hj E]]; exists j; split; [apply in_seq; lia|apply Nat.eqb_eq; assumption].
Qed.

Lemma descb_self : forall k v, descb k v v = true.
Proof. intros k v; apply descb_spec; exists 0; split; [lia|rewrite Nat.pow_0_r; apply Nat.div_1_r]. Qed.

Lemma div_pow_succ : forall x j, x / 2 ^ S j = x / 2 ^ j / 2.
Proof. intros x j; rewrite Nat.Div0.div_div; f_equal; rewrite Nat.pow_succ_r'; lia. Qed.

Lemma half_is : forall m v, m / 2 = v <-> m = 2 * v \/ m = 2 * v + 1.
Proof.
  intros m v; pose proof (Nat.div_mod_eq m 2) as E; pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  split; [intros <-; lia|intros [->| ->]].
  - replace (2 * v) with (v * 2) by lia; apply Nat.div_mul; lia.
  - symmetry; apply (Nat.div_unique (2 * v + 1) 2 v 1); lia.
Qed.

Lemma descb_step : forall k v x,
  descb (S k) v x = true <-> x = v \/ descb k (2 * v) x = true \/ descb k (2 * v + 1) x = true.
Proof.
  intros k v x; rewrite !descb_spec; split.
  - intros [[|j] [Hj E]].
    + left; rewrite Nat.pow_0_r, Nat.div_1_r in E; assumption.
    + right; rewrite div_pow_succ in E; apply half_is in E; destruct E as [E|E]; [left|right];
        exists j; split; auto; lia.
  - intros [->|[[j [Hj E]]|[j [Hj E]]]].
    + exists 0; split; [lia|rewrite Nat.pow_0_r; apply Nat.div_1_r].
    + exists (S j); split; [lia|rewrite div_pow_succ; apply half_is; left; assumption].
    + exists (S j); split; [lia|rewrite div_pow_succ; apply half_is; right; assumption].
Qed.

Lemma div_pow_le : forall x i j, i <= j -> x / 2 ^ j <= x / 2 ^ i.
Proof.
  intros x i j Hij; apply Nat.div_le_compat_l; split.
  - pose proof (Nat.pow_nonzero 2 i ltac:(lia)); lia.
  - apply Nat.pow_le_mono_r; lia.
Qed.

Lemma div_pow_later : forall x i j, i < j -> x / 2 ^ j <= x / 2 ^ i / 2.
Proof. intros x i j Hij; rewrite <- div_pow_succ; apply div_pow_le; lia. Qed.

(* The two halves below a node share nothing. *)
Lemma descb_apart : forall k v x, 1 <= v ->
  descb k (2 * v) x = true -> descb k (2 * v + 1) x = true -> False.
Proof.
  intros k v x Hv H1 H2; apply descb_spec in H1 as [i [_ Ei]]; apply descb_spec in H2 as [j [_ Ej]].
  destruct (Nat.lt_trichotomy i j) as [L|[E|L]].
  - pose proof (div_pow_later x i j L) as P. rewrite Ei, Ej in P.
    replace (2 * v / 2) with v in P by (symmetry; apply half_is; lia). lia.
  - subst; lia.
  - pose proof (div_pow_later x j i L) as P. rewrite Ei, Ej in P.
    replace ((2 * v + 1) / 2) with v in P by (symmetry; apply half_is; lia). lia.
Qed.

Definition cnt (k v : nat) (C : list nat) : nat := length (filter (descb k v) C).

Lemma cnt_le : forall k v C, cnt k v C <= length C.
Proof. intros k v C; unfold cnt; induction C as [|y C IH]; simpl; [lia|]. destruct (descb k v y); simpl; lia. Qed.

Lemma cnt_all : forall k v C, cnt k v C = length C -> forall y, In y C -> descb k v y = true.
Proof.
  intros k v C; unfold cnt; induction C as [|z C IH]; simpl; intros E y Hy; [destruct Hy|].
  pose proof (cnt_le k v C) as L; unfold cnt in L.
  destruct (descb k v z) eqn:D; simpl in E; [|lia].
  destruct Hy as [->|Hy]; [assumption|apply IH; [lia|assumption]].
Qed.

Lemma cnt_halves : forall k v C, 1 <= v ->
  cnt k (2 * v) C + cnt k (2 * v + 1) C <= cnt (S k) v C.
Proof.
  intros k v C Hv; unfold cnt; induction C as [|y C IH]; simpl; [lia|].
  destruct (descb k (2 * v) y) eqn:D1; destruct (descb k (2 * v + 1) y) eqn:D2.
  - exfalso; eapply descb_apart; eassumption.
  - assert (D : descb (S k) v y = true) by (apply descb_step; auto). rewrite D; simpl; lia.
  - assert (D : descb (S k) v y = true) by (apply descb_step; auto). rewrite D; simpl; lia.
  - destruct (descb (S k) v y); simpl; lia.
Qed.

Lemma cnt_del : forall k v y C, In y C -> descb k v y = true -> cnt k v (del y C) < cnt k v C.
Proof.
  intros k v y C; unfold cnt, del; induction C as [|z C IH]; simpl; intros Hin D; [destruct Hin|].
  assert (Hle : length (filter (descb k v) (filter (fun x => negb (x =? y)) C))
                <= length (filter (descb k v) C)).
  { clear; induction C as [|w C IH]; simpl; [lia|].
    destruct (negb (w =? y)); simpl; destruct (descb k v w); simpl; lia. }
  destruct (z =? y) eqn:E; simpl.
  - apply Nat.eqb_eq in E; subst z; rewrite D; simpl; lia.
  - destruct Hin as [->|Hin]; [rewrite Nat.eqb_refl in E; discriminate|].
    specialize (IH Hin D). destruct (descb k v z); simpl; lia.
Qed.

Lemma blocked_holds : forall k v C, blocked k v C = true -> exists y, In y C /\ descb k v y = true.
Proof.
  induction k as [|k IH]; intros v C; simpl; rewrite ?orb_false_r.
  - intros Hm; apply memb_spec in Hm; exists v; split; [assumption|apply descb_self].
  - intros Hb; apply orb_true_iff in Hb as [Hm|Hb].
    + apply memb_spec in Hm; exists v; split; [assumption|apply descb_self].
    + apply andb_true_iff in Hb as [Hb _]. destruct (IH _ _ Hb) as [y [Hy D]].
      exists y; split; [assumption|apply descb_step; auto].
Qed.

Lemma blocked_nil : forall k v, blocked k v [] = false.
Proof. induction k as [|k IH]; intros v; simpl; [reflexivity|rewrite !IH; reflexivity]. Qed.

Lemma blocked_cnt : forall k v C, blocked k v C = true -> 1 <= cnt k v C.
Proof.
  intros k v C Hb; destruct (blocked_holds _ _ _ Hb) as [y [Hy D]].
  pose proof (cnt_del k v y C Hy D); lia.
Qed.

(* Whether v is blocked depends only on the pebbles below v. *)
Lemma blocked_ext : forall k v C C',
  (forall y, descb k v y = true -> (In y C <-> In y C')) -> blocked k v C = blocked k v C'.
Proof.
  induction k as [|k IH]; intros v C C' H; simpl.
  - f_equal. apply eq_true_iff_eq; rewrite !memb_spec; apply H, descb_self.
  - f_equal; [apply eq_true_iff_eq; rewrite !memb_spec; apply H, descb_self|].
    f_equal; apply IH; intros y D; apply H, descb_step; auto.
Qed.

Lemma blocked_less : forall k v y C, blocked k v (del y C) = true -> blocked k v C = true.
Proof.
  induction k as [|k IH]; intros v y C; simpl; rewrite ?orb_false_r.
  - rewrite !memb_spec, in_del; tauto.
  - rewrite !orb_true_iff, !andb_true_iff, !memb_spec, in_del.
    intros [[H _]|[H1 H2]]; [left; assumption|right; split; eapply IH; eassumption].
Qed.

(* A node at depth d with k levels below it, d + k = h. *)
Definition at_level (k v : nat) : Prop := exists d, d + k = h /\ 2 ^ d <= v < 2 ^ S d.

Lemma at_level_children : forall k v, at_level (S k) v ->
  at_level k (2 * v) /\ at_level k (2 * v + 1) /\ 1 <= v /\ v < 2 ^ h.
Proof.
  intros k v [d [Hd [Hlo Hhi]]].
  pose proof (Nat.pow_nonzero 2 d ltac:(lia)).
  assert (2 ^ S d <= 2 ^ h) by (apply Nat.pow_le_mono_r; lia).
  repeat split; try lia; exists (S d); (split; [lia|]); rewrite !Nat.pow_succ_r' in *; lia.
Qed.

Lemma at_level_leaf : forall v, at_level 0 v -> 2 ^ h <= v.
Proof. intros v [d [Hd [Hlo _]]]; replace d with h in Hlo by lia; assumption. Qed.

(* Putting a pebble on a node whose two children hold pebbles blocks nothing new. *)
Lemma blocked_inner : forall x C, x < 2 ^ h -> In (2 * x) C -> In (2 * x + 1) C ->
  forall k v, at_level k v -> blocked k v (x :: C) = blocked k v C.
Proof.
  intros x C Hx H1 H2; induction k as [|k IH]; intros v Hl; simpl.
  - apply at_level_leaf in Hl. assert (E : (v =? x) = false) by (apply Nat.eqb_neq; lia).
    unfold memb; simpl; rewrite E; reflexivity.
  - destruct (at_level_children _ _ Hl) as (La & Lb & _ & _).
    rewrite (IH _ La), (IH _ Lb). unfold memb; simpl. destruct (v =? x) eqn:E; simpl; [|reflexivity].
    apply Nat.eqb_eq in E; subst v.
    assert (Ba : blocked k (2 * x) C = true).
    { destruct k; simpl; rewrite ?orb_false_r; [|apply orb_true_iff; left]; apply memb_spec; assumption. }
    assert (Bb : blocked k (2 * x + 1) C = true).
    { destruct k; simpl; rewrite ?orb_false_r; [|apply orb_true_iff; left]; apply memb_spec; assumption. }
    rewrite Ba, Bb; simpl; rewrite orb_true_r; reflexivity.
Qed.

(* A leaf that closes the last open path below v: at least k + 1 pebbles
   lie below v, and if no more, taking any one of them off opens a path. *)
Lemma blocked_by_a_leaf : forall x C, 2 ^ h <= x -> forall k v, at_level k v ->
  blocked k v C = false -> blocked k v (x :: C) = true ->
  k + 1 <= cnt k v (x :: C) /\
  (cnt k v (x :: C) <= k + 1 ->
   forall y, In y (x :: C) -> descb k v y = true -> blocked k v (del y (x :: C)) = false).
Proof.
  intros x C Hx; induction k as [|k IH]; intros v Hl Hopen Hshut.
  - split; [pose proof (blocked_cnt 0 v (x :: C) Hshut); lia|].
    intros _ y Hy D. apply descb_spec in D as [j [Hj E]].
    replace j with 0 in E by lia; rewrite Nat.pow_0_r, Nat.div_1_r in E; subst y.
    cbn [blocked]; rewrite orb_false_r; apply not_true_is_false; rewrite memb_spec, in_del; tauto.
  - destruct (at_level_children _ _ Hl) as (La & Lb & Hv & Hvh).
    cbn [blocked] in Hopen, Hshut.
    apply orb_false_iff in Hopen as [Hm Hkids].
    assert (Hm' : memb v (x :: C) = false).
    { apply not_true_is_false; rewrite memb_spec; intros [E|E]; [lia|].
      apply memb_spec in E; congruence. }
    rewrite Hm', orb_false_l in Hshut. apply andb_true_iff in Hshut as [Sa Sb].
    assert (Hside : forall a b, at_level k a -> blocked k a C = false -> blocked k a (x :: C) = true ->
              blocked k b (x :: C) = true -> (forall z, descb k a z = true -> descb k b z = true -> False) ->
              (forall z, descb (S k) v z = true -> z = v \/ descb k a z = true \/ descb k b z = true) ->
              cnt k a (x :: C) + cnt k b (x :: C) <= cnt (S k) v (x :: C) ->
              (forall D', blocked k a D' = false -> memb v D' = false -> blocked (S k) v D' = false) ->
              (forall D', blocked k b D' = false -> memb v D' = false -> blocked (S k) v D' = false) ->
              S k + 1 <= cnt (S k) v (x :: C) /\
              (cnt (S k) v (x :: C) <= S k + 1 ->
               forall y, In y (x :: C) -> descb (S k) v y = true ->
                 blocked (S k) v (del y (x :: C)) = false)).
    { intros a b Lx Oa Sa' Sb' Hapart Hsplit Hsum Ha Hb.
      destruct (IH a Lx Oa Sa') as [Hc Htight]. pose proof (blocked_cnt _ _ _ Sb') as Hone.
      split; [lia|]. intros Hmax y Hy D.
      assert (Hmy : memb v (del y (x :: C)) = false).
      { apply not_true_is_false; rewrite memb_spec, in_del. intros [Hin _].
        apply memb_spec in Hin; congruence. }
      destruct (Hsplit y D) as [->|[Da|Db]].
      - exfalso. apply memb_spec in Hy; congruence.
      - apply Ha; [apply Htight; [lia|assumption|assumption]|assumption].
      - apply Hb; [|assumption]. apply not_true_is_false; intros Hbl.
        pose proof (blocked_cnt _ _ _ Hbl). pose proof (cnt_del k b y (x :: C) Hy Db). lia. }
    assert (Hsplit : forall z, descb (S k) v z = true ->
              z = v \/ descb k (2 * v) z = true \/ descb k (2 * v + 1) z = true)
      by (intros z; apply descb_step).
    assert (Hfa : forall D', blocked k (2 * v) D' = false -> memb v D' = false -> blocked (S k) v D' = false)
      by (intros D' E1 E2; cbn [blocked]; rewrite E1, E2; reflexivity).
    assert (Hfb : forall D', blocked k (2 * v + 1) D' = false -> memb v D' = false -> blocked (S k) v D' = false)
      by (intros D' E1 E2; cbn [blocked]; rewrite E1, E2; apply andb_false_r).
    pose proof (cnt_halves k v (x :: C) Hv) as Hsum.
    destruct (blocked k (2 * v) C) eqn:Oa.
    + rewrite andb_true_l in Hkids.
      apply (Hside (2 * v + 1) (2 * v)); auto; try lia.
      * intros z D1 D2; eapply descb_apart; eassumption.
      * intros z D; destruct (Hsplit z D) as [E|[E|E]]; auto.
    + apply (Hside (2 * v) (2 * v + 1)); auto.
      intros z D1 D2; eapply descb_apart; eassumption.
Qed.

Lemma tpreds_cases : forall v, tpreds v <> [] ->
  1 <= v < 2 ^ S h /\ (v < 2 ^ h /\ tpreds v = [2 * v; 2 * v + 1] \/ 2 ^ h <= v /\ tpreds v = [0]).
Proof.
  intros v; unfold tpreds.
  destruct (v =? 0) eqn:E0; simpl; [congruence|]. apply Nat.eqb_neq in E0.
  destruct (2 ^ S h <=? v) eqn:E1; [congruence|]. apply Nat.leb_gt in E1.
  destruct (v <? 2 ^ h) eqn:E2; intros _; (split; [lia|]).
  - apply Nat.ltb_lt in E2; left; auto.
  - apply Nat.ltb_ge in E2; right; auto.
Qed.

Lemma tpreds_stored : forall v, 1 <= v < 2 ^ S h -> tpreds v <> [].
Proof.
  intros v [Hlo Hhi]; unfold tpreds.
  assert (E0 : (v =? 0) = false) by (apply Nat.eqb_neq; lia).
  assert (E1 : (2 ^ S h <=? v) = false) by (apply Nat.leb_gt; lia).
  rewrite E0, E1; simpl. destruct (v <? 2 ^ h); discriminate.
Qed.

Definition snug (C : list nat) : Prop :=
  blocked h 1 C = false \/
  (length C = h + 1 /\ forall y, In y C -> blocked h 1 (del y C) = false).

Lemma root_level : at_level h 1.
Proof. exists 0; split; [lia|rewrite Nat.pow_0_r, Nat.pow_1_r; lia]. Qed.

Lemma gmstep_snug : forall sp C m C1 w, sp <= h + 1 ->
  gmstep tpreds sp C m C1 w -> snug C -> snug C1.
Proof.
  intros sp C m C1 w Hsp Hm Hs.
  assert (Hrem : forall v, In v C -> snug (del v C)).
  { intros v Hv; left. destruct Hs as [Ho|[_ Ht]]; [|apply Ht; assumption].
    apply not_true_is_false; intros Hb; apply blocked_less in Hb; congruence. }
  destruct Hm as [C v Hns Hn Hcov Hl|C v Hin Hcov|C v Hin Hex]; [|apply Hrem; assumption..].
  destruct Hs as [Ho|[Hfull _]]; [|lia].
  destruct (tpreds_cases v Hns) as [Hrange [[Hlt Ep]|[Hge Ep]]].
  - left. rewrite (blocked_inner v C Hlt); [assumption| | |apply root_level].
    + assert (Hc : covered tpreds C (2 * v)) by (apply Hcov; rewrite Ep; simpl; auto).
      destruct Hc as [Hc|Hc]; [|assumption]. exfalso; revert Hc; apply tpreds_stored.
      rewrite Nat.pow_succ_r'; lia.
    + assert (Hc : covered tpreds C (2 * v + 1)) by (apply Hcov; rewrite Ep; simpl; auto).
      destruct Hc as [Hc|Hc]; [|assumption]. exfalso; revert Hc; apply tpreds_stored.
      rewrite Nat.pow_succ_r'; lia.
  - destruct (blocked h 1 (v :: C)) eqn:Hb; [right|left; assumption].
    destruct (blocked_by_a_leaf v C Hge h 1 root_level Ho Hb) as [Hc Htight].
    pose proof (cnt_le h 1 (v :: C)) as Hle. simpl in Hle.
    assert (Hlen : length (v :: C) = h + 1) by (simpl; lia).
    split; [assumption|]. intros y Hy. apply Htight; [lia|assumption|].
    apply (cnt_all h 1 (v :: C)); [lia|assumption].
Qed.

Lemma gplay_snug : forall sp C ms M C', sp <= h + 1 ->
  gplay tpreds sp C ms M C' -> snug C -> snug C'.
Proof.
  intros sp C ms M C' Hsp H; induction H; intros Hs; [assumption|].
  apply IHgplay; eapply gmstep_snug; eassumption.
Qed.

(* The room a tree takes: with h + 1 pebbles no play reaches the root,
   whatever its merges. *)
Theorem a_tree_takes_two_more_than_its_height : forall sp ms M C', 1 <= h ->
  gplay tpreds sp [] ms M C' -> In 1 C' -> h + 2 <= sp.
Proof.
  intros sp ms M C' Hh P Hroot.
  destruct (le_lt_dec sp (h + 1)) as [Hsp|Hsp]; [exfalso|lia].
  assert (Hs : snug C') by (eapply gplay_snug; [exact Hsp|exact P|left; apply blocked_nil]).
  assert (Hb : forall D, In 1 D -> blocked h 1 D = true).
  { intros D HD; destruct h; simpl; rewrite ?orb_false_r; [|apply orb_true_iff; left];
      apply memb_spec; assumption. }
  destruct Hs as [Ho|[Hlen Ht]]; [rewrite (Hb C' Hroot) in Ho; discriminate|].
  pose proof (gplay_nodup tpreds _ _ _ _ _ P (NoDup_nil _)) as Hnd.
  assert (Hy : exists y, In y C' /\ y <> 1).
  { destruct C' as [|a [|b C'']]; simpl in Hlen; try lia.
    destruct (Nat.eq_dec a 1) as [->|Ha]; [|exists a; simpl; auto].
    exists b; split; [simpl; auto|]. intros ->. inversion Hnd as [|? ? Hna _]; apply Hna; simpl; auto. }
  destruct Hy as [y [Hy Hne]]. specialize (Ht y Hy).
  rewrite Hb in Ht; [discriminate|apply in_del; auto].
Qed.

End TreeRoom.

(* Three pebbles do the tree of height one, so the bound is met there. *)
Example three_pebbles_do_the_smallest_tree :
  gplay (tpreds 1) 3 [] [Place 2; Place 3; Place 1] 0 [1; 3; 2].
Proof.
  change 0 with (0 + (0 + (0 + 0))).
  eapply gplay_cons; [apply gmstep_place;
    [vm_compute; discriminate|simpl; tauto|intros u [<-|[]]; left; reflexivity|simpl; lia]|].
  eapply gplay_cons; [apply gmstep_place;
    [vm_compute; discriminate|simpl; intros [E|[]]; discriminate|intros u [<-|[]]; left; reflexivity|simpl; lia]|].
  eapply gplay_cons; [apply gmstep_place;
    [vm_compute; discriminate|simpl; intros [E|[E|[]]]; discriminate
    |intros u [<-|[<-|[]]]; right; simpl; auto|simpl; lia]|].
  constructor.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 21. A tree in its least room, without a merge, in polynomial   *)
(* time.                                                               *)
(* The tree of Part 20 again, played without a single merge.  A play   *)
(* from the empty board ends with one pebble on the root and nothing   *)
(* else, in four pebbles more than the height, and its length is a     *)
(* small multiple of three to the height, which is a fixed power of    *)
(* the number of nodes.  The play walks down the right spine below a   *)
(* node, leaving a pebble on the left child at every step and one on   *)
(* the node where the walk stops; it then climbs the spine as a strip  *)
(* is climbed, by halving, to leave a pebble on the top; and it takes  *)
(* the walk back, move for move.                                       *)
(* ------------------------------------------------------------------ *)

Section TreeSpine.

Variable h : nat.

Local Arguments Nat.mul : simpl never.
Local Arguments Nat.pow : simpl never.
Local Arguments Nat.div : simpl never.

(* Two boards hold the same nodes.  A placement puts its node at the
   front of the list and a removal takes it out of the middle, so boards
   reached by different roads agree only in this sense. *)
Definition sameb (C D : list nat) : Prop := forall x, In x C <-> In x D.

Lemma sameb_refl : forall C, sameb C C.
Proof. intros C x; tauto. Qed.

Lemma sameb_sym : forall C D, sameb C D -> sameb D C.
Proof. intros C D H x; destruct (H x); split; assumption. Qed.

Lemma sameb_trans : forall C D E, sameb C D -> sameb D E -> sameb C E.
Proof. intros C D E H1 H2 x; destruct (H1 x); destruct (H2 x); split; auto. Qed.

Lemma sameb_cons : forall v C D, sameb C D -> sameb (v :: C) (v :: D).
Proof. intros v C D H x; destruct (H x); simpl; split; intros [E|Hx]; auto. Qed.

Lemma sameb_swap : forall a b C, sameb (a :: b :: C) (b :: a :: C).
Proof. intros a b C x; simpl; tauto. Qed.

Lemma sameb_length : forall C D, NoDup C -> sameb C D -> length C <= length D.
Proof.
  intros C D HC HS; apply NoDup_incl_length; [assumption|].
  intros x Hx; apply HS; assumption.
Qed.

(* A board in good order: no node twice, and no source on it. *)
Definition tidy (C : list nat) : Prop :=
  NoDup C /\ forall x, In x C -> tpreds h x <> [].

Lemma tidy_cons : forall v C, tidy C -> ~ In v C -> tpreds h v <> [] -> tidy (v :: C).
Proof.
  intros v C [HN HS] Hv Hp; split; [constructor; assumption|].
  intros x [<-|Hx]; [assumption|apply HS; assumption].
Qed.

(* [treach sp C D n]: from any list of the nodes of C, at most n moves
   and no merge lead to a list of the nodes of D. *)
Definition treach (sp : nat) (C D : list nat) (n : nat) : Prop :=
  forall C0, NoDup C0 -> sameb C0 C ->
  exists ms D0, gplay (tpreds h) sp C0 ms 0 D0 /\ length ms <= n /\ sameb D0 D.

Lemma gplay_join : forall sp C ms1 M1 C1 ms2 M2 C2,
  gplay (tpreds h) sp C ms1 M1 C1 -> gplay (tpreds h) sp C1 ms2 M2 C2 ->
  gplay (tpreds h) sp C (ms1 ++ ms2) (M1 + M2) C2.
Proof.
  intros sp C ms1 M1 C1 ms2 M2 C2 H1; induction H1; intros H2; simpl.
  - assumption.
  - rewrite <- Nat.add_assoc; econstructor; eauto.
Qed.

Lemma gplay_single : forall sp C m C1,
  gmstep (tpreds h) sp C m C1 0 -> gplay (tpreds h) sp C [m] 0 C1.
Proof.
  intros sp C m C1 H.
  exact (gplay_cons (tpreds h) sp C m C1 0 [] 0 C1 H (gplay_nil (tpreds h) sp C1)).
Qed.

Lemma treach_trans : forall sp C D E n1 n2,
  treach sp C D n1 -> treach sp D E n2 -> treach sp C E (n1 + n2).
Proof.
  intros sp C D E n1 n2 H1 H2 C0 HC0 HS.
  destruct (H1 C0 HC0 HS) as (ms1 & D0 & P1 & L1 & S1).
  destruct (H2 D0 (gplay_nodup _ _ _ _ _ _ P1 HC0) S1) as (ms2 & E0 & P2 & L2 & S2).
  exists (ms1 ++ ms2), E0; split; [|split].
  - exact (gplay_join _ _ _ _ _ _ _ _ P1 P2).
  - rewrite app_length; lia.
  - assumption.
Qed.

Lemma treach_weaken : forall sp C D n n', treach sp C D n -> n <= n' -> treach sp C D n'.
Proof.
  intros sp C D n n' H Hn C0 HC0 HS.
  destruct (H C0 HC0 HS) as (ms & D0 & P & L & S).
  exists ms, D0; split; [assumption|split; [lia|assumption]].
Qed.

Lemma treach_same : forall sp C C' D D' n,
  sameb C' C -> sameb D D' -> treach sp C D n -> treach sp C' D' n.
Proof.
  intros sp C C' D D' n HC HD H C0 HC0 HS.
  destruct (H C0 HC0 (sameb_trans _ _ _ HS HC)) as (ms & D0 & P & L & S).
  exists ms, D0; split; [assumption|split; [assumption|eapply sameb_trans; eassumption]].
Qed.

(* One placement. *)
Lemma treach_place : forall sp C v, tpreds h v <> [] -> ~ In v C ->
  (forall u, In u (tpreds h v) -> covered (tpreds h) C u) -> length C < sp ->
  treach sp C (v :: C) 1.
Proof.
  intros sp C v Hp Hv Hcov Hl C0 HC0 HS.
  exists [Place v], (v :: C0); split; [|split].
  - apply gplay_single, gmstep_place.
    + assumption.
    + intros Hin; apply Hv, HS; assumption.
    + intros u Hu; destruct (Hcov u Hu) as [E|E]; [left; assumption|right; apply HS; assumption].
    + pose proof (sameb_length _ _ HC0 HS); lia.
  - simpl; lia.
  - apply sameb_cons; assumption.
Qed.

(* No node of the tree is worked out from itself. *)
Lemma tpreds_not_self : forall v u, In u (tpreds h v) -> u <> v.
Proof.
  intros v u Hu.
  assert (Hs : tpreds h v <> []) by (intros E; rewrite E in Hu; destruct Hu).
  destruct (tpreds_cases h v Hs) as [Hr [[_ Ep]|[_ Ep]]]; rewrite Ep in Hu.
  - destruct Hu as [<-|[<-|[]]]; lia.
  - destruct Hu as [<-|[]]; lia.
Qed.

(* A play without a merge runs backwards: each placement is answered by
   a removal and each removal by a placement, in the opposite order. *)
Lemma gplay_back : forall sp C ms M D, gplay (tpreds h) sp C ms M D -> M = 0 ->
  tidy C -> length C <= sp ->
  forall D0, NoDup D0 -> sameb D0 D ->
  exists ms' C', gplay (tpreds h) sp D0 ms' 0 C' /\ length ms' = length ms /\ sameb C' C.
Proof.
  intros sp C ms M D H; induction H as [C|C m C1 w ms M C2 Hm Hp IH];
    intros HM HC Hlen D0 HD0 HS.
  - exists [], D0; split; [constructor|split; [reflexivity|assumption]].
  - destruct Hm as [C v Hns Hn Hcov Hl|C v Hin Hcov|C v Hin Hex]; [| |lia].
    + destruct (IH ltac:(lia) (tidy_cons v C HC Hn Hns) ltac:(simpl; lia) D0 HD0 HS)
        as (ms' & C' & P & L & S').
      exists (ms' ++ [Unplace v]), (del v C'); split; [|split].
      * change 0 with (0 + 0). apply (gplay_join _ _ _ _ _ _ _ _ P).
        apply gplay_single, gmstep_unplace.
        -- apply S'; left; reflexivity.
        -- intros u Hu; destruct (Hcov u Hu) as [E|E]; [left; assumption|].
           right; apply S'; right; assumption.
      * rewrite app_length; simpl; lia.
      * intros x; rewrite in_del; split.
        -- intros [Hx Hne]; apply S' in Hx; destruct Hx as [E|Hx]; [congruence|assumption].
        -- intros Hx; split; [apply S'; right; assumption|intros ->; contradiction].
    + destruct HC as [HN HSt].
      assert (HT : tidy (del v C)).
      { split; [apply NoDup_filter; assumption|].
        intros x Hx; apply in_del in Hx; apply HSt; tauto. }
      pose proof (del_length_nodup v C HN Hin) as Hd.
      destruct (IH ltac:(lia) HT ltac:(lia) D0 HD0 HS) as (ms' & C' & P & L & S').
      assert (HN' : NoDup C') by (eapply gplay_nodup; eassumption).
      exists (ms' ++ [Place v]), (v :: C'); split; [|split].
      * change 0 with (0 + 0). apply (gplay_join _ _ _ _ _ _ _ _ P).
        apply gplay_single, gmstep_place.
        -- apply HSt; assumption.
        -- intros Hx; apply S' in Hx; apply in_del in Hx; tauto.
        -- intros u Hu; destruct (Hcov u Hu) as [E|E]; [left; assumption|].
           right; apply S'; apply in_del; split; [assumption|].
           eapply tpreds_not_self; eassumption.
        -- pose proof (sameb_length _ _ HN' S'); lia.
      * rewrite app_length; simpl; lia.
      * intros x; simpl; split.
        -- intros [<-|Hx]; [assumption|apply S' in Hx; apply in_del in Hx; tauto].
        -- intros Hx; destruct (Nat.eq_dec v x) as [E|E]; [left; assumption|].
           right; apply S'; apply in_del; split; [assumption|congruence].
Qed.

Lemma treach_back : forall sp C D n,
  treach sp C D n -> tidy C -> length C <= sp -> treach sp D C n.
Proof.
  intros sp C D n H HC Hlen D0 HD0 HS.
  destruct (H C (proj1 HC) (sameb_refl C)) as (ms & D1 & P & L & S1).
  destruct (gplay_back _ _ _ _ _ P eq_refl HC Hlen D0 HD0) as (ms' & C' & P' & L' & S').
  { eapply sameb_trans; [exact HS|apply sameb_sym; exact S1]. }
  exists ms', C'; split; [assumption|split; [lia|assumption]].
Qed.

(* The right spine below c: the node reached by n steps to the right. *)
Fixpoint rspine (n c : nat) : nat :=
  match n with 0 => c | S n' => rspine n' (2 * c + 1) end.

Lemma rspine_le : forall n c, c <= rspine n c.
Proof.
  induction n as [|n IH]; intros c; simpl; [lia|].
  specialize (IH (2 * c + 1)); lia.
Qed.

Lemma rspine_lt : forall n c, 1 <= n -> c < rspine n c.
Proof.
  intros [|n] c Hn; [lia|]. simpl. pose proof (rspine_le n (2 * c + 1)); lia.
Qed.

(* [chain_ok n c B]: on the board B the n spine nodes from c down are
   bare, the left child of each of them holds a pebble, and so does the
   spine node n steps below c. *)
Fixpoint chain_ok (n c : nat) (B : list nat) : Prop :=
  match n with
  | 0 => In c B
  | S n' => ~ In c B /\ In (2 * c) B /\ 1 <= c < 2 ^ h /\ chain_ok n' (2 * c + 1) B
  end.

Lemma chain_ok_top : forall n c B, 1 <= n -> chain_ok n c B ->
  ~ In c B /\ 1 <= c < 2 ^ h.
Proof. intros [|n] c B Hn; [lia|]. simpl. tauto. Qed.

Lemma chain_ok_lower : forall n1 n2 c B,
  chain_ok (n2 + n1) c B -> chain_ok n1 (rspine n2 c) B.
Proof.
  intros n1; induction n2 as [|n2 IH]; intros c B; simpl; [tauto|].
  intros (_ & _ & _ & H); apply IH; assumption.
Qed.

Lemma chain_ok_upper : forall n1 n2 c B,
  chain_ok (n2 + n1) c B -> chain_ok n2 c (rspine n2 c :: B).
Proof.
  intros n1; induction n2 as [|n2 IH]; intros c B; simpl.
  - intros _; left; reflexivity.
  - intros (H1 & H2 & H3 & H4). split; [|split; [|split]].
    + intros [E|E]; [|contradiction]. pose proof (rspine_le n2 (2 * c + 1)); lia.
    + right; assumption.
    + assumption.
    + apply IH; assumption.
Qed.

Lemma chain_ok_under : forall n c x B, x < c -> chain_ok n c B -> chain_ok n c (x :: B).
Proof.
  induction n as [|n IH]; intros c x B Hx; simpl.
  - intros H; right; assumption.
  - intros (H1 & H2 & H3 & H4). split; [|split; [|split]].
    + intros [E|E]; [lia|contradiction].
    + right; assumption.
    + assumption.
    + apply IH; [lia|assumption].
Qed.

Lemma stored_inner : forall v, 1 <= v < 2 ^ h ->
  tpreds h v <> [] /\ tpreds h v = [2 * v; 2 * v + 1].
Proof.
  intros v Hv.
  assert (Hs : tpreds h v <> []) by (apply tpreds_stored; rewrite Nat.pow_succ_r'; lia).
  split; [assumption|].
  destruct (tpreds_cases h v Hs) as [_ [[_ Ep]|[Hge _]]]; [assumption|lia].
Qed.

(* [chainable n p t]: with p pebbles to spare, t moves leave a pebble on
   the top of a chain of n spine nodes and the rest of the board as it
   was. *)
Definition chainable (n p t : nat) : Prop :=
  forall sp c B, chain_ok n c B -> tidy B -> length B + p <= sp ->
  treach sp B (c :: B) t.

Lemma chainable_more : forall n p t p' t',
  chainable n p t -> p <= p' -> t <= t' -> chainable n p' t'.
Proof.
  intros n p t p' t' H Hp Ht sp c B Hc HB Hl.
  eapply treach_weaken; [apply H; [assumption|assumption|lia]|assumption].
Qed.

Lemma chainable_one : chainable 1 1 1.
Proof.
  intros sp c B Hc HB Hl. simpl in Hc. destruct Hc as (H1 & H2 & H3 & H4).
  destruct (stored_inner c H3) as [Hs Ep].
  apply treach_place; [assumption|assumption| |lia].
  intros u Hu; rewrite Ep in Hu; right. destruct Hu as [<-|[<-|[]]]; assumption.
Qed.

(* The halving step: go up the lower part, then the upper part from
   there, then take the lower part back. *)
Lemma chainable_split : forall n1 n2 p t1 t2, 1 <= n1 -> 1 <= n2 ->
  chainable n1 p t1 -> chainable n2 p t2 -> chainable (n2 + n1) (S p) (2 * t1 + t2).
Proof.
  intros n1 n2 p t1 t2 Hn1 Hn2 K1 K2 sp c B Hc HB Hl.
  pose proof (chain_ok_lower _ _ _ _ Hc) as Hlow.
  pose proof (chain_ok_upper _ _ _ _ Hc) as Hup.
  pose proof (rspine_lt n2 c Hn2) as Hcc.
  destruct (chain_ok_top (n2 + n1) c B ltac:(lia) Hc) as [Hc1 Hc2].
  destruct (chain_ok_top _ _ _ Hn1 Hlow) as [Hm1 Hm2].
  remember (rspine n2 c) as c' eqn:Ec'. clear Ec'.
  assert (HB1 : tidy (c' :: B)).
  { apply tidy_cons; [assumption|assumption|apply stored_inner; assumption]. }
  assert (HB2 : tidy (c :: B)).
  { apply tidy_cons; [assumption|assumption|apply stored_inner; assumption]. }
  assert (R1 : treach sp B (c' :: B) t1) by (apply K1; [assumption|assumption|lia]).
  assert (R2 : treach sp (c' :: B) (c :: c' :: B) t2).
  { apply K2; [assumption|assumption|simpl; lia]. }
  assert (R3 : treach sp (c :: B) (c' :: c :: B) t1).
  { apply K1; [apply chain_ok_under; assumption|assumption|simpl; lia]. }
  apply treach_back in R3; [|assumption|simpl; lia].
  eapply treach_weaken.
  - eapply treach_trans; [eapply treach_trans; [exact R1|exact R2]|].
    eapply treach_same; [apply sameb_swap|apply sameb_refl|exact R3].
  - lia.
Qed.

(* A chain of at most 2^q nodes is climbed with q + 1 pebbles in 3^q
   moves. *)
Lemma bennett_chain : forall q n, 1 <= n <= 2 ^ q -> chainable n (q + 1) (3 ^ q).
Proof.
  induction q as [|q IH]; intros n Hn.
  - rewrite Nat.pow_0_r in Hn. assert (n = 1) by lia; subst n. exact chainable_one.
  - rewrite Nat.pow_succ_r' in Hn.
    pose proof (Nat.pow_nonzero 2 q ltac:(lia)) as Hpos.
    destruct (le_lt_dec n (2 ^ q)) as [Hs|Hb].
    + eapply chainable_more; [apply IH; lia|lia|].
      rewrite Nat.pow_succ_r'; lia.
    + replace n with ((n - 2 ^ q) + 2 ^ q) by lia.
      eapply chainable_more.
      * apply (chainable_split (2 ^ q) (n - 2 ^ q) (q + 1) (3 ^ q) (3 ^ q));
          [lia|lia|apply IH; lia|apply IH; lia].
      * lia.
      * rewrite Nat.pow_succ_r'; lia.
Qed.

(* [clear_of j v C]: the board C holds no node of the j levels from v
   down. *)
Definition clear_of (j v : nat) (C : list nat) : Prop :=
  forall x, In x C -> descb j v x = false.

Lemma descb_ge : forall k v x, descb k v x = true -> v <= x.
Proof.
  intros k v x H; apply descb_spec in H as [j [_ <-]].
  pose proof (div_pow_le x 0 j ltac:(lia)) as P.
  rewrite Nat.pow_0_r, Nat.div_1_r in P; exact P.
Qed.

Lemma at_level_stored : forall j v, at_level h j v -> tpreds h v <> [].
Proof.
  intros j v [d [Hd [Hlo Hhi]]]. apply tpreds_stored.
  pose proof (Nat.pow_nonzero 2 d ltac:(lia)).
  assert (2 ^ S d <= 2 ^ S h) by (apply Nat.pow_le_mono_r; lia). lia.
Qed.

(* What a node with j + 1 levels below it hands to its two children. *)
Lemma frame_step : forall j c C, at_level h (S j) c -> tidy C -> clear_of (S j) c C ->
  at_level h j (2 * c) /\ at_level h j (2 * c + 1) /\ 1 <= c < 2 ^ h /\
  ~ In c C /\ clear_of j (2 * c) C /\ tidy (2 * c :: C) /\
  clear_of j (2 * c + 1) (2 * c :: C).
Proof.
  intros j c C Hl HC Hoff.
  destruct (at_level_children h j c Hl) as (La & Lb & Hc1 & Hc2).
  assert (Hn : ~ In c C).
  { intros Hin; specialize (Hoff c Hin); rewrite descb_self in Hoff; discriminate. }
  assert (Ha : clear_of j (2 * c) C).
  { intros x Hx; apply not_true_is_false; intros D. specialize (Hoff x Hx).
    assert (D' : descb (S j) c x = true) by (apply descb_step; auto). congruence. }
  assert (Hb : clear_of j (2 * c + 1) C).
  { intros x Hx; apply not_true_is_false; intros D. specialize (Hoff x Hx).
    assert (D' : descb (S j) c x = true) by (apply descb_step; auto). congruence. }
  split; [assumption|]. split; [assumption|]. split; [lia|]. split; [assumption|].
  split; [assumption|]. split.
  - apply tidy_cons; [assumption| |eapply at_level_stored; eassumption].
    intros Hin; specialize (Ha _ Hin); rewrite descb_self in Ha; discriminate.
  - intros x [<-|Hx]; [|apply Hb; assumption].
    apply not_true_is_false; intros D.
    apply (descb_apart j c (2 * c)); [lia|apply descb_self|exact D].
Qed.

(* The same with the node itself on the board. *)
Lemma frame_top : forall j c C, at_level h (S j) c -> tidy C -> clear_of (S j) c C ->
  tidy (c :: C) /\ clear_of j (2 * c) (c :: C) /\ tidy (2 * c :: c :: C) /\
  clear_of j (2 * c + 1) (2 * c :: c :: C).
Proof.
  intros j c C Hl HC Hoff.
  destruct (frame_step j c C Hl HC Hoff) as (La & Lb & Hc & Hn & Ha & Ht & Hb).
  assert (Htc : tidy (c :: C)).
  { apply tidy_cons; [assumption|assumption|eapply at_level_stored; eassumption]. }
  split; [assumption|]. split; [|split].
  - intros x [<-|Hx]; [|apply Ha; assumption].
    apply not_true_is_false; intros D; apply descb_ge in D; lia.
  - apply tidy_cons; [assumption| |eapply at_level_stored; eassumption].
    intros [E|Hin]; [lia|]. specialize (Ha _ Hin); rewrite descb_self in Ha; discriminate.
  - intros x [<-|[<-|Hx]].
    + apply Hb; left; reflexivity.
    + apply not_true_is_false; intros D; apply descb_ge in D; lia.
    + apply Hb; right; assumption.
Qed.

(* [cleanable j v room n]: whatever else is on the board, so long as it
   is none of the j levels from v down and leaves [room] pebbles free,
   at most n moves and no merge put a pebble on v and leave the rest of
   the board as it was. *)
Definition cleanable (j v room n : nat) : Prop :=
  forall sp C, tidy C -> clear_of j v C -> length C + room <= sp ->
  treach sp C (v :: C) n.

(* The same of every node with j levels below it in the tree. *)
Definition level_clean (j room n : nat) : Prop :=
  forall v, at_level h j v -> cleanable j v room n.

Lemma clean_more : forall j room n room' n',
  level_clean j room n -> room <= room' -> n <= n' -> level_clean j room' n'.
Proof.
  intros j room n room' n' H Hr Hn v Hv sp C HC Hoff Hl.
  eapply treach_weaken; [apply (H v Hv); [assumption|assumption|lia]|assumption].
Qed.

(* A leaf is one placement. *)
Lemma a_leaf_is_one_move : level_clean 0 1 1.
Proof.
  intros v Hv sp C HC Hoff Hl.
  assert (Hs : tpreds h v <> []) by (eapply at_level_stored; eassumption).
  pose proof (at_level_leaf h v Hv) as Hge.
  destruct (tpreds_cases h v Hs) as [_ [[Hlt _]|[_ Ep]]]; [lia|].
  apply treach_place; [assumption| | |lia].
  - intros Hin; specialize (Hoff v Hin); rewrite descb_self in Hoff; discriminate.
  - intros u Hu; rewrite Ep in Hu; destruct Hu as [<-|[]]; left; reflexivity.
Qed.

(* The board after the walk down m steps of the spine from c: the left
   child at every step, and the node where the walk stops. *)
Fixpoint spineB (m c : nat) (C : list nat) : list nat :=
  match m with
  | 0 => c :: C
  | S m' => spineB m' (2 * c + 1) (2 * c :: C)
  end.

(* The moves of the heights k, k + 1, ..., k + m - 1 added up. *)
Fixpoint tsum (T : nat -> nat) (k m : nat) : nat :=
  match m with
  | 0 => 0
  | S m' => T (k + m') + tsum T k m'
  end.

Lemma spineB_in : forall m c C x, In x (spineB m c C) <-> In x (spineB m c []) \/ In x C.
Proof.
  induction m as [|m IH]; intros c C x; simpl.
  - tauto.
  - rewrite (IH (2 * c + 1) (2 * c :: C)), (IH (2 * c + 1) [2 * c]); simpl; tauto.
Qed.

Lemma spineB_new : forall m c C x, In x (spineB m c C) -> In x C \/ c <= x.
Proof.
  induction m as [|m IH]; intros c C x; simpl.
  - intros [<-|Hx]; [right; lia|left; assumption].
  - intros Hx; destruct (IH _ _ _ Hx) as [[<-|Hin]|Hge]; [right; lia|left; assumption|right; lia].
Qed.

Lemma spine_board : forall k m c C,
  at_level h (k + m) c -> tidy C -> clear_of (k + m) c C ->
  tidy (spineB m c C) /\ length (spineB m c C) = S m + length C /\
  chain_ok m c (spineB m c C).
Proof.
  intros k; induction m as [|m IH]; intros c C Hl HC Hoff.
  - replace (k + 0) with k in * by lia. simpl.
    split; [|split; [reflexivity|left; reflexivity]].
    apply tidy_cons; [assumption| |eapply at_level_stored; eassumption].
    intros Hin; specialize (Hoff c Hin); rewrite descb_self in Hoff; discriminate.
  - replace (k + S m) with (S (k + m)) in * by lia.
    destruct (frame_step _ _ _ Hl HC Hoff) as (La & Lb & Hc & Hn & Ha & Ht & Hb).
    destruct (IH (2 * c + 1) (2 * c :: C) Lb Ht Hb) as (H1 & H2 & H3).
    simpl. split; [assumption|]. split; [rewrite H2; simpl; lia|].
    split; [|split; [|split; [assumption|assumption]]].
    + intros Hin; apply spineB_new in Hin.
      destruct Hin as [[E|Hin]|Hge]; [lia|contradiction|lia].
    + apply spineB_in; right; left; reflexivity.
Qed.

(* The walk down the spine. *)
Lemma spine_down : forall k d T Tk, level_clean k (k + d) Tk ->
  forall m, (forall i, k <= i < k + m -> level_clean i (i + d + 1) (T i)) ->
  forall c sp C, at_level h (k + m) c -> tidy C -> clear_of (k + m) c C ->
  length C + (k + m + d) <= sp ->
  treach sp C (spineB m c C) (tsum T k m + Tk).
Proof.
  intros k d T Tk Hk; induction m as [|m IH]; intros HT c sp C Hl HC Hoff Hlen.
  - replace (k + 0) with k in * by lia. simpl.
    apply (Hk c Hl); [assumption|assumption|lia].
  - replace (k + S m) with (S (k + m)) in * by lia.
    destruct (frame_step _ _ _ Hl HC Hoff) as (La & Lb & Hc & Hn & Ha & Ht & Hb).
    simpl. eapply treach_weaken.
    + apply (treach_trans sp C (2 * c :: C) (spineB m (2 * c + 1) (2 * c :: C))
               (T (k + m)) (tsum T k m + Tk)).
      * apply (HT (k + m) ltac:(lia) (2 * c) La); [assumption|assumption|lia].
      * apply IH; [intros i Hi; apply HT; lia|exact Lb|assumption|assumption|simpl; lia].
    + lia.
Qed.

(* The spine step.  Take a node with k + m levels below it and walk m
   steps down its right spine.  Going down, clean the left child at
   every step and then the node where the walk stops, which has k levels
   below it.  With those m + 1 pebbles held, climb the chain of the m
   spine nodes to leave a pebble on the top.  Then take the walk back
   with the top held.  Counting the pebbles held elsewhere at each
   point: a subtree of a height i from k up to k + m - 1 has to be
   cleaned in i + d + 1 pebbles, the one of height k where the walk
   stops in k + d, and the chain climbed in k + d.  The whole then fits
   in k + m + d + 1 pebbles, and its moves are twice those of the walk
   down and the t moves of the chain. *)
Theorem a_spine_step_with_its_chain : forall k d m T Tk p t,
  level_clean k (k + d) Tk ->
  (forall i, k <= i < k + m -> level_clean i (i + d + 1) (T i)) ->
  chainable m p t -> 1 <= m -> p <= k + d ->
  level_clean (k + m) (k + m + d + 1) (2 * tsum T k m + 2 * Tk + t).
Proof.
  intros k d m T Tk p t Hk HT Hch Hm Hp v Hl sp C HC Hoff Hlen.
  destruct m as [|m]; [lia|].
  replace (k + S m) with (S (k + m)) in * by lia.
  destruct (frame_step _ _ _ Hl HC Hoff) as (La & Lb & Hc & Hn & Ha & Ht & Hb).
  destruct (frame_top _ _ _ Hl HC Hoff) as (Htv & Hav & Htt & Hbv).
  destruct (spine_board k m (2 * v + 1) (2 * v :: C) Lb Ht Hb) as (HtB & HlB & HcB).
  assert (R1 : treach sp C (2 * v :: C) (T (k + m))).
  { apply (HT (k + m) ltac:(lia) (2 * v) La); [assumption|assumption|lia]. }
  assert (R2 : treach sp (2 * v :: C) (spineB m (2 * v + 1) (2 * v :: C)) (tsum T k m + Tk)).
  { apply (spine_down k d T Tk Hk m);
      [intros i Hi; apply HT; lia|exact Lb|assumption|assumption|simpl; lia]. }
  assert (R4 : treach sp (2 * v :: v :: C) (spineB m (2 * v + 1) (2 * v :: v :: C))
                 (tsum T k m + Tk)).
  { apply (spine_down k d T Tk Hk m);
      [intros i Hi; apply HT; lia|exact Lb|assumption|assumption|simpl; lia]. }
  apply treach_back in R4; [|assumption|simpl; lia].
  assert (R5 : treach sp (v :: C) (2 * v :: v :: C) (T (k + m))).
  { apply (HT (k + m) ltac:(lia) (2 * v) La); [assumption|assumption|simpl; lia]. }
  apply treach_back in R5; [|assumption|simpl; lia].
  remember (spineB m (2 * v + 1) (2 * v :: C)) as B eqn:EB.
  assert (R3 : treach sp B (v :: B) t).
  { apply Hch; [|assumption|rewrite HlB; simpl; lia].
    simpl. split; [|split; [|split; [lia|assumption]]].
    - rewrite EB; intros Hin; apply spineB_new in Hin.
      destruct Hin as [[E|Hin]|Hge]; [lia|contradiction|lia].
    - rewrite EB; apply spineB_in; right; left; reflexivity. }
  eapply treach_weaken.
  - eapply treach_trans; [eapply treach_trans; [eapply treach_trans;
      [eapply treach_trans; [exact R1|exact R2]|exact R3]|]|exact R5].
    eapply treach_same; [|apply sameb_refl|exact R4].
    intros x; rewrite EB, (spineB_in m (2 * v + 1) (2 * v :: v :: C)).
    simpl; rewrite (spineB_in m (2 * v + 1) (2 * v :: C)); simpl; tauto.
  - simpl; lia.
Qed.

(* The spine step with the chain climbed by halving.  If every subtree
   of a height i from k up to k + m - 1 is cleaned in i + d + 1 pebbles,
   one of height k also in k + d, and m is at most 2^q with q + 1 at
   most k + d, then every subtree of height k + m is cleaned in
   k + m + d + 1 pebbles, in twice the moves of all of those heights
   added up, twice the moves of height k again, and 3^q more. *)
Theorem a_spine_step_cleans_a_taller_tree : forall k d m q T Tk,
  1 <= m <= 2 ^ q -> q + 1 <= k + d ->
  level_clean k (k + d) Tk ->
  (forall i, k <= i < k + m -> level_clean i (i + d + 1) (T i)) ->
  level_clean (k + m) (k + m + d + 1) (2 * tsum T k m + 2 * Tk + 3 ^ q).
Proof.
  intros k d m q T Tk Hm Hq Hk HT.
  apply (a_spine_step_with_its_chain k d m T Tk (q + 1) (3 ^ q));
    [assumption|assumption|apply bennett_chain; assumption|lia|lia].
Qed.

(* Height one: three pebbles and five moves. *)
Lemma height_one : level_clean 1 3 5.
Proof.
  apply (a_spine_step_with_its_chain 0 1 1 (fun _ => 1) 1 1 1).
  - exact a_leaf_is_one_move.
  - intros i Hi. assert (i = 0) by lia; subst i.
    eapply clean_more; [exact a_leaf_is_one_move|lia|lia].
  - exact chainable_one.
  - lia.
  - lia.
Qed.

(* The short chains, split by hand. *)
Lemma chainable_two : chainable 2 2 3.
Proof. exact (chainable_split 1 1 1 1 1 ltac:(lia) ltac:(lia) chainable_one chainable_one). Qed.

Lemma chainable_three : chainable 3 3 5.
Proof.
  apply (chainable_split 1 2 2 1 3); [lia|lia| |exact chainable_two].
  eapply chainable_more; [exact chainable_one|lia|lia].
Qed.

Lemma chainable_four : chainable 4 3 9.
Proof. exact (chainable_split 2 2 2 3 3 ltac:(lia) ltac:(lia) chainable_two chainable_two). Qed.

(* The moves of the heights one to five. *)
Definition small_T (j : nat) : nat :=
  match j with
  | 1 => 5
  | 2 => 21
  | 3 => 65
  | 4 => 197
  | 5 => 595
  | _ => 0
  end.

(* Heights two to five: three pebbles more than the height.  The walk
   stops at height one, and the chain of at most four nodes is climbed
   with three pebbles. *)
Lemma small_levels : forall j, 2 <= j <= 5 -> level_clean j (j + 3) (small_T j).
Proof.
  assert (H2 : level_clean 2 5 21).
  { apply (a_spine_step_with_its_chain 1 2 1 small_T 5 1 1);
      [exact height_one| |exact chainable_one|lia|lia].
    intros i Hi. assert (i = 1) by lia; subst i.
    eapply clean_more; [exact height_one|lia|simpl; lia]. }
  assert (H3 : level_clean 3 6 65).
  { apply (a_spine_step_with_its_chain 1 2 2 small_T 5 2 3);
      [exact height_one| |exact chainable_two|lia|lia].
    intros i Hi. assert (E : i = 1 \/ i = 2) by lia. destruct E as [->| ->].
    - eapply clean_more; [exact height_one|lia|simpl; lia].
    - eapply clean_more; [exact H2|lia|simpl; lia]. }
  assert (H4 : level_clean 4 7 197).
  { apply (a_spine_step_with_its_chain 1 2 3 small_T 5 3 5);
      [exact height_one| |exact chainable_three|lia|lia].
    intros i Hi. assert (E : i = 1 \/ i = 2 \/ i = 3) by lia. destruct E as [->|[->| ->]].
    - eapply clean_more; [exact height_one|lia|simpl; lia].
    - eapply clean_more; [exact H2|lia|simpl; lia].
    - eapply clean_more; [exact H3|lia|simpl; lia]. }
  assert (H5 : level_clean 5 8 595).
  { apply (a_spine_step_with_its_chain 1 2 4 small_T 5 3 9);
      [exact height_one| |exact chainable_four|lia|lia].
    intros i Hi. assert (E : i = 1 \/ i = 2 \/ i = 3 \/ i = 4) by lia.
    destruct E as [->|[->|[->| ->]]].
    - eapply clean_more; [exact height_one|lia|simpl; lia].
    - eapply clean_more; [exact H2|lia|simpl; lia].
    - eapply clean_more; [exact H3|lia|simpl; lia].
    - eapply clean_more; [exact H4|lia|simpl; lia]. }
  intros j Hj. assert (E : j = 2 \/ j = 3 \/ j = 4 \/ j = 5) by lia.
  destruct E as [->|[->|[->| ->]]]; assumption.
Qed.

(* The tall trees.  The walk stops at height five, which is cleaned with
   eight pebbles, and the chain is climbed with eight pebbles, which is
   enough for up to 128 spine nodes.  A chain of m nodes is climbed in
   at most 3^(m - 1) moves. *)
Lemma long_chain : forall m, 1 <= m <= 128 -> chainable m 8 (3 ^ (m - 1)).
Proof.
  intros m Hm. destruct (le_lt_dec m 8) as [Hs|Hb].
  - eapply chainable_more; [apply (bennett_chain (m - 1) m)|lia|lia].
    split; [lia|]. pose proof (Nat.pow_gt_lin_r 2 (m - 1) ltac:(lia)). lia.
  - eapply chainable_more; [apply (bennett_chain 7 m)|lia|].
    + split; [lia|]. change (2 ^ 7) with 128. lia.
    + apply Nat.pow_le_mono_r; lia.
Qed.

(* The moves of the tall trees: 595 at height five, and at most
   3^n * (2381 + n) at height 6 + n.  Each height takes twice the moves
   of all the heights below it down to five, twice those of height five
   again, and the moves of its chain. *)
Definition big_count (n : nat) : nat :=
  match n with
  | 0 => 595
  | S n' => 3 ^ n' * (2381 + n')
  end.

Definition big_T (j : nat) : nat := big_count (j - 5).

Lemma big_T_at : forall n, big_T (5 + n) = big_count n.
Proof. intros n; unfold big_T; f_equal; lia. Qed.

Lemma big_arith : forall a X n K c, 2 * a + c + X <= X * (K + n) ->
  2 * (X * (K + n) + a) + c + 3 * X <= 3 * X * (K + S n).
Proof.
  intros a X n K c H.
  replace (3 * X * (K + S n)) with (3 * (X * (K + n)) + 3 * X) by lia.
  remember (X * (K + n)) as Y eqn:EY. clear EY. lia.
Qed.

Lemma big_sum : forall n, 2 * tsum big_T 5 (S n) + 2 * 595 + 3 ^ n <= big_count (S n).
Proof.
  induction n as [|n IH].
  - cbn [tsum]. rewrite big_T_at. cbn [big_count]. rewrite Nat.pow_0_r. lia.
  - cbn [tsum] in *. rewrite !big_T_at in *. cbn [big_count] in *.
    rewrite Nat.pow_succ_r'. apply big_arith. exact IH.
Qed.

Lemma tall_levels : forall n, n <= 128 ->
  forall i, 5 <= i <= 5 + n -> level_clean i (i + 4) (big_T i).
Proof.
  assert (H5 : level_clean 5 8 595) by (apply (small_levels 5); lia).
  induction n as [|n IH]; intros Hn i Hi.
  - assert (i = 5) by lia; subst i.
    eapply clean_more; [exact H5|lia|apply Nat.le_refl].
  - destruct (le_lt_dec i (5 + n)) as [Hs|Hb]; [apply IH; lia|].
    assert (i = 5 + S n) by lia; subst i.
    eapply clean_more.
    + apply (a_spine_step_with_its_chain 5 3 (S n) big_T 595 8 (3 ^ n)).
      * exact H5.
      * intros i Hi'. eapply clean_more; [apply IH; lia|lia|apply Nat.le_refl].
      * replace (3 ^ n) with (3 ^ (S n - 1)) by (f_equal; lia). apply long_chain; lia.
      * lia.
      * lia.
    + lia.
    + rewrite big_T_at. apply big_sum.
Qed.

(* A board that holds the node 1 and nothing else is the list [1]. *)
Lemma only_one : forall D, NoDup D -> sameb D [1] -> D = [1].
Proof.
  intros D HN HS. destruct D as [|a [|b D]].
  - destruct (proj2 (HS 1) (or_introl eq_refl)).
  - destruct (proj1 (HS a) (or_introl eq_refl)) as [E|[]]. congruence.
  - exfalso.
    assert (Ea : a = 1) by (destruct (proj1 (HS a) (or_introl eq_refl)) as [E|[]]; congruence).
    assert (Eb : b = 1).
    { destruct (proj1 (HS b) (or_intror (or_introl eq_refl))) as [E|[]]; congruence. }
    subst. inversion HN as [|? ? Hna _]; apply Hna; left; reflexivity.
Qed.

(* Cleaning the top level is a play from the empty board to the root. *)
Lemma root_done : forall room n, level_clean h room n ->
  exists ms, gplay (tpreds h) room [] ms 0 [1] /\ length ms <= n.
Proof.
  intros room n H.
  assert (HT : tidy []) by (split; [constructor|intros x []]).
  assert (HO : clear_of h 1 []) by (intros x []).
  destruct (H 1 (root_level h) room [] HT HO ltac:(simpl; lia) [] (NoDup_nil _) (sameb_refl _))
    as (ms & D0 & P & L & S).
  pose proof (gplay_nodup _ _ _ _ _ _ P (NoDup_nil _)) as HN.
  rewrite (only_one D0 HN S) in P. exists ms; split; assumption.
Qed.

(* Heights two to five: three pebbles more than the height and at most
   three times three to the height in moves. *)
Theorem a_small_tree_is_done_without_a_merge : 2 <= h <= 5 ->
  exists ms, gplay (tpreds h) (h + 3) [] ms 0 [1] /\ length ms <= 3 * 3 ^ h.
Proof.
  intros Hh. destruct (root_done (h + 3) (small_T h) (small_levels h Hh)) as [ms [P L]].
  exists ms; split; [assumption|].
  apply (Nat.le_trans _ _ _ L).
  assert (E : h = 2 \/ h = 3 \/ h = 4 \/ h = 5) by lia.
  destruct E as [E|[E|[E|E]]]; rewrite E; apply Nat.leb_le; reflexivity.
Qed.

(* Heights six to 133: four pebbles more than the height, with the moves
   counted out. *)
Theorem a_tall_tree_is_done_in_this_many_moves : 6 <= h <= 133 ->
  exists ms, gplay (tpreds h) (h + 4) [] ms 0 [1] /\
    length ms <= 3 ^ (h - 6) * (2375 + h).
Proof.
  intros Hh.
  destruct (root_done (h + 4) (big_T h)) as [ms [P L]].
  { apply (tall_levels (h - 5)); lia. }
  exists ms; split; [assumption|].
  apply (Nat.le_trans _ _ _ L). unfold big_T.
  replace (h - 5) with (S (h - 6)) by lia. cbn [big_count].
  apply Nat.mul_le_mono_l; lia.
Qed.

(* The same in round numbers: at most four times three to the height in
   moves. *)
Theorem a_tree_is_done_without_a_merge_in_about_three_to_its_height : 6 <= h <= 133 ->
  exists ms, gplay (tpreds h) (h + 4) [] ms 0 [1] /\ length ms <= 4 * 3 ^ h.
Proof.
  intros Hh. destruct (a_tall_tree_is_done_in_this_many_moves Hh) as [ms [P L]].
  exists ms; split; [assumption|].
  apply (Nat.le_trans _ _ _ L).
  replace (3 ^ h) with (3 ^ 6 * 3 ^ (h - 6)) by (rewrite <- Nat.pow_add_r; f_equal; lia).
  change (3 ^ 6) with 729.
  assert (Hb : 3 ^ (h - 6) * (2375 + h) <= 3 ^ (h - 6) * 2916).
  { apply Nat.mul_le_mono_l; lia. }
  lia.
Qed.

End TreeSpine.

(* The first trees, with the moves counted out. *)
Theorem the_first_trees_without_a_merge :
  (exists ms, gplay (tpreds 0) 1 [] ms 0 [1] /\ length ms <= 1) /\
  (exists ms, gplay (tpreds 1) 3 [] ms 0 [1] /\ length ms <= 5) /\
  (exists ms, gplay (tpreds 2) 5 [] ms 0 [1] /\ length ms <= 21) /\
  (exists ms, gplay (tpreds 3) 6 [] ms 0 [1] /\ length ms <= 65) /\
  (exists ms, gplay (tpreds 4) 7 [] ms 0 [1] /\ length ms <= 197) /\
  (exists ms, gplay (tpreds 5) 8 [] ms 0 [1] /\ length ms <= 595).
Proof.
  split; [exact (root_done 0 1 1 (a_leaf_is_one_move 0))|].
  split; [exact (root_done 1 3 5 (height_one 1))|].
  split; [exact (root_done 2 5 21 (small_levels 2 2 ltac:(lia)))|].
  split; [exact (root_done 3 6 65 (small_levels 3 3 ltac:(lia)))|].
  split; [exact (root_done 4 7 197 (small_levels 4 4 ltac:(lia)))|].
  exact (root_done 5 8 595 (small_levels 5 5 ltac:(lia))).
Qed.

(* ------------------------------------------------------------------ *)
(* Assumption audit.                                                   *)
(* ------------------------------------------------------------------ *)

(* ------------------------------------------------------------------ *)
(* Part 22. The numbers read off the price list.                       *)
(* The time law says the fewest ticks are the cheapest prices on one   *)
(* list.  Here the list is worked out and the numbers are read off it. *)
(* ------------------------------------------------------------------ *)

(* T ticks are the fewest that hold square n with S pennies and at most M marks. *)
Definition the_fewest_ticks_are (S M n T : nat) : Prop :=
  (forall ms M0 c', play S [] ms M0 c' -> M0 <= M -> In n c' -> T <= length ms) /\
  (exists ms M0 c', play S [] ms M0 c' /\ M0 <= M /\ In n c' /\ length ms = T).

Lemma read_off_the_list : forall p M n, 1 <= n <= length (tprices (S p) M) ->
  the_fewest_ticks_are (S p) M n (psum (tprices (S p) M) n).
Proof.
  intros p M n Hn. destruct (the_fewest_ticks_are_the_cheapest_prices p M n) as [Hlow Hup]. split.
  - intros ms M0 c' P HM Hin. exact (proj2 (Hlow ms M0 c' P HM Hin)).
  - exact (Hup Hn).
Qed.

Ltac off_the_list p M n :=
  match goal with
  | |- the_fewest_ticks_are _ _ _ ?T =>
      replace T with (psum (tprices (S p) M) n) by (vm_compute; reflexivity);
      apply (read_off_the_list p M n); split; [lia | vm_compute; lia]
  end.

(* With no marks the fewest ticks to the wall, for two to seven pennies. *)
Theorem the_fewest_ticks_to_the_wall :
  the_fewest_ticks_are 2 0 3 4 /\ the_fewest_ticks_are 3 0 7 13 /\ the_fewest_ticks_are 4 0 15 38 /\
  the_fewest_ticks_are 5 0 31 109 /\ the_fewest_ticks_are 6 0 63 302 /\ the_fewest_ticks_are 7 0 127 833.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - off_the_list 1 0 3.
  - off_the_list 2 0 7.
  - off_the_list 3 0 15.
  - off_the_list 4 0 31.
  - off_the_list 5 0 63.
  - off_the_list 6 0 127.
Qed.

(* The last square, the wall itself, costs 4, 6, 10, 14 and 22 ticks for three to seven pennies: these are
   the fewest ticks to the square before the wall. *)
Theorem the_last_square_costs :
  the_fewest_ticks_are 3 0 6 (13 - 4) /\ the_fewest_ticks_are 4 0 14 (38 - 6) /\
  the_fewest_ticks_are 5 0 30 (109 - 10) /\ the_fewest_ticks_are 6 0 62 (302 - 14) /\
  the_fewest_ticks_are 7 0 126 (833 - 22).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - off_the_list 2 0 6.
  - off_the_list 3 0 14.
  - off_the_list 4 0 30.
  - off_the_list 5 0 62.
  - off_the_list 6 0 126.
Qed.

(* Six pennies reach square 60 in 264 ticks with no marks and in 114 with eight. *)
Theorem six_pennies_to_square_sixty :
  the_fewest_ticks_are 6 0 60 264 /\ the_fewest_ticks_are 6 8 60 114.
Proof. split; [off_the_list 5 0 60 | off_the_list 5 8 60]. Qed.

(* ---------- Bennett's count ---------- *)

Lemma list_sum_perm : forall l l', Permutation l l' -> list_sum l = list_sum l'.
Proof. intros l l' H. induction H; simpl; lia. Qed.

Lemma psum_all : forall l, psum l (length l) = list_sum l.
Proof. intro l. unfold psum. rewrite firstn_all. reflexivity. Qed.

(* One more penny at most triples what the far square of its list costs. *)
Lemma a_list_at_most_triples : forall p, list_sum (prices (S (S p))) <= 3 * list_sum (prices (S p)).
Proof.
  intro p. destruct (the_rule_that_builds_a_price_list p) as [Hrule Hlen].
  set (A := prices (S p)) in *. set (P2 := prices (S (S p))) in *.
  assert (HlenP2 : length P2 = 2 ^ S p) by apply prices_length.
  assert (HA : rising A) by apply prices_rising.
  assert (HP2 : rising P2) by apply prices_rising.
  assert (HZ : rising (zipadd P2 A)) by (apply zipadd_rising; assumption).
  assert (HlenZ : length (zipadd P2 A) = length A).
  { rewrite zipadd_length, HlenP2, Hlen. simpl. lia. }
  assert (Hsum : list_sum P2 = list_sum (zipadd P2 A) + list_sum A).
  { rewrite Hrule at 1. rewrite (list_sum_perm _ _ (mrg_perm (zipadd P2 A) A)), list_sum_app. reflexivity. }
  assert (HsumZ : list_sum (zipadd P2 A) = psum P2 (length A) + list_sum A).
  { rewrite <- (psum_all (zipadd P2 A)), HlenZ, (zipadd_psum P2 A (length A)), psum_all; [reflexivity | | lia].
    rewrite HlenP2, Hlen. simpl. lia. }
  assert (Hhalf : psum P2 (length A) <= list_sum A).
  { pose proof (mrg_cheapest (zipadd P2 A) A HZ HA 0 (length A) ltac:(lia) ltac:(lia)) as H.
    rewrite <- Hrule in H. rewrite Nat.add_0_l, psum_zero, psum_all in H. exact H. }
  lia.
Qed.

Lemma a_list_costs_at_most_bennetts : forall p, list_sum (prices (S p)) <= 3 ^ p.
Proof.
  induction p as [|p IH]; [simpl; lia|].
  pose proof (a_list_at_most_triples p). rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma the_wall_costs_the_whole_list : forall p,
  the_fewest_ticks_are (S (S p)) 0 (2 ^ S (S p) - 1) (list_sum (stack (S (S p)))).
Proof.
  intro p.
  assert (Hlen : length (tprices (S (S p)) 0) = 2 ^ S (S p) - 1).
  { pose proof (the_price_list_is_as_long_as_the_wall p 0). lia. }
  assert (Hsum : psum (tprices (S (S p)) 0) (2 ^ S (S p) - 1) = list_sum (stack (S (S p)))).
  { rewrite <- Hlen, psum_all.
    destruct (the_price_list_is_the_lists_sorted_together (S p) 0) as [_ HP].
    rewrite (list_sum_perm _ _ HP). simpl. rewrite app_nil_r. reflexivity. }
  rewrite <- Hsum. apply read_off_the_list. rewrite Hlen.
  assert (2 <= 2 ^ S (S p)) by (rewrite !Nat.pow_succ_r'; pose proof (Nat.pow_nonzero 2 p ltac:(lia)); lia).
  lia.
Qed.

(* Bennett's own play takes half of one less than 3 to the S ticks to the wall. That is the fewest for two
   and three pennies, and from four pennies on it is not. *)
Theorem bennetts_count_is_the_fewest_up_to_three_pennies_and_not_from_four_on :
  (the_fewest_ticks_are 2 0 3 4 /\ 2 * 4 + 1 = 3 ^ 2) /\
  (the_fewest_ticks_are 3 0 7 13 /\ 2 * 13 + 1 = 3 ^ 3) /\
  (forall S, 4 <= S -> exists T, the_fewest_ticks_are S 0 (2 ^ S - 1) T /\ 2 * T + 1 < 3 ^ S).
Proof.
  destruct the_fewest_ticks_to_the_wall as (H2 & H3 & _).
  split; [split; [exact H2 | reflexivity]|]. split; [split; [exact H3 | reflexivity]|].
  intros S HS. destruct S as [|[|p]]; [lia | lia|].
  exists (list_sum (stack (Datatypes.S (Datatypes.S p)))). split; [apply the_wall_costs_the_whole_list|].
  assert (Hp : 2 <= p) by lia. clear HS.
  induction p as [|p IH]; [lia|].
  destruct (Nat.eq_dec p 1) as [->|Hne].
  - vm_compute. lia.
  - specialize (IH ltac:(lia)).
    rewrite (stack_S (Datatypes.S (Datatypes.S p))), list_sum_app.
    pose proof (a_list_costs_at_most_bennetts (Datatypes.S (Datatypes.S p))) as Hb.
    rewrite (Nat.pow_succ_r' 3 (Datatypes.S (Datatypes.S p))). lia.
Qed.

(* ---------- a long chain ---------- *)

(* The prices below v on a list. *)
Definition below (v : nat) (l : list nat) : list nat := filter (fun x => x <? v) l.

Lemma below_perm : forall v l l', Permutation l l' -> Permutation (below v l) (below v l').
Proof.
  intros v l l' H. unfold below. induction H as [|x l l' H IH|x y l|l l' l'' H1 IH1 H2 IH2]; simpl.
  - constructor.
  - destruct (x <? v); [constructor|]; exact IH.
  - destruct (x <? v), (y <? v); try apply Permutation_refl. apply perm_swap.
  - exact (Permutation_trans IH1 IH2).
Qed.

Lemma below_app : forall v l l', below v (l ++ l') = below v l ++ below v l'.
Proof. intros. unfold below. apply filter_app. Qed.

Lemma below_copies : forall v B M,
  length (below v (concat (repeat B M))) = M * length (below v B) /\
  list_sum (below v (concat (repeat B M))) = M * list_sum (below v B).
Proof.
  intros v B M. induction M as [|M [IH1 IH2]]; [split; reflexivity|].
  simpl repeat. simpl concat. rewrite below_app, app_length, list_sum_app, IH1, IH2. split; simpl; lia.
Qed.

Lemma psum_at_least : forall v L n, Forall (le v) L -> n <= length L -> v * n <= psum L n.
Proof.
  intros v L. induction L as [|x L IH]; intros n HF Hn.
  - simpl in Hn. assert (n = 0) by lia. subst. rewrite psum_zero. lia.
  - destruct n as [|n]; [rewrite psum_zero; lia|]. rewrite psum_cons.
    inversion HF as [|? ? Hx HF']; subst. simpl in Hn. pose proof (IH n HF' ltac:(lia)). lia.
Qed.

(* On a list that never falls, the n cheapest prices are all the prices below v and then prices of v or more. *)
Lemma the_cheapest_by_count : forall v L n, rising L -> length (below v L) <= n -> n <= length L ->
  list_sum (below v L) + v * (n - length (below v L)) <= psum L n.
Proof.
  intros v L. induction L as [|x L IH]; intros n HL Hc Hn.
  - simpl in *. assert (n = 0) by lia. subst. rewrite psum_zero. lia.
  - unfold below in *. simpl filter in *. destruct (x <? v) eqn:Ex.
    + simpl length in Hc. destruct n as [|n]; [lia|]. rewrite psum_cons. simpl list_sum. simpl length.
      pose proof (IH n (rising_tail x L HL) ltac:(lia) ltac:(simpl in Hn; lia)) as H.
      replace (S n - S (length (filter (fun x0 => x0 <? v) L))) with (n - length (filter (fun x0 => x0 <? v) L)) by lia.
      lia.
    + apply Nat.ltb_ge in Ex.
      assert (HF : Forall (le v) (x :: L)).
      { constructor; [exact Ex|]. apply Forall_forall. intros y Hy. pose proof (rising_head_in x L y HL Hy). lia. }
      assert (E : filter (fun x0 => x0 <? v) L = []).
      { inversion HF as [|? ? _ HF']; subst. clear - HF'. induction L as [|y L IH]; [reflexivity|].
        inversion HF' as [|? ? Hy HF'']; subst. simpl.
        replace (y <? v) with false by (symmetry; apply Nat.ltb_ge; exact Hy). exact (IH HF''). }
      rewrite E. simpl. rewrite Nat.sub_0_r. exact (psum_at_least v (x :: L) n HF Hn).
Qed.

(* What a play pays to hold square n, read off the counts of cheap prices. *)
Lemma a_long_chain_pays : forall p M v n ms M0 c', play (S p) [] ms M0 c' -> M0 <= M -> In n c' ->
  length (below v (stack (S p))) + M * length (below v (raised (prices p))) <= n ->
  list_sum (below v (stack (S p))) + M * list_sum (below v (raised (prices p)))
    + v * (n - (length (below v (stack (S p))) + M * length (below v (raised (prices p))))) <= length ms.
Proof.
  intros p M v n ms M0 c' P HM Hin Hc.
  destruct (the_fewest_ticks_are_the_cheapest_prices p M n) as [Hlow _].
  destruct (Hlow ms M0 c' P HM Hin) as [Hn Hsum].
  destruct (the_price_list_is_the_lists_sorted_together p M) as [Hrise HP].
  pose proof (below_perm v _ _ HP) as HB. rewrite below_app in HB.
  destruct (below_copies v (raised (prices p)) M) as [E1 E2].
  assert (Elen : length (below v (tprices (S p) M)) =
                 length (below v (stack (S p))) + M * length (below v (raised (prices p)))).
  { rewrite (Permutation_length HB), app_length, E1. reflexivity. }
  assert (Esum : list_sum (below v (tprices (S p) M)) =
                 list_sum (below v (stack (S p))) + M * list_sum (below v (raised (prices p)))).
  { rewrite (list_sum_perm _ _ HB), list_sum_app, E2. reflexivity. }
  pose proof (the_cheapest_by_count v (tprices (S p) M) n Hrise ltac:(rewrite Elen; exact Hc) Hn) as H.
  rewrite Elen, Esum in H. lia.
Qed.

(* A chain of a million links played with ten pennies. Allowed two ticks a link, which is the floor of ten
   less than two million, it pays at least 111,105 marks; allowed three, four, six and ten ticks a link it
   pays at least 55,549, 22,467, 11,232 and 5,646. *)
Theorem a_million_links_in_ten_registers : forall ms M0 c',
  play 10 [] ms M0 c' -> In (1000 * 1000) c' ->
  (length ms + 10 <= 2 * (1000 * 1000) -> 111 * 1000 + 105 <= M0) /\
  (length ms <= 3 * (1000 * 1000) -> 55 * 1000 + 549 <= M0) /\
  (length ms <= 4 * (1000 * 1000) -> 22 * 1000 + 467 <= M0) /\
  (length ms <= 6 * (1000 * 1000) -> 11 * 1000 + 232 <= M0) /\
  (length ms <= 10 * (1000 * 1000) -> 5 * 1000 + 646 <= M0).
Proof.
  intros ms M0 c' P Hin.
  assert (A4 : length (below 4 (stack 10)) = 55 /\ list_sum (below 4 (stack 10)) = 100 /\
               length (below 4 (raised (prices 9))) = 9 /\ list_sum (below 4 (raised (prices 9))) = 18)
    by (repeat split; vm_compute; reflexivity).
  assert (A8 : length (below 8 (stack 10)) = 203 /\ list_sum (below 8 (stack 10)) = 748 /\
               length (below 8 (raised (prices 9))) = 43 /\ list_sum (below 8 (raised (prices 9))) = 166)
    by (repeat split; vm_compute; reflexivity).
  assert (A18 : length (below 18 (stack 10)) = 642 /\ list_sum (below 18 (stack 10)) = 5 * 1000 + 710 /\
                length (below 18 (raised (prices 9))) = 164 /\ list_sum (below 18 (raised (prices 9))) = 1536)
    by (repeat split; vm_compute; reflexivity).
  destruct A4 as (a1 & a2 & a3 & a4). destruct A8 as (b1 & b2 & b3 & b4). destruct A18 as (d1 & d2 & d3 & d4).
  refine (conj _ (conj _ (conj _ (conj _ _)))); intro HT.
  - destruct (le_lt_dec (111 * 1000 + 105) M0) as [Hle|Hlt]; [exact Hle|]. exfalso.
    pose proof (a_long_chain_pays 9 (111 * 1000 + 104) 4 (1000 * 1000) ms M0 c' P ltac:(lia) Hin) as H.
    rewrite a1, a2, a3, a4 in H. specialize (H ltac:(lia)). lia.
  - destruct (le_lt_dec (55 * 1000 + 549) M0) as [Hle|Hlt]; [exact Hle|]. exfalso.
    pose proof (a_long_chain_pays 9 (55 * 1000 + 548) 4 (1000 * 1000) ms M0 c' P ltac:(lia) Hin) as H.
    rewrite a1, a2, a3, a4 in H. specialize (H ltac:(lia)). lia.
  - destruct (le_lt_dec (22 * 1000 + 467) M0) as [Hle|Hlt]; [exact Hle|]. exfalso.
    pose proof (a_long_chain_pays 9 (22 * 1000 + 466) 8 (1000 * 1000) ms M0 c' P ltac:(lia) Hin) as H.
    rewrite b1, b2, b3, b4 in H. specialize (H ltac:(lia)). lia.
  - destruct (le_lt_dec (11 * 1000 + 232) M0) as [Hle|Hlt]; [exact Hle|]. exfalso.
    pose proof (a_long_chain_pays 9 (11 * 1000 + 231) 8 (1000 * 1000) ms M0 c' P ltac:(lia) Hin) as H.
    rewrite b1, b2, b3, b4 in H. specialize (H ltac:(lia)). lia.
  - destruct (le_lt_dec (5 * 1000 + 646) M0) as [Hle|Hlt]; [exact Hle|]. exfalso.
    pose proof (a_long_chain_pays 9 (5 * 1000 + 645) 18 (1000 * 1000) ms M0 c' P ltac:(lia) Hin) as H.
    rewrite d1, d2, d3, d4 in H. specialize (H ltac:(lia)). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 23. The wall at the fastest pace, on a tree.                   *)
(* A play on the tree of Part 20 that places every node once, with sp  *)
(* pennies and M marks, has  2 N <= sp (sp + 1) + 2 (sp - 1) M  for    *)
(* the N = 2^(h+1) - 1 nodes of the tree.  By Part 19 every play that  *)
(* reaches the root in 2 N - sp ticks is such a play.  The proof cuts  *)
(* the tree into clumps.  A head is the root, or a node above the      *)
(* leaves that is never lifted free; its clump is the head and the     *)
(* nodes below it down to the next heads.  When a head is placed its   *)
(* clump is down, and so are the heads placed before it, all but the   *)
(* ones lifted for a mark, and a penny outside the clump if there is   *)
(* such a head.  Adding up the room that leaves the clumps gives the   *)
(* wall.                                                               *)
(* ------------------------------------------------------------------ *)

(* [when f ms]: how many moves go by before the first one that f picks
   out, or the length of the play if f picks none. *)
Fixpoint when (f : move -> bool) (ms : list move) : nat :=
  match ms with
  | [] => 0
  | m :: ms' => if f m then 0 else S (when f ms')
  end.

Lemma when_early : forall f a b, existsb f a = true -> when f (a ++ b) < length a.
Proof.
  intros f a b; induction a as [|m a IH]; simpl; [discriminate|].
  destruct (f m); simpl; [lia|]. intros H; specialize (IH H); lia.
Qed.

Lemma when_late : forall f a b, existsb f a = false -> when f (a ++ b) = length a + when f b.
Proof.
  intros f a b; induction a as [|m a IH]; simpl; [reflexivity|].
  destruct (f m); simpl; [discriminate|]. intros H; rewrite (IH H); reflexivity.
Qed.

Lemma when_here : forall f a m b, f m = true -> when f (a ++ m :: b) <= length a.
Proof. intros f a m b H; induction a as [|k a IH]; simpl; [rewrite H; lia|destruct (f k); lia]. Qed.

Lemma when_elsewhere : forall f a m b, f m = false -> when f (a ++ m :: b) <> length a.
Proof. intros f a m b H; induction a as [|k a IH]; simpl; [rewrite H; lia|destruct (f k); lia]. Qed.

(* The move that places v, and the moves that lift it. *)
Definition places (v : nat) (m : move) : bool :=
  match m with Place k => k =? v | _ => false end.

Definition lifts (v : nat) (m : move) : bool :=
  match m with Place _ => false | Unplace k => k =? v | Merge k => k =? v end.

Lemma placed_places : forall v ms, existsb (places v) ms = true <-> In v (placed ms).
Proof.
  intros v ms; induction ms as [|m ms IH]; simpl; [split; [discriminate|tauto]|].
  destruct m as [k|k|k]; simpl; [|exact IH|exact IH].
  rewrite orb_true_iff, Nat.eqb_eq, IH; tauto.
Qed.

Lemma placed_split : forall v ms, In v (placed ms) -> exists a b, ms = a ++ Place v :: b.
Proof.
  intros v ms; induction ms as [|m ms IH]; simpl; [tauto|].
  assert (Hrest : In v (placed ms) -> exists a b, m :: ms = a ++ Place v :: b).
  { intros H; destruct (IH H) as [a [b ->]]; exists (m :: a), b; reflexivity. }
  destruct m as [k|k|k]; simpl; [|exact Hrest|exact Hrest].
  intros [->|H]; [exists [], ms; reflexivity|exact (Hrest H)].
Qed.

(* The nodes lifted for a mark, in the order of the play. *)
Fixpoint marked (ms : list move) : list nat :=
  match ms with
  | [] => []
  | Merge v :: ms' => v :: marked ms'
  | _ :: ms' => marked ms'
  end.

Lemma marked_in : forall v ms, In (Merge v) ms -> In v (marked ms).
Proof.
  intros v ms; induction ms as [|m ms IH]; simpl; [tauto|].
  intros [->|H]; [left; reflexivity|]. destruct m; simpl; auto.
Qed.

(* Two lists joined without a repeat share nothing, and two lists that
   share nothing and have no repeats join without one. *)
Lemma nodup_app_apart : forall (l1 l2 : list nat) x, NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|y l1 IH]; simpl; intros l2 x H Hx1 Hx2; [assumption|].
  inversion H as [|? ? Hy Hrest]; subst.
  destruct Hx1 as [->|Hx1]; [apply Hy, in_or_app; right; assumption|eapply IH; eassumption].
Qed.

Lemma nodup_app_join : forall (l1 l2 : list nat), NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 -> In x l2 -> False) -> NoDup (l1 ++ l2).
Proof.
  intros l1 l2 H1 H2; induction H1 as [|y l1 Hy H1 IH]; simpl; intros Hd; [assumption|].
  constructor.
  - intros Hin; apply in_app_or in Hin as [Hin|Hin]; [contradiction|apply (Hd y); auto].
  - apply IH; intros x Hx; apply Hd; auto.
Qed.

(* The members of l that f picks out: those g picks out too, and the rest. *)
Lemma filter_two_ways : forall (f g : nat -> bool) l,
  length (filter f l) =
  length (filter (fun v => f v && g v) l) + length (filter (fun v => f v && negb (g v)) l).
Proof.
  intros f g l; induction l as [|v l IH]; simpl; [reflexivity|].
  destruct (f v), (g v); simpl; lia.
Qed.

(* A sum grows when no term shrinks and one term grows. *)
Lemma sum_bump : forall (g g' : nat -> nat) y l, In y l -> (forall x, g x <= g' x) -> g y < g' y ->
  list_sum (map g l) < list_sum (map g' l).
Proof.
  intros g g' y l; induction l as [|x l IH]; simpl; intros Hin Hle Hlt; [destruct Hin|].
  assert (Hrest : list_sum (map g l) <= list_sum (map g' l)).
  { clear -Hle; induction l as [|z l IH]; simpl; [lia|]. specialize (Hle z); lia. }
  destruct Hin as [->|Hin]; [lia|]. specialize (IH Hin Hle Hlt). specialize (Hle x). lia.
Qed.

(* If f sends every member of L into hs, the shares of the members of hs
   add up to at least the length of L. *)
Lemma shares_add_up : forall (f : nat -> nat) (hs L : list nat),
  (forall v, In v L -> In (f v) hs) ->
  length L <= list_sum (map (fun x => length (filter (fun v => f v =? x) L)) hs).
Proof.
  intros f hs; induction L as [|v L IH]; intros H; [simpl; lia|].
  specialize (IH (fun u Hu => H u (or_intror Hu))).
  pose proof (sum_bump (fun x => length (filter (fun u => f u =? x) L))
                       (fun x => length (filter (fun u => f u =? x) (v :: L))) (f v) hs
                       (H v (or_introl eq_refl))) as Hb.
  cbv beta in Hb. simpl length at 1.
  assert (H1 : forall x, length (filter (fun u => f u =? x) L) <=
                         length (filter (fun u => f u =? x) (v :: L)))
    by (intros x; simpl; destruct (f v =? x); simpl; lia).
  assert (H2 : length (filter (fun u => f u =? f v) L) <
               length (filter (fun u => f u =? f v) (v :: L)))
    by (simpl; rewrite Nat.eqb_refl; simpl; lia).
  specialize (Hb H1 H2). lia.
Qed.

(* The smaller of s - 1 and k, added up for k from 1 to d: the most the
   clumps of d heads can hold when the k-th of them from the last has at
   most that many nodes. *)
Fixpoint clump_room (s d : nat) : nat :=
  match d with
  | 0 => 0
  | S d' => Nat.min (s - 1) d + clump_room s d'
  end.

Lemma clump_room_low : forall s d, d <= s - 1 -> 2 * clump_room s d = d * (d + 1).
Proof.
  intros s; induction d as [|d IH]; intros Hd; [reflexivity|].
  cbn [clump_room]. rewrite Nat.min_r by lia. specialize (IH ltac:(lia)). nia.
Qed.

Lemma clump_room_high : forall s m, 2 * clump_room s (s - 1 + m) = (s - 1) * s + 2 * m * (s - 1).
Proof.
  intros s; induction m as [|m IH].
  - rewrite Nat.add_0_r, clump_room_low by lia. nia.
  - replace (s - 1 + S m) with (S (s - 1 + m)) by lia.
    cbn [clump_room]. rewrite Nat.min_l by lia. nia.
Qed.

Section OncePlaced.

Variable preds : nat -> list nat.

(* The marks of a play are its lifts for a mark. *)
Lemma gplay_marked : forall sp C ms M C', gplay preds sp C ms M C' -> length (marked ms) = M.
Proof.
  intros sp C ms M C' H; induction H as [C|C m C1 w ms M C2 Hm Hp IH]; [reflexivity|].
  destruct Hm; simpl; rewrite IH; reflexivity.
Qed.

(* A node that is placed is not a source. *)
Lemma placed_stored : forall sp C ms M C' v, gplay preds sp C ms M C' ->
  In v (placed ms) -> preds v <> [].
Proof.
  intros sp C ms M C' v H; induction H as [C|C m C1 w ms M C2 Hm Hp IH]; simpl; [tauto|].
  destruct Hm; simpl; auto. intros [<-|Hin]; auto.
Qed.

(* The board a node is placed on: there is room, and what the node is
   worked out from is held. *)
Lemma gplay_at_place : forall sp C a x b M C', gplay preds sp C (a ++ Place x :: b) M C' ->
  exists Ma Ca, gplay preds sp C a Ma Ca /\ Ma <= M /\ length Ca < sp /\
    forall u, In u (preds x) -> covered preds Ca u.
Proof.
  intros sp C a x b M C' H.
  destruct (gplay_split preds _ _ _ _ _ _ H) as [M1 [M2 [C1 [Ha [Hb HM]]]]].
  inversion Hb as [|? ? ? ? ? ? ? Hstep Hrest]; subst.
  inversion Hstep; subst. exists M1, C1; repeat split; [assumption|lia|assumption|assumption].
Qed.

(* The board a node is lifted free from: the node is down, and what it
   is worked out from is held. *)
Lemma gplay_at_unplace : forall sp C a x b M C', gplay preds sp C (a ++ Unplace x :: b) M C' ->
  exists Ma Ca, gplay preds sp C a Ma Ca /\ In x Ca /\
    forall u, In u (preds x) -> covered preds Ca u.
Proof.
  intros sp C a x b M C' H.
  destruct (gplay_split preds _ _ _ _ _ _ H) as [M1 [M2 [C1 [Ha [Hb HM]]]]].
  inversion Hb as [|? ? ? ? ? ? ? Hstep Hrest]; subst.
  inversion Hstep; subst. exists M1, C1; repeat split; assumption.
Qed.

(* A penny that is down or is put down, and is not lifted, is down at the end. *)
Lemma gplay_stays : forall sp C ms M C' v, gplay preds sp C ms M C' ->
  In v C \/ In v (placed ms) -> existsb (lifts v) ms = false -> In v C'.
Proof.
  intros sp C ms M C' v H; induction H as [C|C m C1 w ms M C2 Hm Hp IH]; simpl.
  - intros [H|[]] _; assumption.
  - intros Hin Hl. apply orb_false_iff in Hl as [Hl1 Hl2]. apply IH; [|assumption].
    destruct Hm as [C x Hns Hn Hcov Hlen|C x Hx Hcov|C x Hx Hex]; simpl in *.
    + destruct Hin as [Hin|[->|Hin]]; [left; right; assumption|left; left; reflexivity|right; assumption].
    + apply Nat.eqb_neq in Hl1.
      destruct Hin as [Hin|Hin]; [left; apply in_del; split; [assumption|congruence]|right; assumption].
    + apply Nat.eqb_neq in Hl1.
      destruct Hin as [Hin|Hin]; [left; apply in_del; split; [assumption|congruence]|right; assumption].
Qed.

(* In a play from the empty board that places nothing twice, a penny is
   down just when its node has been placed and has not been lifted. *)
Lemma gplay_down_iff : forall sp a Ma Ca v, gplay preds sp [] a Ma Ca -> NoDup (placed a) ->
  (In v Ca <-> existsb (places v) a = true /\ existsb (lifts v) a = false).
Proof.
  intros sp a Ma Ca v H Hnd; split.
  - intros Hin; split.
    + apply placed_places. destruct (gplay_held preds _ _ _ _ _ _ H Hin) as [[]|[Hp _]]; exact Hp.
    + destruct (existsb (lifts v) a) eqn:E; [exfalso|reflexivity].
      apply existsb_exists in E as [m [Hm Hl]]. apply in_split in Hm as [a1 [a2 ->]].
      destruct (gplay_split preds _ _ _ _ _ _ H) as [M1 [M2 [C1 [H1 [H2 _]]]]].
      inversion H2 as [|? ? C2 ? ? ? ? Hstep Hrest]; subst.
      assert (Hv : In v C1 /\ ~ In v C2 /\ placed (m :: a2) = placed a2).
      { destruct Hstep; simpl in Hl; try discriminate; apply Nat.eqb_eq in Hl; subst;
          (split; [assumption|split; [rewrite in_del; tauto|reflexivity]]). }
      destruct Hv as [Hv1 [Hv2 Hv3]].
      destruct (gplay_held preds _ _ _ _ _ _ H1 Hv1) as [[]|[Hp1 _]].
      destruct (gplay_held preds _ _ _ _ _ _ Hrest Hin) as [Hc|[Hp2 _]]; [contradiction|].
      rewrite placed_app, Hv3 in Hnd. exact (nodup_app_apart _ _ v Hnd Hp1 Hp2).
  - intros [Hp Hl]. eapply gplay_stays; [exact H|right; apply placed_places; exact Hp|exact Hl].
Qed.

(* A node is needed by whatever needs a node worked out from it. *)
Lemma needs_down : forall a b c, needs preds a b -> In c (preds b) -> preds c <> [] ->
  needs preds a c.
Proof.
  intros a b c H; induction H as [v Hv|v u w Hu Hn IH]; intros Hc Hs.
  - eapply needs_step; [exact Hc|apply needs_self; exact Hs].
  - eapply needs_step; [exact Hu|apply IH; assumption].
Qed.

End OncePlaced.

(* Half of a number that is at least two. *)
Lemma half_less : forall v, 2 <= v -> 1 <= v / 2 < v.
Proof. intros v Hv; destruct (proj1 (half_is v (v / 2)) eq_refl) as [E|E]; lia. Qed.

(* The node above a node of the tree that is not the root. *)
Lemma node_above : forall h v, 1 <= v < 2 ^ S h -> v <> 1 ->
  1 <= v / 2 < 2 ^ h /\ 1 <= v / 2 < 2 ^ S h /\ v / 2 < v /\
  (v = 2 * (v / 2) \/ v = 2 * (v / 2) + 1).
Proof.
  intros h v Hv Hne; rewrite Nat.pow_succ_r' in *.
  destruct (proj1 (half_is v (v / 2)) eq_refl) as [E|E]; lia.
Qed.

(* The root of the tree needs every node of it. *)
Lemma the_root_needs_every_node : forall h w, 1 <= w < 2 ^ S h -> needs (tpreds h) 1 w.
Proof.
  intros h; induction w as [w IH] using lt_wf_ind; intros Hw.
  destruct (Nat.eq_dec w 1) as [->|Hne]; [apply needs_self, tpreds_stored; exact Hw|].
  destruct (node_above h w Hw Hne) as (Hu & Hs & Hlt & Hkid).
  apply needs_down with (b := w / 2); [apply IH; [exact Hlt|exact Hs]| |apply tpreds_stored; exact Hw].
  destruct (tpreds_cases h (w / 2) (tpreds_stored h _ Hs)) as [_ [[_ ->]|[Hge _]]]; [cbn [In]; lia|lia].
Qed.

Section TreePace.

Variables h sp M : nat.
Variable ms : list move.
Variable Cend : list nat.

Local Arguments Nat.mul : simpl never.
Local Arguments Nat.pow : simpl never.
Local Arguments Nat.div : simpl never.

(* A play on the tree that places every node, and none twice. *)
Hypothesis play_ok : gplay (tpreds h) sp [] ms M Cend.
Hypothesis placed_once : NoDup (placed ms).
Hypothesis placed_all : forall v, 1 <= v < 2 ^ S h -> In v (placed ms).

(* The tick at which v is placed, and the tick at which it is lifted:
   the length of the play if it never is. *)
Definition put_at (v : nat) : nat := when (places v) ms.
Definition off_at (v : nat) : nat := when (lifts v) ms.

Lemma placed_in_tree : forall v, In v (placed ms) -> 1 <= v < 2 ^ S h.
Proof.
  intros v Hv. apply (tpreds_cases h v). exact (placed_stored _ _ _ _ _ _ v play_ok Hv).
Qed.

(* The board after the moves a holds v just when v was placed among
   them and is lifted later or never. *)
Lemma down_between : forall a b Ma Ca v, ms = a ++ b -> gplay (tpreds h) sp [] a Ma Ca ->
  (In v Ca <-> put_at v < length a /\ length a <= off_at v).
Proof.
  intros a b Ma Ca v E Ha.
  assert (Hnd : NoDup (placed a)).
  { pose proof placed_once as H. rewrite E, placed_app in H. exact (NoDup_app_remove_r _ _ H). }
  rewrite (gplay_down_iff _ _ _ _ _ v Ha Hnd). unfold put_at, off_at; rewrite E. split.
  - intros [Hp Hl]. pose proof (when_early _ a b Hp). pose proof (when_late _ a b Hl). lia.
  - intros [Hp Hl]. split.
    + destruct (existsb (places v) a) eqn:E1; [reflexivity|]. pose proof (when_late _ a b E1). lia.
    + destruct (existsb (lifts v) a) eqn:E2; [|reflexivity]. pose proof (when_early _ a b E2). lia.
Qed.

Lemma put_at_place : forall a x b, ms = a ++ Place x :: b -> put_at x = length a.
Proof.
  intros a x b E. unfold put_at. rewrite E.
  assert (Hx : existsb (places x) a = false).
  { destruct (existsb (places x) a) eqn:E1; [exfalso|reflexivity]. apply placed_places in E1.
    pose proof placed_once as H. rewrite E, placed_app in H. simpl in H.
    exact (nodup_app_apart _ _ x H E1 (or_introl eq_refl)). }
  rewrite (when_late _ _ _ Hx). simpl. rewrite Nat.eqb_refl. lia.
Qed.

Lemma put_at_early : forall a b y, ms = a ++ b -> In y (placed a) -> put_at y < length a.
Proof. intros a b y E H; unfold put_at; rewrite E; apply when_early, placed_places; exact H. Qed.

(* A node is placed before the node above it, and is down then. *)
Lemma below_goes_first : forall v, 2 <= v < 2 ^ S h ->
  put_at v < put_at (v / 2) /\ put_at (v / 2) <= off_at v.
Proof.
  intros v Hv.
  destruct (node_above h v ltac:(lia) ltac:(lia)) as (Hu & Hs & Hlt & Hkid).
  destruct (placed_split _ _ (placed_all (v / 2) Hs)) as [a [b E]].
  pose proof play_ok as P. rewrite E in P.
  destruct (gplay_at_place _ _ _ _ _ _ _ _ P) as [Ma [Ca [Ha [_ [_ Hcov]]]]].
  assert (Hin : In v Ca).
  { destruct (tpreds_cases h _ (tpreds_stored h _ Hs)) as [_ [[_ Ep]|[Hge _]]]; [|lia].
    destruct (Hcov v) as [Hc|Hc]; [rewrite Ep; cbn [In]; lia| |exact Hc].
    exfalso; revert Hc; apply tpreds_stored; lia. }
  rewrite (put_at_place _ _ _ E). apply (down_between a _ Ma Ca v E Ha) in Hin. lia.
Qed.

(* A node lifted free is lifted before the nodes just below it. *)
Lemma lifted_free_goes_first : forall v, 2 <= v < 2 ^ S h -> In (Unplace (v / 2)) ms ->
  off_at (v / 2) < off_at v.
Proof.
  intros v Hv Hfree.
  destruct (node_above h v ltac:(lia) ltac:(lia)) as (Hu & Hs & Hlt & Hkid).
  apply in_split in Hfree as [a [b E]].
  pose proof play_ok as P. rewrite E in P.
  destruct (gplay_at_unplace _ _ _ _ _ _ _ _ P) as [Ma [Ca [Ha [Hup Hcov]]]].
  assert (Hin : In v Ca).
  { destruct (tpreds_cases h _ (tpreds_stored h _ Hs)) as [_ [[_ Ep]|[Hge _]]]; [|lia].
    destruct (Hcov v) as [Hc|Hc]; [rewrite Ep; cbn [In]; lia| |exact Hc].
    exfalso; revert Hc; apply tpreds_stored; lia. }
  apply (down_between a _ Ma Ca _ E Ha) in Hup. apply (down_between a _ Ma Ca _ E Ha) in Hin.
  assert (H1 : off_at (v / 2) <= length a).
  { unfold off_at; rewrite E; apply when_here; simpl; apply Nat.eqb_refl. }
  assert (H2 : off_at v <> length a).
  { unfold off_at; rewrite E; apply when_elsewhere; simpl; apply Nat.eqb_neq; lia. }
  lia.
Qed.

(* The root is the last node placed. *)
Lemma the_root_goes_last : forall v, 1 <= v < 2 ^ S h -> put_at v <= put_at 1.
Proof.
  induction v as [v IH] using lt_wf_ind; intros Hv.
  destruct (Nat.eq_dec v 1) as [->|Hne]; [lia|].
  destruct (node_above h v Hv Hne) as (_ & Hs & Hlt & _).
  destruct (below_goes_first v ltac:(lia)) as [H1 _].
  specialize (IH (v / 2) Hlt Hs). lia.
Qed.

(* Whether the play lifts v free. *)
Definition freed (v : nat) : bool :=
  existsb (fun m => match m with Unplace k => k =? v | _ => false end) ms.

Lemma freed_spec : forall v, freed v = true <-> In (Unplace v) ms.
Proof.
  intros v; unfold freed; rewrite existsb_exists; split.
  - intros [m [Hm E]]. destruct m as [k|k|k]; try discriminate.
    apply Nat.eqb_eq in E; rewrite <- E; exact Hm.
  - intros H; exists (Unplace v); split; [exact H|apply Nat.eqb_refl].
Qed.

(* A head: the root, or a node above the leaves that is never lifted
   free, so that it is lifted for a mark or not at all. *)
Definition headb (v : nat) : bool := (v =? 1) || ((v <? 2 ^ h) && negb (freed v)).

Lemma not_a_head : forall v, headb v = false -> v <> 1 /\ (v < 2 ^ h -> In (Unplace v) ms).
Proof.
  intros v H; unfold headb in H. apply orb_false_iff in H as [H1 H2]. apply Nat.eqb_neq in H1.
  split; [exact H1|]. intros Hv. apply Nat.ltb_lt in Hv. rewrite Hv in H2. simpl in H2.
  apply freed_spec. destruct (freed v); [reflexivity|discriminate].
Qed.

Lemma a_head_is_not_freed : forall v, headb v = true -> v <> 1 -> ~ In (Unplace v) ms.
Proof.
  intros v H Hne Hin. apply freed_spec in Hin. unfold headb in H. rewrite Hin in H.
  apply Nat.eqb_neq in Hne. rewrite Hne, andb_false_r in H. discriminate.
Qed.

(* [top v]: the nearest head at or above v.  The clump of a head x is
   the set of nodes v with top v = x. *)
Fixpoint topf (k v : nat) : nat :=
  match k with
  | 0 => v
  | S k' => if headb v then v else topf k' (v / 2)
  end.

Definition top (v : nat) : nat := topf v v.

(* More fuel than the number of the node changes nothing. *)
Lemma topf_fuel : forall k k' v, 1 <= v <= k -> v <= k' -> topf k v = topf k' v.
Proof.
  induction k as [|k IH]; intros k' v Hk Hk'; [lia|].
  destruct k' as [|k']; [lia|]. simpl.
  destruct (headb v) eqn:E; [reflexivity|].
  destruct (not_a_head v E) as [Hne _]. pose proof (half_less v ltac:(lia)). apply IH; lia.
Qed.

Lemma top_head : forall v, headb v = true -> top v = v.
Proof. intros v H; unfold top; destruct v; simpl; [reflexivity|rewrite H; reflexivity]. Qed.

Lemma top_step : forall v, 1 <= v -> headb v = false -> top v = top (v / 2).
Proof.
  intros v Hv H; unfold top. destruct (not_a_head v H) as [Hne _].
  pose proof (half_less v ltac:(lia)).
  destruct v as [|n]; [lia|]. simpl. rewrite H. apply topf_fuel; lia.
Qed.

Lemma top_is_head : forall v, 1 <= v -> headb (top v) = true /\ 1 <= top v <= v.
Proof.
  induction v as [v IH] using lt_wf_ind; intros Hv.
  destruct (headb v) eqn:E.
  - rewrite (top_head v E). split; [exact E|lia].
  - destruct (not_a_head v E) as [Hne _]. rewrite (top_step v Hv E).
    pose proof (half_less v ltac:(lia)).
    destruct (IH (v / 2) ltac:(lia) ltac:(lia)) as [H1 H2]. split; [exact H1|lia].
Qed.

(* When a head is placed its whole clump is down. *)
Lemma a_clump_is_down : forall x v, 1 <= v < 2 ^ S h -> top v = x -> v <> x ->
  put_at v < put_at x /\ put_at x <= off_at v.
Proof.
  intros x; induction v as [v IH] using lt_wf_ind; intros Hv Ht Hne.
  destruct (headb v) eqn:E; [rewrite (top_head v E) in Ht; contradiction|].
  destruct (not_a_head v E) as [H1 _].
  rewrite (top_step v ltac:(lia) E) in Ht.
  destruct (node_above h v Hv H1) as (Hu & Hs & Hlt & _).
  destruct (below_goes_first v ltac:(lia)) as [Ha Hb].
  destruct (Nat.eq_dec (v / 2) x) as [Ex|Ex]; [rewrite <- Ex; lia|].
  destruct (IH (v / 2) Hlt Hs Ht Ex) as [Hc Hd].
  destruct (headb (v / 2)) eqn:E2; [rewrite (top_head _ E2) in Ht; contradiction|].
  destruct (not_a_head _ E2) as [_ Hfree].
  pose proof (lifted_free_goes_first v ltac:(lia) (Hfree ltac:(lia))). lia.
Qed.

(* If a node outside the clump of x was placed before x, some penny
   outside the clump is down when x is placed. *)
Lemma a_penny_lies_outside : forall x, 1 <= x < 2 ^ S h ->
  forall z, 1 <= z < 2 ^ S h -> put_at z < put_at x -> top z <> x ->
  exists y, 1 <= y < 2 ^ S h /\ top y <> x /\ put_at y < put_at x /\ put_at x <= off_at y.
Proof.
  intros x Hx; induction z as [z IH] using lt_wf_ind; intros Hz Hp Ht.
  destruct (Nat.eq_dec z 1) as [->|Hne]; [pose proof (the_root_goes_last x Hx); lia|].
  destruct (node_above h z Hz Hne) as (Hu & Hs & Hhalf & _).
  destruct (below_goes_first z ltac:(lia)) as [Ha Hb].
  destruct (le_lt_dec (put_at x) (put_at (z / 2))) as [Hle|Hlt].
  - exists z; repeat split; try lia; assumption.
  - destruct (Nat.eq_dec (top (z / 2)) x) as [Ex|Ex].
    + assert (Hne2 : z / 2 <> x) by (intros E; rewrite E in Hlt; lia).
      destruct (a_clump_is_down x (z / 2) Hs Ex Hne2) as [_ Hd].
      destruct (headb (z / 2)) eqn:E2; [rewrite (top_head _ E2) in Ex; contradiction|].
      destruct (not_a_head _ E2) as [_ Hfree].
      pose proof (lifted_free_goes_first z ltac:(lia) (Hfree ltac:(lia))).
      exists z; repeat split; try lia; assumption.
    + apply (IH (z / 2)); try lia; assumption.
Qed.

(* The number of nodes in the clump of x. *)
Definition csize (x : nat) : nat := length (filter (fun v => top v =? x) (placed ms)).

(* The count.  When the head x is placed, its clump is down but for x,
   the heads placed before it are down but for those lifted for a mark,
   and if there is such a head a penny lies outside the clump. *)
Lemma a_head_has_this_much_room : forall a x b, ms = a ++ Place x :: b -> headb x = true ->
  1 <= csize x /\ csize x <= sp /\
  csize x + length (filter headb (placed a)) <= sp + M /\
  (filter headb (placed a) <> [] -> csize x + 1 <= sp).
Proof.
  intros a x b E Hx.
  pose proof play_ok as P. rewrite E in P.
  destruct (gplay_at_place _ _ _ _ _ _ _ _ P) as [Ma [Ca [Ha [HMa [Hlen _]]]]].
  pose proof (put_at_place _ _ _ E) as Epx.
  assert (Hxin : In x (placed ms))
    by (rewrite E, placed_app; apply in_or_app; right; left; reflexivity).
  pose proof (placed_in_tree x Hxin) as Hxt.
  assert (Hnda : NoDup (placed a)).
  { pose proof placed_once as H. rewrite E, placed_app in H. exact (NoDup_app_remove_r _ _ H). }
  assert (Hdown : forall y, put_at y < put_at x -> put_at x <= off_at y -> In y Ca).
  { intros y H1 H2. apply (down_between a _ Ma Ca y E Ha). lia. }
  set (K := filter (fun v => (top v =? x) && negb (v =? x)) (placed ms)).
  assert (HK : forall v, In v K -> In v Ca /\ top v = x).
  { intros v Hv. apply filter_In in Hv as [Hv1 Hv2]. apply andb_true_iff in Hv2 as [Hv2 Hv3].
    apply Nat.eqb_eq in Hv2. apply negb_true_iff, Nat.eqb_neq in Hv3. split; [|exact Hv2].
    destruct (a_clump_is_down x v (placed_in_tree v Hv1) Hv2 Hv3) as [H1 H2]. apply Hdown; assumption. }
  assert (HKnd : NoDup K) by (apply NoDup_filter; exact placed_once).
  assert (Hc : csize x <= S (length K)).
  { change (S (length K)) with (length (x :: K)).
    apply NoDup_incl_length; [apply NoDup_filter; exact placed_once|].
    intros v Hv. apply filter_In in Hv as [Hv1 Hv2].
    destruct (Nat.eq_dec v x) as [->|Hne]; [left; reflexivity|right].
    apply filter_In; split; [exact Hv1|]. rewrite Hv2; simpl.
    apply negb_true_iff, Nat.eqb_neq; exact Hne. }
  assert (H1 : 1 <= csize x).
  { assert (Hin : In x (filter (fun v => top v =? x) (placed ms)))
      by (apply filter_In; split; [exact Hxin|rewrite (top_head x Hx); apply Nat.eqb_refl]).
    unfold csize. destruct (filter (fun v => top v =? x) (placed ms)); [destruct Hin|simpl; lia]. }
  set (Hd := filter (fun y => headb y && memb y Ca) (placed a)).
  set (Hu := filter (fun y => headb y && negb (memb y Ca)) (placed a)).
  assert (Hsplit : length (filter headb (placed a)) = length Hd + length Hu)
    by exact (filter_two_ways headb (fun y => memb y Ca) (placed a)).
  assert (HHu : length Hu <= Ma).
  { rewrite <- (gplay_marked _ _ _ _ _ _ Ha). apply NoDup_incl_length; [apply NoDup_filter; exact Hnda|].
    intros y Hy. apply filter_In in Hy as [Hy1 Hy2]. apply andb_true_iff in Hy2 as [Hy2 Hy3].
    apply negb_true_iff, memb_false in Hy3.
    destruct (existsb (lifts y) a) eqn:El.
    - apply existsb_exists in El as [m [Hm Hl]].
      destruct m as [k|k|k]; simpl in Hl; try discriminate; apply Nat.eqb_eq in Hl; rewrite Hl in Hm.
      + exfalso. apply (a_head_is_not_freed y Hy2).
        * intros ->. pose proof (put_at_early a _ 1 E Hy1). pose proof (the_root_goes_last x Hxt). lia.
        * rewrite E; apply in_or_app; left; exact Hm.
      + apply marked_in; exact Hm.
    - exfalso; apply Hy3. eapply gplay_stays; [exact Ha|right; exact Hy1|exact El]. }
  assert (HKH : length K + length Hd <= length Ca).
  { rewrite <- app_length. apply NoDup_incl_length.
    - apply nodup_app_join; [exact HKnd|apply NoDup_filter; exact Hnda|].
      intros y Hy1 Hy2. apply HK in Hy1 as [_ Hy1]. apply filter_In in Hy2 as [Hy2 Hy3].
      apply andb_true_iff in Hy3 as [Hy3 _]. rewrite (top_head y Hy3) in Hy1.
      pose proof (put_at_early a _ y E Hy2). rewrite Hy1 in *. lia.
    - intros y Hy. apply in_app_or in Hy as [Hy|Hy]; [apply HK; exact Hy|].
      apply filter_In in Hy as [_ Hy]. apply andb_true_iff in Hy as [_ Hy].
      apply memb_spec; exact Hy. }
  repeat split; [exact H1|lia|lia|].
  intros Hsome.
  destruct (filter headb (placed a)) as [|z l] eqn:Ef; [contradiction|].
  assert (Hz : In z (filter headb (placed a))) by (rewrite Ef; left; reflexivity).
  apply filter_In in Hz as [Hz1 Hz2].
  pose proof (put_at_early a _ z E Hz1) as Hz3.
  assert (Hzt : 1 <= z < 2 ^ S h)
    by (apply placed_in_tree; rewrite E, placed_app; apply in_or_app; left; exact Hz1).
  assert (Hz4 : top z <> x) by (rewrite (top_head z Hz2); intros ->; lia).
  destruct (a_penny_lies_outside x Hxt z Hzt ltac:(lia) Hz4) as [y [Hy1 [Hy2 [Hy3 Hy4]]]].
  assert (HyK : length (y :: K) <= length Ca).
  { apply NoDup_incl_length.
    - constructor; [intros Hin; apply HK in Hin as [_ Hin]; contradiction|exact HKnd].
    - intros v [<-|Hv]; [apply Hdown; assumption|apply HK; exact Hv]. }
  simpl in HyK. lia.
Qed.

(* The clumps of the heads placed in the rest b of the play, added up.
   The clump of the first head of the play has at most sp nodes, and the
   clump of a head with i heads placed before it has at most the smaller
   of sp - 1 and sp + M - i. *)
Lemma the_clumps_add_up : forall b a, ms = a ++ b ->
  list_sum (map csize (filter headb (placed b))) <=
  match length (filter headb (placed a)) with
  | 0 => sp + clump_room sp (sp + M - 1)
  | S i => clump_room sp (sp + M - S i)
  end.
Proof.
  induction b as [|m b IH]; intros a E.
  - simpl. destruct (length (filter headb (placed a))); lia.
  - assert (E' : ms = (a ++ [m]) ++ b) by (rewrite <- app_assoc; exact E).
    specialize (IH (a ++ [m]) E'). rewrite placed_app, filter_app, app_length in IH.
    destruct m as [x|x|x]; simpl in IH; simpl; rewrite ?Nat.add_0_r in IH; try exact IH.
    destruct (headb x) eqn:Hx; simpl in IH; rewrite ?Nat.add_0_r in IH; [|exact IH].
    destruct (a_head_has_this_much_room a x b E Hx) as [H1 [H2 [H3 H4]]].
    simpl. destruct (length (filter headb (placed a))) as [|i] eqn:Ei.
    + simpl in IH. lia.
    + replace (S i + 1) with (S (S i)) in IH by lia.
      assert (H5 : csize x + 1 <= sp).
      { apply H4. intros En. rewrite En in Ei. discriminate. }
      replace (sp + M - S i) with (S (sp + M - S (S i))) by lia.
      cbn [clump_room]. lia.
Qed.

(* Every node lies in the clump of some head, so the clumps hold all
   the nodes of the tree, and the count gives the wall. *)
Lemma the_clumps_fill_the_wall : 2 * (2 ^ S h - 1) <= sp * (sp + 1) + 2 * (sp - 1) * M.
Proof.
  pose proof (the_clumps_add_up ms [] eq_refl) as Hsum. simpl in Hsum.
  assert (Hto : forall v, In v (placed ms) -> In (top v) (filter headb (placed ms))).
  { intros v Hv. pose proof (placed_in_tree v Hv) as Hvt.
    destruct (top_is_head v ltac:(lia)) as [H1 H2].
    apply filter_In; split; [apply placed_all; lia|exact H1]. }
  pose proof (shares_add_up top (filter headb (placed ms)) (placed ms) Hto) as Hpart.
  unfold csize in Hsum.
  assert (Hn : 2 ^ S h - 1 <= length (placed ms)).
  { rewrite <- (seq_length (2 ^ S h - 1) 1). apply NoDup_incl_length; [apply seq_NoDup|].
    intros v Hv; apply in_seq in Hv; apply placed_all; lia. }
  assert (Hroot : 1 <= 1 < 2 ^ S h).
  { pose proof (Nat.pow_nonzero 2 h ltac:(lia)). rewrite Nat.pow_succ_r'. lia. }
  destruct (placed_split _ _ (placed_all 1 Hroot)) as [a [b E]].
  destruct (a_head_has_this_much_room a 1 b E eq_refl) as [Hc1 [Hc2 _]].
  pose proof (clump_room_high sp M) as Hcl.
  replace (sp + M - 1) with (sp - 1 + M) in Hsum by lia.
  nia.
Qed.

End TreePace.

(* The wall for a play that places every node of the tree once: with sp
   pennies and M marks, twice the number of nodes is at most
   sp (sp + 1) + 2 (sp - 1) M. *)
Theorem a_tree_placed_once_has_its_wall : forall h sp ms M C',
  gplay (tpreds h) sp [] ms M C' -> NoDup (placed ms) ->
  (forall v, 1 <= v < 2 ^ (h + 1) -> In v (placed ms)) ->
  2 * (2 ^ (h + 1) - 1) <= sp * (sp + 1) + 2 * (sp - 1) * M.
Proof.
  intros h sp ms M C' P Hnd Hall. replace (h + 1) with (S h) in * by lia.
  exact (the_clumps_fill_the_wall h sp M ms C' P Hnd Hall).
Qed.

(* The wall at the fastest pace.  A play that reaches the root of the
   tree in two ticks a node less the pennies, the fewest there can be,
   places every node once by Part 19, so it has the same wall.  M is
   the number of marks the play spends. *)
Theorem a_tree_at_the_fastest_pace_has_its_wall : forall h sp ms M C',
  gplay (tpreds h) sp [] ms M C' -> gvisits (tpreds h) sp ms 1 ->
  length ms + sp = 2 * (2 ^ (h + 1) - 1) ->
  2 * (2 ^ (h + 1) - 1) <= sp * (sp + 1) + 2 * (sp - 1) * M.
Proof.
  intros h sp ms M C' P Hg Ht.
  assert (Hneed : forall w, In w (seq 1 (2 ^ (h + 1) - 1)) -> needs (tpreds h) 1 w).
  { intros w Hw; apply in_seq in Hw; apply the_root_needs_every_node.
    replace (S h) with (h + 1) by lia. lia. }
  destruct (at_the_fastest_pace_every_node_is_placed_once (tpreds h) sp ms M C' 1
              (seq 1 (2 ^ (h + 1) - 1)) P Hg (seq_NoDup _ _) Hneed
              ltac:(rewrite seq_length; exact Ht)) as [Hnd _].
  apply (a_tree_placed_once_has_its_wall h sp ms M C' P Hnd).
  intros v Hv. eapply gvisits_placed, gvisits_needs; [|exact Hg].
  apply the_root_needs_every_node. replace (S h) with (h + 1) by lia. exact Hv.
Qed.

(* With no marks: a tree played at the fastest pace takes room sp with
   sp (sp + 1) / 2 at least the number of its nodes. *)
Theorem the_fastest_pace_with_no_marks_needs_this_much_room : forall h sp ms C',
  gplay (tpreds h) sp [] ms 0 C' -> gvisits (tpreds h) sp ms 1 ->
  length ms + sp = 2 * (2 ^ (h + 1) - 1) ->
  2 * (2 ^ (h + 1) - 1) <= sp * (sp + 1).
Proof.
  intros h sp ms C' P Hg Ht.
  pose proof (a_tree_at_the_fastest_pace_has_its_wall h sp ms 0 C' P Hg Ht) as H.
  rewrite Nat.mul_0_r, Nat.add_0_r in H. exact H.
Qed.

Print Assumptions play_reach.
Print Assumptions reach_play.
Print Assumptions play_undo.
Print Assumptions bennett_places_one_pebble.
Print Assumptions ladder_reaches_the_tower.
Print Assumptions merge_round_moves_the_anchor.
Print Assumptions merge_rounds_move_the_anchor.
Print Assumptions space_merge_play_ends_on_the_frontier.
Print Assumptions space_merge_lower_bound.
Print Assumptions play_frontier_identity.
Print Assumptions time_bound_places_and_removals.
Print Assumptions time_lower_bound.
Print Assumptions linear_time_ceiling.
Print Assumptions linear_time_ceiling_closed_form.
Print Assumptions block_leaves_one_pebble.
Print Assumptions stairs_reach_the_triangle.
Print Assumptions linear_round_moves_the_pebble.
Print Assumptions linear_rounds_move_the_pebble.
Print Assumptions linear_time_schedule.
Print Assumptions linear_time_schedule_one_pebble.
Print Assumptions linear_time_law.
Print Assumptions one_pebble_linear_time_spends_no_merge.
Print Assumptions check_closed_sound.
Print Assumptions space_merge_upper_bound_by_certificate.
Print Assumptions space_merge_law_two_pebbles.
Print Assumptions space_merge_law_three_pebbles.
Print Assumptions space_merge_law_four_pebbles.
Print Assumptions free_reach_grows.
Print Assumptions free_reach_covers.
Print Assumptions a_free_pebble_pins_nothing.
Print Assumptions a_removal_moves_the_wall_one_step.
Print Assumptions a_move_moves_the_wall_by_its_toll.
Print Assumptions space_merge_upper_bound.
Print Assumptions space_merge_law.
Print Assumptions space_merge_wall_within_budget.
Print Assumptions merges_needed.
Print Assumptions one_pebble_reaches_one_square.
Print Assumptions free_moves_keep_the_pinned_pebbles.
Print Assumptions no_free_play_passes_the_free_reach.
Print Assumptions every_board_walks_to_its_pinned_pebbles.
Print Assumptions the_free_reach_is_exact.
Print Assumptions the_pinned_pebbles_name_the_class.
Print Assumptions boards_reached_for_free_have_no_pinned_pebble.
Print Assumptions a_path_plays_the_strip.
Print Assumptions a_path_inherits_the_merge_wall.
Print Assumptions a_path_inherits_the_time_floor.
Print Assumptions a_path_inherits_the_three_pebble_wall.
Print Assumptions a_path_inherits_the_wall.
Print Assumptions one_pebble_alone_costs_the_recipe.
Print Assumptions holding_a_square_costs_the_recipe.
Print Assumptions the_recipe_can_be_played.
Print Assumptions the_hold_recipe_can_be_played.
Print Assumptions the_merge_recipe_can_be_played.
Print Assumptions the_toll_recipe_can_be_played.
Print Assumptions time_space_merge_law.
Print Assumptions knill_recursion.
Print Assumptions hcost_zero_hold.
Print Assumptions a_path_inherits_the_time_law.
Print Assumptions a_chain_of_halvings.
Print Assumptions a_sorter_pays_for_every_order.
Print Assumptions a_comparator_merges_two.
Print Assumptions a_step_beside_idle_registers.
Print Assumptions sorting_takes_the_halvings_of_the_orders.
Print Assumptions a_comparator_on_a_row_merges_two.
Print Assumptions a_sorting_network_has_the_halvings.
Print Assumptions a_butterfly_forgets_nothing.
Print Assumptions a_wraparound_butterfly_merges.
Print Assumptions one_penny_alone_pays_the_prices.
Print Assumptions the_prices_leave_one_penny_alone.
Print Assumptions the_fewest_ticks_are_the_cheapest_prices.
Print Assumptions the_price_list_is_the_lists_sorted_together.
Print Assumptions the_rule_that_builds_a_price_list.
Print Assumptions the_price_list_is_as_long_as_the_wall.
Print Assumptions the_cheap_prices_are_the_wall_at_pace_two.
Print Assumptions a_clean_finish_pays_its_own_prices.
Print Assumptions a_clean_finish_has_its_own_wall.
Print Assumptions the_first_price_lists.
Print Assumptions any_graph_takes_two_ticks_a_node.
Print Assumptions at_the_fastest_pace_every_node_is_placed_once.
Print Assumptions more_marks_never_hurt.
Print Assumptions more_pennies_never_hurt.
Print Assumptions a_tree_takes_two_more_than_its_height.
Print Assumptions three_pebbles_do_the_smallest_tree.
Print Assumptions a_spine_step_with_its_chain.
Print Assumptions a_spine_step_cleans_a_taller_tree.
Print Assumptions a_small_tree_is_done_without_a_merge.
Print Assumptions a_tall_tree_is_done_in_this_many_moves.
Print Assumptions a_tree_is_done_without_a_merge_in_about_three_to_its_height.
Print Assumptions the_first_trees_without_a_merge.
Print Assumptions the_fewest_ticks_to_the_wall.
Print Assumptions the_last_square_costs.
Print Assumptions six_pennies_to_square_sixty.
Print Assumptions bennetts_count_is_the_fewest_up_to_three_pennies_and_not_from_four_on.
Print Assumptions a_million_links_in_ten_registers.
Print Assumptions a_tree_placed_once_has_its_wall.
Print Assumptions a_tree_at_the_fastest_pace_has_its_wall.
Print Assumptions the_fastest_pace_with_no_marks_needs_this_much_room.

From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Module EightPointGraph.

(* Each layer occupies eight consecutive places. Zero is a permanent input. *)
Definition inputs (v : nat) :=
  if (1 <=? v) && (v <=? 8) then [0] else
  if (9 <=? v) && (v <=? 16) then
    let i := v - 9 in [1 + i; 1 + Nat.lxor i 2] else
  if (17 <=? v) && (v <=? 24) then
    let i := v - 17 in [9 + i; 9 + Nat.lxor i 4] else [].

Definition row (lo v : nat) := lo <= v < lo + 8.
Definition outputs := seq 17 8.

Lemma two_below : forall lo v, (lo = 9 \/ lo = 17) -> row lo v ->
  exists a b, inputs v = [a;b] /\ a <> b /\ row (lo-8) a /\ row (lo-8) b.
Proof.
  intros lo v [E|E] Hv; subst lo; unfold row in *;
  do 25 (destruct v as [|v]; [first [solve [lia] | eexists; eexists; split;
    [reflexivity|cbv; repeat split; lia]]|]); lia.
Qed.

Lemma below_is_held : forall lo v C, (lo = 9 \/ lo = 17) -> row lo v ->
  (forall u, In u (inputs v) -> covered inputs C u) ->
  exists a b, In a C /\ In b C /\ a <> b /\ row (lo-8) a /\ row (lo-8) b.
Proof.
  intros lo v C Hl Hv H.
  destruct (two_below lo v Hl Hv) as (a & b & E & D & A & B).
  assert (stored : forall x, row (lo-8) x -> inputs x <> []).
  { intros x X. unfold row in X. unfold inputs.
    destruct Hl as [Hl|Hl]; subst lo; simpl in X;
    repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:? end;
    try discriminate; repeat match goal with H : (_ && _ = false)%bool |- _ =>
      apply andb_false_iff in H; destruct H as [H|H]; apply Nat.leb_gt in H end; lia. }
  rewrite E in H. exists a,b. assert (lift : forall x, row (lo-8) x -> covered inputs C x -> In x C).
  { intros x X [Z|I]; [exfalso; exact (stored x X Z)|exact I]. }
  repeat split; try apply lift; try assumption; try apply H; simpl; auto; unfold row in *; lia.
Qed.

Definition sparse C :=
  (forall v, row 17 v -> ~ In v C) /\
  (forall a b, row 9 a -> row 9 b -> In a C -> In b C -> a = b).

Lemma sparse_subset : forall C D, incl D C -> sparse C -> sparse D.
Proof. unfold sparse, incl; intuition eauto. Qed.

Lemma three_stays_sparse : forall C m D w,
  gmstep inputs 3 C m D w -> sparse C -> sparse D.
Proof.
  intros C m D w step [Ho Hm]. destruct step as [C v Hnode Hfresh Hready Hroom| |].
  - assert (no_out : ~ row 17 v).
    { intro Hv. destruct (below_is_held 17 v C (or_intror eq_refl) Hv Hready)
        as (a & b & A & B & diff & Ra & Rb). apply diff; eapply Hm; eauto. }
    assert (alone : row 9 v -> forall u, row 9 u -> ~ In u C).
    { intros Hv u Hu U. destruct (below_is_held 9 v C (or_introl eq_refl) Hv Hready)
        as (a & b & A & B & diff & Ra & Rb).
      assert (nd : NoDup [a;b;u]).
      { unfold row in *. repeat constructor; simpl; intuition lia. }
      assert (sub : incl [a;b;u] C) by (intros x [<-|[<-|[<-|[]]]]; assumption).
      pose proof (NoDup_incl_length nd sub). simpl in *. lia. }
    split.
    + intros u U [E|H]; [subst; contradiction|exact (Ho u U H)].
    + intros a b A B [E|Ha] [F|Hb].
      * congruence.
      * subst; exfalso; exact (alone A b B Hb).
      * subst; exfalso; exact (alone B a A Ha).
      * exact (Hm a b A B Ha Hb).
  - eapply (sparse_subset C); [intros x Hdel; apply in_del in Hdel; tauto|split; assumption].
  - eapply (sparse_subset C); [intros x Hdel; apply in_del in Hdel; tauto|split; assumption].
Qed.

Lemma play_keeps (sp : nat) (P : list nat -> Prop) :
  (forall C m D w, gmstep inputs sp C m D w -> P C -> P D) ->
  forall C ms M D, gplay inputs sp C ms M D -> P C -> P D.
Proof. intros H C ms M D G. induction G; eauto. Qed.

Theorem three_pennies_reach_no_output : forall ms M D v,
  gplay inputs 3 [] ms M D -> row 17 v -> ~ In v D.
Proof.
  intros ms M D v G. assert (H : sparse []) by (unfold sparse; simpl; intuition).
  exact (proj1 (play_keeps 3 sparse three_stays_sparse _ _ _ _ G H) v).
Qed.

Lemma eight_need_ten : forall C m D w, gmstep inputs 9 C m D w ->
  ~ incl outputs C -> ~ incl outputs D.
Proof.
  intros C m D w G Hbefore Hafter. apply Hbefore.
  destruct G as [C v Hnode Hfresh Hready Hroom| |].
  - destruct (in_dec Nat.eq_dec v outputs) as [Hv|Hv].
    + apply in_seq in Hv. destruct (below_is_held 17 v C (or_intror eq_refl) Hv Hready)
        as (a & b & A & B & diff & Ra & Rb).
      assert (nd : NoDup (a::b::outputs)).
      { unfold row in *. constructor; [intros [E|H]; [lia|apply in_seq in H; lia]|].
        constructor; [intro H; apply in_seq in H; lia|apply seq_NoDup]. }
      assert (sub : incl (a::b::outputs) (v::C)).
      { intros x [<-|[<-|X]]; [right; exact A|right; exact B|apply Hafter; exact X]. }
      pose proof (NoDup_incl_length nd sub) as Hsize. change (10 <= S (length C)) in Hsize.
      lia.
    + intros x X. destruct (Hafter x X) as [<-|H]; tauto.
  - intros x X. specialize (Hafter x X); apply in_del in Hafter; tauto.
  - intros x X. specialize (Hafter x X); apply in_del in Hafter; tauto.
Qed.

Theorem nine_pennies_cannot_hold_all_outputs : forall ms M D,
  gplay inputs 9 [] ms M D -> ~ incl outputs D.
Proof.
  intros ms M D G. eapply (play_keeps 9 (fun C => ~ incl outputs C)); eauto using eight_need_ten.
  intros H. apply (H 17). left; reflexivity.
Qed.

Definition ready C v := forallb (fun u => match inputs u with
    | [] => true | _ => memb u C end) (inputs v).

Lemma ready_ok : forall C v, ready C v = true ->
  forall u, In u (inputs v) -> covered inputs C u.
Proof.
  intros C v R u U. unfold ready in R. rewrite forallb_forall in R.
  specialize (R u U). unfold covered. destruct (inputs u); auto. right; apply memb_spec; exact R.
Qed.

Fixpoint free_run sp C ms : option (list nat) :=
  match ms with
  | [] => Some C
  | Place v :: tail =>
    if (match inputs v with [] => false | _ => true end) &&
       negb (memb v C) && ready C v && (length C <? sp)
    then free_run sp (v::C) tail else None
  | Unplace v :: tail => if memb v C && ready C v
    then free_run sp (del v C) tail else None
  | Merge _ :: _ => None
  end.

Lemma free_run_sound : forall ms sp C D, free_run sp C ms = Some D ->
  gplay inputs sp C ms 0 D.
Proof.
  induction ms as [|m ms IH]; intros sp C D E; simpl in E.
  - inversion E; constructor.
  - destruct m as [v|v|v]; try discriminate;
    destruct (_ && _)%bool eqn:H in E; try discriminate;
    repeat rewrite andb_true_iff in H.
    + destruct H as [[[N F] R] L]. apply Nat.ltb_lt in L.
      apply negb_true_iff in F.
      change 0 with (0+0). eapply gplay_cons; [apply gmstep_place|eapply IH; exact E].
      * destruct (inputs v); discriminate.
      * intro K; apply memb_spec in K; congruence.
      * apply ready_ok; exact R.
      * exact L.
    + destruct H as [B R]. change 0 with (0+0).
      eapply gplay_cons; [apply gmstep_unplace; [apply memb_spec|apply ready_ok]; eassumption|eauto].
Qed.

Definition put_middle v :=
  map Place (inputs v) ++ [Place v] ++ map Unplace (rev (inputs v)).
Definition take_middle v :=
  map Place (inputs v) ++ [Unplace v] ++ map Unplace (rev (inputs v)).
Definition pair_moves i :=
  let a := 9+i in let b := 13+i in
  put_middle a ++ put_middle b ++ [Place (17+i); Place (21+i)] ++
  if i <? 3 then take_middle b ++ take_middle a else [].

Theorem ten_pennies_hold_all_outputs :
  exists ms D, gplay inputs 10 [] ms 0 D /\ incl outputs D.
Proof.
  exists (flat_map pair_moves (seq 0 4)). eexists. split.
  - apply free_run_sound; reflexivity.
  - vm_compute. intros x X; intuition congruence.
Qed.

Theorem four_pennies_reach_each_output : forall v, row 17 v ->
  exists ms D, gplay inputs 4 [] ms 0 D /\ In v D.
Proof.
  intros v V. exists (flat_map put_middle (inputs v) ++ [Place v]).
  unfold row in V. do 25 (destruct v as [|v]; [first [solve [lia] |
    eexists; split; [apply free_run_sound; reflexivity|left; reflexivity]]|]); lia.
Qed.

End EightPointGraph.

From Coq Require Import List Arith Lia.
Import ListNotations.

Section TreeBounds.
Variable h : nat.

(* The spine of length at most 128 always fits the seven levels of
   Bennett's construction. Use that fixed cost once it beats the short
   chain estimate. *)
Definition chain_budget n := 3 ^ Nat.min n 7.
Definition short_budget n :=
  match n with 0 => 595 | S j => 3^j * (2381 + Nat.min j 7) end.
Definition short_level i := short_budget (i-5).

Lemma short_at n : short_level (5+n) = short_budget n.
Proof. unfold short_level; f_equal; lia. Qed.

Lemma short_sum n : 2 * tsum short_level 5 (S n) + 2*595 + chain_budget n
  <= short_budget (S n).
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (2 * (short_level (5+S n) + tsum short_level 5 (S n)) + 2*595 + chain_budget (S n) <= short_budget (S (S n))). rewrite short_at. cbn [short_budget] in *.
  unfold chain_budget in *. rewrite Nat.pow_succ_r'.
  destruct (le_lt_dec 7 n).
  - rewrite !Nat.min_r in * by lia. nia.
  - assert (S n <= 7) by lia. rewrite !Nat.min_l in * by lia.
    rewrite Nat.pow_succ_r'. apply big_arith. exact IH.
Qed.

Lemma short_levels n : n <= 128 ->
  forall i, 5 <= i <= 5+n -> level_clean h i (i+4) (short_level i).
Proof.
  assert (H5 : level_clean h 5 8 595) by (apply (small_levels h 5); lia).
  induction n as [|n IH]; intros Hn i Hi.
  - assert (i = 5) by lia; subst i.
    eapply clean_more; [exact H5|lia|apply Nat.le_refl].
  - destruct (le_lt_dec i (5+n)); [apply IH; lia|].
    assert (i = 5 + S n) by lia; subst i.
    eapply clean_more.
    + apply (a_spine_step_with_its_chain h 5 3 (S n) short_level 595 8 (chain_budget n)).
      * exact H5.
      * intros i Hi'. eapply clean_more; [apply IH; lia|lia|apply Nat.le_refl].
      * destruct (le_lt_dec n 7).
        -- unfold chain_budget; rewrite Nat.min_l by lia.
           replace n with (S n-1) at 2 by lia. apply long_chain; lia.
        -- unfold chain_budget; rewrite Nat.min_r by lia.
           apply (bennett_chain h 7 (S n)); change (2^7) with 128; lia.
      * lia.
      * lia.
    + lia.
    + rewrite short_at. apply short_sum.
Qed.

Theorem the_sharp_bound_through_height_133 : 6 <= h <= 133 ->
  exists ms, gplay (tpreds h) (h+4) [] ms 0 [1] /\ 100 * length ms < 329 * 3^h.
Proof.
  intros Hh. destruct (root_done h _ _ (short_levels (h-5) ltac:(lia) h ltac:(lia)))
    as [ms [P L]]. exists ms; split; [exact P|].
  unfold short_level in L. replace (h-5) with (S (h-6)) in L by lia.
  cbn [short_budget] in L.
  replace (3^h) with (729 * 3^(h-6)) by
    (change 729 with (3^6); rewrite <- Nat.pow_add_r; f_equal; lia).
  assert (A : Nat.min (h-6) 7 <= 7) by apply Nat.le_min_r.
  assert (B : 3^(h-6) <> 0) by (apply Nat.pow_nonzero; lia).
  nia.
Qed.

(* Threshold number d is g(d+1). At the next threshold the spine may
   have 2^(k+d) nodes, where k is the previous threshold. *)
Fixpoint threshold d :=
  match d with 0 => 0 | S j => threshold j + 2^(threshold j + j) end.
Definition square_budget i := 2 * 4^i - 1.

Lemma square_sum k m : 1 <= m ->
  2 * tsum square_budget k m + 2 * square_budget k + 3^(m-1)
  <= square_budget (k+m).
Proof.
  destruct m as [|m]; [lia|]. intros _. induction m as [|m IH].
  - cbn [tsum]. rewrite Nat.add_0_r. replace (k+1) with (S k) by lia.
    unfold square_budget. rewrite ?Nat.add_0_r, Nat.pow_succ_r'. change (3^(1-1)) with 1. pose proof (Nat.pow_nonzero 4 k ltac:(lia)). lia.
  - cbn [tsum] in *. replace (S (S m)-1) with (S m) by lia.
    replace (S m-1) with m in IH by lia.
    replace (k+S (S m)) with (S (k+S m)) by lia.
    unfold square_budget in *. rewrite !Nat.pow_succ_r'.
    assert (3^m <= 4^(k+S m)).
    { transitivity (4^m); [apply Nat.pow_le_mono_l; lia|apply Nat.pow_le_mono_r; lia]. }
    lia.
Qed.

Lemma all_levels d : forall i, i <= threshold d ->
  level_clean h i (i + S d) (square_budget i).
Proof.
  induction d as [|d IH]; intros i Hi.
  - change (i<=0) in Hi. assert (i=0) by lia; subst. exact (a_leaf_is_one_move h).
  - cbn [threshold] in Hi. set (k := threshold d) in *.
    destruct (le_lt_dec i k); [eapply clean_more; [apply IH; lia|lia|apply Nat.le_refl]|].
    remember (i-k) as m. replace i with (k+m) by lia.
    assert (go : forall n, n <= m -> level_clean h (k+n) (k+n+S (S d)) (square_budget (k+n))).
    { induction n using lt_wf_ind. intros Hn.
      destruct n as [|j].
      - eapply clean_more; [apply IH; lia|lia|apply Nat.le_refl].
      - set (q := Nat.min j (k+d)).
        assert (size : S j <= 2^q).
        { unfold q. destruct (le_lt_dec j (k+d)).
          - rewrite Nat.min_l by lia. pose proof (Nat.pow_gt_lin_r 2 j ltac:(lia)); lia.
          - rewrite Nat.min_r by lia; lia. }
        eapply clean_more.
        + apply (a_spine_step_cleans_a_taller_tree h k (S d) (S j) q square_budget (square_budget k)).
          * lia.
          * unfold q; lia.
          * apply IH; lia.
          * intros v V. replace v with (k+(v-k)) by lia.
            eapply clean_more; [apply H; lia|lia|apply Nat.le_refl].
        + lia.
        + eapply Nat.le_trans; [|apply square_sum; lia].
          assert (3^q <= 3^(S j - 1)) by (apply Nat.pow_le_mono_r; unfold q; lia).
          lia. }
    apply go; lia.
Qed.

Theorem a_tree_in_its_threshold_room_takes_at_most_its_size_squared :
  forall d, h <= threshold d ->
  exists ms, gplay (tpreds h) (h + S d) [] ms 0 [1] /\ length ms <= (2^(h+1)-1)^2.
Proof.
  intros d Hd. destruct (root_done h _ _ (all_levels d h Hd)) as [ms [P L]].
  exists ms; split; [assumption|]. unfold square_budget in L.
  replace (4^h) with (2^h * 2^h) in L by (rewrite <- Nat.pow_mul_l; reflexivity).
  rewrite Nat.pow_add_r. cbn [Nat.pow]. assert (2^h <> 0) by (apply Nat.pow_nonzero; lia).
  nia.
Qed.
End TreeBounds.

Definition short_room h :=
  if h =? 0 then 1 else if h =? 1 then 3 else if h <=? 5 then h+3 else h+4.

Theorem the_clean_tree_bound_through_133 h : h <= 133 ->
  exists ms, gplay (tpreds h) (short_room h) [] ms 0 [1] /\
    100 * length ms < 329 * 3^h.
Proof.
  intros H. destruct (le_lt_dec 6 h).
  - unfold short_room. replace (h =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (h =? 1) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (h <=? 5) with false by (symmetry; apply Nat.leb_gt; lia).
    apply the_sharp_bound_through_height_133; lia.
  - destruct (le_lt_dec 2 h).
    + destruct (a_small_tree_is_done_without_a_merge h ltac:(lia)) as [ms [P L]].
      exists ms; split.
      * unfold short_room. replace (h =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
        replace (h =? 1) with false by (symmetry; apply Nat.eqb_neq; lia).
        replace (h <=? 5) with true by (symmetry; apply Nat.leb_le; lia). exact P.
      * pose proof (Nat.pow_nonzero 3 h ltac:(lia)). lia.
    + destruct the_first_trees_without_a_merge as [[ms [P L]] [[ns [Q K]] _]].
      destruct h as [|[|h]]; [exists ms|exists ns|lia]; split; try assumption;
      change (3^0) with 1 || change (3^1) with 3; lia.
Qed.

From Coq Require Import ZArith.
(* Raising both sides to the 200th power expresses the decimal exponent
   1.585 exactly, since 317/200 = 1.585. *)
Lemma size_exponent_comparison h ticks :
  100 * ticks < 329 * 3^h ->
  ((10 * Z.of_nat ticks)^200 <
   11^200 * (2^(Z.of_nat h+1))^317)%Z.
Proof.
  intro H. apply Nat2Z.inj_lt in H. rewrite !Nat2Z.inj_mul, Nat2Z.inj_pow in H.
  change (100 * Z.of_nat ticks < 329 * 3^Z.of_nat h)%Z in H.
  assert (A : (10*Z.of_nat ticks < 11*3^(Z.of_nat h+1))%Z).
  { rewrite Z.pow_add_r by lia. cbn [Z.pow_pos Pos.iter] in *. lia. }
  assert (B : (3^200 <= 2^317)%Z) by (vm_compute; discriminate).
  pose proof (Z.pow_lt_mono_l _ _ 200 ltac:(lia) (conj (Z.mul_nonneg_nonneg 10 _ ltac:(lia) (Nat2Z.is_nonneg ticks)) A)) as C.
  rewrite (Z.pow_mul_l 11) in C. eapply Z.lt_le_trans; [exact C|].
  apply Z.mul_le_mono_nonneg_l; [vm_compute; discriminate|].
  rewrite <- !Z.pow_mul_r by lia.
  rewrite (Z.mul_comm (Z.of_nat h+1) 200), (Z.mul_comm (Z.of_nat h+1) 317).
  rewrite !Z.pow_mul_r by lia. apply Z.pow_le_mono_l.
  split; [apply Z.pow_nonneg|]; lia.
Qed.

From Coq Require Import ZArith Znumtheory Zpow_facts List Lia.
Import ListNotations.
Module PrimeButterflies.
Open Scope Z_scope.

(* Two integers stand for the same residue if their difference is a multiple
   of the modulus. The registers may therefore keep unreduced representatives. *)
Definition same p (x y : Z) := (p | x-y).

Lemma butterfly_recovers_inputs p w a b c d :
  rel_prime p 2 -> rel_prime p w ->
  same p (a+w*b) (c+w*d) -> same p (a-w*b) (c-w*d) ->
  same p a c /\ same p b d.
Proof.
  intros Htwo Hw [s S] [t T]. split.
  - eapply (Gauss p 2); [exists (s+t); nia|assumption].
  - eapply (Gauss p (2*w)); [exists (s-t); nia|apply rel_prime_mult; assumption].
Qed.

(* A gate names the two registers and the exponent of the root of unity. *)
Record gate := Gate { left_wire : nat; right_wire : nat; power : nat }.
Definition fire (root : Z) g (x : nat -> Z) k :=
  let i := left_wire g in let j := right_wire g in
  let w := root ^ Z.of_nat (power g) in
  if Nat.eq_dec k i then x i + w * x j else
  if Nat.eq_dec k j then x i - w * x j else x k.

Definition equal_registers p n (x y : nat -> Z) :=
  forall k, (k < n)%nat -> same p (x k) (y k).
Definition fits n g := (left_wire g < right_wire g < n)%nat.

Lemma undo_one p root n g x y :
  rel_prime p 2 -> rel_prime p root -> fits n g ->
  equal_registers p n (fire root g x) (fire root g y) ->
  equal_registers p n x y.
Proof.
  intros Htwo Hr Hfit H. destruct g as [i j e]. unfold fits in Hfit; simpl in Hfit.
  pose proof (H i ltac:(lia)) as A. pose proof (H j ltac:(lia)) as B.
  unfold fire in A,B; simpl in A,B.
  repeat destruct Nat.eq_dec in A,B; try congruence; try lia.
  destruct (butterfly_recovers_inputs _ _ _ _ _ _ Htwo
    (rel_prime_Zpower_r _ _ _ (Nat2Z.is_nonneg e) Hr) A B) as [I J].
  intros k K. specialize (H k K). unfold fire in H; simpl in H.
  repeat destruct Nat.eq_dec in H; subst; assumption.
Qed.

Fixpoint run root gs x :=
  match gs with [] => x | g::rest => run root rest (fire root g x) end.

Lemma undo_stages p root n gs : rel_prime p 2 -> rel_prime p root ->
  Forall (fits n) gs -> forall x y,
  equal_registers p n (run root gs x) (run root gs y) -> equal_registers p n x y.
Proof.
  intros Htwo Hr Hall. induction Hall; simpl; intros; auto.
  eapply undo_one; eauto.
Qed.

(* Input wires are in bit-reversed order, so each stage doubles the block. *)
Definition eight_gates := [
  Gate 0 1 0; Gate 2 3 0; Gate 4 5 0; Gate 6 7 0;
  Gate 0 2 0; Gate 1 3 2; Gate 4 6 0; Gate 5 7 2;
  Gate 0 4 0; Gate 1 5 1; Gate 2 6 2; Gate 3 7 3].

Theorem twelve_butterflies_on_eight_registers p root :
  prime p -> 2 < p -> 1 <= root < p ->
  length eight_gates = 12%nat /\ Forall (fits 8) eight_gates /\
  forall x y, equal_registers p 8 (run root eight_gates x) (run root eight_gates y) ->
              equal_registers p 8 x y.
Proof.
  intros Hp Hodd Hr. assert (F : Forall (fits 8) eight_gates)
    by (repeat constructor; cbv; lia).
  repeat split; try assumption. apply undo_stages; try assumption;
    apply rel_prime_sym, rel_prime_le_prime; auto; lia.
Qed.
End PrimeButterflies.
Print Assumptions EightPointGraph.three_pennies_reach_no_output.
Print Assumptions EightPointGraph.four_pennies_reach_each_output.
Print Assumptions EightPointGraph.nine_pennies_cannot_hold_all_outputs.
Print Assumptions EightPointGraph.ten_pennies_hold_all_outputs.
Print Assumptions PrimeButterflies.twelve_butterflies_on_eight_registers.
Print Assumptions the_clean_tree_bound_through_133.
Print Assumptions size_exponent_comparison.
Print Assumptions a_tree_in_its_threshold_room_takes_at_most_its_size_squared.

From Coq Require Import List Arith Lia Bool Cantor PArith NArith.
Import ListNotations.
Module BoardFolding.
Open Scope nat_scope.
Section Image.
Variable src dst : nat -> list nat.
Variable f : nat -> nat.
Hypothesis nonsource : forall v, src v <> [] -> dst (f v) <> [].
Hypothesis feeders : forall v u, In u (dst (f v)) ->
  dst u = [] \/ exists x, In x (src v) /\ src x <> [] /\ f x = u.

Definition image C D := forall y, In y D <-> exists x, In x C /\ f x = y.

Lemma image_ready C D v : image C D ->
  (forall x, In x (src v) -> covered src C x) ->
  forall y, In y (dst (f v)) -> covered dst D y.
Proof.
  intros E H y Y. destruct (feeders v y Y) as [A|(x & X & N & <-)].
  - left; assumption.
  - right; apply E; exists x. destruct (H x X); intuition.
Qed.

Lemma image_length C D : NoDup D -> image C D -> length D <= length C.
Proof.
  intros H E. rewrite <- (map_length f C). apply NoDup_incl_length; auto.
  intros y Y. apply in_map_iff. apply E in Y as [x [X F]]. eauto.
Qed.

(* If another held node has the same image, removing this node leaves
   the image board unchanged. Otherwise its image must be removed. *)
Lemma image_remove C D v : image C D ->
  (image (del v C) D) \/ (image (del v C) (del (f v) D)).
Proof.
  intros E. destruct (in_dec Nat.eq_dec (f v) (map f (del v C))) as [J|J].
  - left. intros y; split.
    + intro A. apply E in A as [x [X <-]].
      destruct (Nat.eq_dec v x); subst.
      * apply in_map_iff in J. destruct J as [u [F U]]; eauto.
      * exists x; rewrite in_del; auto.
    + intros [x [X <-]]. apply E. apply in_del in X. exists x; tauto.
  - right. intros y. rewrite in_del,(E y). split.
    + intros [[x [X <-]] N]. exists x; rewrite in_del; intuition congruence.
    + intros [x [X <-]]. split.
      * exists x. apply in_del in X; tauto.
      * intro Q. apply J. rewrite <- Q. apply in_map; exact X.
Qed.

Lemma all_ready_or_missing (p : nat -> list nat) C v :
  (forall u, In u (p v) -> covered p C u) \/
  (exists u, In u (p v) /\ ~ covered p C u).
Proof.
  generalize (p v) as l. induction l as [|u tail IH]; [left; contradiction|].
  destruct IH as [H|[w [W N]]]; [|right; exists w; simpl; auto].
  destruct (p u) as [|a b] eqn:E; destruct (in_dec Nat.eq_dec u C);
    try solve [left; intros x [<-|X]; [unfold covered; auto|apply H; exact X]].
  right; exists u. simpl; split; [auto|unfold covered; intuition congruence].
Qed.

Lemma fold_step sp C m B w D : gmstep src sp C m B w ->
  NoDup D -> image C D ->
  (image B D) \/ (exists m' D' w', gmstep dst sp D m' D' w' /\ w' <= w /\ image B D').
Proof.
  intros G ND E. destruct G as [C v N F R L|C v V R|C v V M].
  - destruct (in_dec Nat.eq_dec (f v) D) as [Y|Y].
    + left. intro y; rewrite (E y). split.
      * intros [x [X <-]]; exists x; simpl; auto.
      * intros [x [[<-|X] <-]]; [apply E; assumption|eauto].
    + right. exists (Place (f v)),(f v :: D),0. split.
      * constructor; [apply nonsource| |apply (image_ready C)|pose proof (image_length _ _ ND E); lia]; auto.
      * split; [lia|]. intros y; simpl; rewrite (E y). split.
        -- intros [<-|[x [X <-]]]; eauto.
        -- intros [x [[<-|X] <-]]; eauto.
  - destruct (image_remove C D v E) as [A|A]; [auto|right].
    exists (Unplace (f v)),(del (f v) D),0. split; [|auto].
    apply gmstep_unplace; [apply E; eauto|eapply image_ready; eauto].
  - destruct (image_remove C D v E) as [A|A]; [auto|right].
    assert (Y : In (f v) D) by (apply E; eauto).
    destruct (all_ready_or_missing dst D (f v)) as [R|R].
    + exists (Unplace (f v)),(del (f v) D),0. split; [apply gmstep_unplace; auto|auto].
    + exists (Merge (f v)),(del (f v) D),1. split; [apply gmstep_merge; auto|auto].
Qed.

Lemma image_play sp C ms M B : gplay src sp C ms M B ->
  forall D, NoDup D -> image C D -> exists ns W F,
  gplay dst sp D ns W F /\ length ns <= length ms /\ W <= M /\ image B F.
Proof.
  intros P. induction P as [C|C m C1 w ms M B G P IH]; intros D ND E.
  - exists [],0,D; split; [constructor|simpl; auto].
  - destruct (fold_step _ _ _ _ _ _ G ND E) as [I|(n & D' & u & K & U & I)].
    + destruct (IH D ND I) as (ns & W & F & A & L & H & J).
      exists ns,W,F; simpl; intuition lia.
    + destruct (IH D' (gmstep_nodup _ _ _ _ _ _ K ND) I) as (ns & W & F & A & L & H & J).
      exists (n::ns),(u+W),F. split; [econstructor; eassumption|simpl; intuition lia].
Qed.
End Image.

(* Depth counts downwards from the root, and the second coordinate counts
   right turns. Thus both children on an inner diagonal have the same
   image when their paths differ only in the order of the turns. *)
Fixpoint address p := match p with
 | xH => (0,0)
 | xO q => let '(d,i) := address q in (S d,i)
 | xI q => let '(d,i) := address q in (S d,S i)
 end.
Definition cell d i := S (Cantor.to_nat (d,i)).
Definition folded v := match N.of_nat v with
 | N0 => 0 | Npos p => let '(d,i) := address p in cell d i end.
Definition triangle h v := match v with
 | 0 => [] | S z => let '(d,i) := Cantor.of_nat z in
   if (i <=? d) && (d <=? h) then
     if d <? h then [cell (S d) i; cell (S d) (S i)] else [0]
   else []
 end.

Lemma address_range p : let '(d,i) := address p in
  i <= d /\ 2^d <= Pos.to_nat p < 2^(S d).
Proof.
  induction p; simpl address; try destruct (address p) as [d i]; simpl in *;
    rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO, ?Nat.pow_succ_r' in *; lia.
Qed.

Lemma pos_nat_N p : N.of_nat (Pos.to_nat p) = N.pos p.
Proof. exact (N2Nat.id (N.pos p)). Qed.

Lemma folded_inputs h v : triangle h (folded v) = map folded (tpreds h v).
Proof.
  unfold folded at 1. remember (N.of_nat v) as n eqn:E.
  destruct n as [|p]; apply (f_equal N.to_nat) in E; rewrite Nat2N.id in E; subst v.
  - reflexivity.
  - change (N.to_nat (N.pos p)) with (Pos.to_nat p).
    pose proof (address_range p) as R. destruct (address p) as [d i] eqn:A.
    unfold cell at 1; cbn [triangle]; rewrite Cantor.cancel_of_to. unfold tpreds.
    assert (P := Pos2Nat.is_pos p).
    replace (Pos.to_nat p =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (i <=? d) with true by (symmetry; apply Nat.leb_le; lia).
    cbn [orb andb].
    destruct (le_lt_dec d h).
    + replace (d <=? h) with true by (symmetry; apply Nat.leb_le; lia).
      assert (T : Pos.to_nat p < 2 ^ S h).
      { eapply Nat.lt_le_trans; [apply R|apply Nat.pow_le_mono_r; lia]. }
      replace (2 ^ S h <=? Pos.to_nat p) with false by (symmetry; apply Nat.leb_gt; lia).
      destruct (lt_dec d h).
      * assert (T' : Pos.to_nat p < 2 ^ h).
        { eapply Nat.lt_le_trans; [apply R|apply Nat.pow_le_mono_r; lia]. }
        replace (Pos.to_nat p <? 2^h) with true by (symmetry; apply Nat.ltb_lt; lia).
        replace (d <? h) with true by (symmetry; apply Nat.ltb_lt; lia).
        replace (2*Pos.to_nat p+1) with (Pos.to_nat (xI p)) by (rewrite Pos2Nat.inj_xI; lia).
        replace (2*Pos.to_nat p) with (Pos.to_nat (xO p)) by (rewrite Pos2Nat.inj_xO; lia).
        unfold folded; cbn [map]; rewrite !pos_nat_N; cbn [address]; rewrite A; reflexivity.
      * assert (d=h) by lia; subst d. rewrite Nat.ltb_irrefl.
        replace (Pos.to_nat p <? 2^h) with false by (symmetry; apply Nat.ltb_ge; lia).
        reflexivity.
    + assert (T : 2 ^ S h <= Pos.to_nat p).
      { transitivity (2^d); [apply Nat.pow_le_mono_r; lia|lia]. }
      replace (d <=? h) with false by (symmetry; apply Nat.leb_gt; lia).
      replace (2^S h <=? Pos.to_nat p) with true by (symmetry; apply Nat.leb_le; lia).
      reflexivity.
Qed.

Theorem a_tree_play_folds_onto_the_triangle h sp ms M C :
  gplay (tpreds h) sp [] ms M C -> exists ns W D,
  gplay (triangle h) sp [] ns W D /\ length ns <= length ms /\ W <= M /\ image folded C D.
Proof.
  intros P. eapply (image_play (tpreds h) (triangle h) folded); auto.
  - intros v V. rewrite folded_inputs. destruct (tpreds h v); simpl; congruence.
  - intros v y Y. rewrite folded_inputs in Y. apply in_map_iff in Y as [x [<- X]].
    destruct (tpreds h x) as [|a l] eqn:N.
    + left. rewrite folded_inputs,N; reflexivity.
    + right. exists x. repeat split; auto; congruence.
  - exact P.
  - constructor.
  - intros y; simpl; firstorder.
Qed.
End BoardFolding.

From Coq Require Import List Bool Arith Lia.
Import ListNotations.
Module CountedPlays.
Open Scope nat_scope.

(* A certificate names the node touched at each tick. The board decides
   whether this places or lifts a penny, and the predecessors decide the
   cost of a lift. *)
Section Replay.
Variable pred : nat -> list nat.
Definition ready C v := forallb (fun u =>
  match pred u with [] => true | _ => memb u C end) (pred v).
Lemma ready_iff C v : ready C v = true <-> forall u, In u (pred v) -> covered pred C u.
Proof.
  unfold ready. rewrite forallb_forall. split; intros H u U; specialize (H u U);
  unfold covered in *; destruct (pred u);
  try solve [auto|right; apply memb_spec; assumption|apply memb_spec; intuition congruence].
Qed.

Fixpoint replay sp C vs : option (nat * list nat) :=
  match vs with
  | [] => Some (0,C)
  | v::rest =>
    if memb v C then
      match replay sp (del v C) rest with
      | Some (m,B) => Some ((if ready C v then 0 else 1)+m,B)
      | None => None end
    else if (match pred v with [] => false | _ => true end) && ready C v && (length C <? sp)
         then replay sp (v::C) rest else None
  end.

Lemma replay_sound vs sp C M B : replay sp C vs = Some (M,B) ->
  exists ms, gplay pred sp C ms M B /\ length ms = length vs.
Proof.
  revert C M B. induction vs as [|v vs IH]; intros C M B E; simpl in E.
  - inversion E; subst; exists []; split; [constructor|simpl; congruence].
  - destruct (memb v C) eqn:I.
    + apply memb_spec in I. destruct (replay sp (del v C) vs) as [[m D]|] eqn:R; try discriminate.
      destruct (IH _ _ _ R) as [ms [G L]]. inversion E; subst.
      destruct (ready C v) eqn:K.
      * exists (Unplace v :: ms). split; [eapply gplay_cons; [apply gmstep_unplace; [assumption|apply ready_iff; assumption]|exact G]|simpl; congruence].
      * assert (missing : exists u, In u (pred v) /\ ~ covered pred C u).
        { destruct (BoardFolding.all_ready_or_missing pred C v); auto.
          apply ready_iff in H. congruence. }
        exists (Merge v :: ms). split; [eapply gplay_cons; [apply gmstep_merge; eauto|exact G]|simpl; congruence].
    + apply memb_false in I. destruct (_ && _)%bool eqn:K in E; try discriminate.
      repeat rewrite andb_true_iff in K. destruct K as [[N R] L].
      destruct (IH _ _ _ E) as [ms [G T]]. exists (Place v :: ms). split.
      * replace M with (0+M) by lia. eapply gplay_cons; [apply gmstep_place|exact G].
        -- destruct (pred v); discriminate.
        -- assumption.
        -- apply ready_iff; assumption.
        -- apply Nat.ltb_lt; assumption.
      * simpl; congruence.
Qed.
End Replay.

Record witness := Witness { room : nat; marks : nat; ticks : nat; touches : list nat }.
Definition checked pred goal w :=
  match replay pred (room w) [] (touches w) with
  | Some (m,B) => (m =? marks w) && (length (touches w) =? ticks w) && memb goal B
  | None => false end.
Definition achievable pred goal w := exists ms B, gplay pred (room w) [] ms (marks w) B /\
  length ms = ticks w /\ In goal B.
Lemma checked_play pred goal w : checked pred goal w = true -> achievable pred goal w.
Proof.
  unfold checked. destruct (replay pred (room w) [] (touches w)) as [[m B]|] eqn:E; try discriminate.
  rewrite !andb_true_iff, !Nat.eqb_eq, memb_spec. intros [[-> L] I].
  destruct (replay_sound _ _ _ _ _ _ E) as [ms [P T]]. exists ms,B; intuition congruence.
Qed.

Definition height_two_plays := [
  Witness 4 0 10
     [4; 6; 5; 2; 4; 7; 5; 3; 6; 1]].
Theorem height_two_counts_are_attained : Forall (achievable (tpreds 2) 1) height_two_plays.
Proof.
  apply Forall_forall. intros w Hin. apply checked_play.
  assert (H : forallb (checked (tpreds 2) 1) height_two_plays = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. auto.
Qed.

Definition height_three_plays := [
  Witness 5 1 25
     [8; 10; 9; 11; 4; 8; 5; 9; 2; 5; 12; 10; 14; 11; 13; 4; 6; 12; 15; 13; 7; 14; 3; 15; 1];
  Witness 6 0 24
     [8; 12; 10; 13; 9; 6; 12; 11; 13; 4; 8; 5; 9; 2; 5; 14; 10; 15; 11; 7; 14; 3; 15; 1]].
Theorem height_three_counts_are_attained : Forall (achievable (tpreds 3) 1) height_three_plays.
Proof.
  apply Forall_forall. intros w Hin. apply checked_play.
  assert (H : forallb (checked (tpreds 3) 1) height_three_plays = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. auto.
Qed.

Definition height_four_plays := [
  Witness 6 5 56
     [16; 24; 18; 25; 17; 12; 24; 19; 25; 8; 16; 9; 17; 4; 9; 26; 18; 27; 19; 13; 8; 6; 13; 28; 26;
      30; 27; 29; 12; 14; 28; 31; 29; 15; 30; 7; 31; 3; 7; 20; 14; 22; 15; 21; 6; 10; 20; 23;
      21; 11; 22; 5; 23; 2; 5; 1];
  Witness 8 0 54
     [16; 24; 18; 17; 19; 8; 9; 4; 8; 26; 16; 25; 17; 27; 9; 12; 18; 13; 19; 6; 12; 28; 24; 30; 25;
      29; 13; 31; 26; 14; 28; 15; 29; 7; 27; 3; 7; 20; 15; 22; 30; 21; 31; 10; 20; 23; 21; 11;
      22; 5; 23; 2; 5; 1]].
Theorem height_four_counts_are_attained : Forall (achievable (tpreds 4) 1) height_four_plays.
Proof.
  apply Forall_forall. intros w Hin. apply checked_play.
  assert (H : forallb (checked (tpreds 4) 1) height_four_plays = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. auto.
Qed.

Definition height_five_plays := [
  Witness 7 1 241
     [32; 36; 34; 38; 33; 37; 16; 32; 39; 33; 18; 36; 19; 38; 35; 37; 17; 34; 8; 39; 35; 9; 4; 8; 32;
      9; 33; 16; 40; 32; 33; 34; 35; 17; 42; 34; 35; 36; 37; 18; 41; 36; 20; 40; 37; 38; 39; 19;
      43; 38; 21; 39; 10; 21; 44; 42; 46; 43; 40; 20; 45; 40; 47; 41; 22; 44; 23; 46; 11; 45; 5;
      47; 2; 5; 11; 44; 45; 22; 44; 45; 46; 47; 23; 46; 47; 40; 42; 41; 20; 40; 43; 41; 21; 10;
      21; 42; 43; 40; 41; 20; 40; 41; 32; 34; 33; 35; 16; 32; 17; 33; 8; 17; 36; 34; 37; 35; 18;
      36; 37; 32; 33; 16; 38; 32; 39; 33; 19; 38; 9; 4; 9; 38; 19; 38; 39; 36; 37; 18; 36; 37;
      32; 34; 33; 35; 16; 32; 17; 8; 48; 17; 50; 34; 49; 35; 24; 48; 32; 16; 51; 32; 25; 33; 12;
      25; 52; 50; 54; 51; 48; 24; 53; 48; 55; 49; 26; 52; 27; 54; 13; 53; 6; 13; 54; 27; 54; 55;
      52; 53; 26; 52; 53; 48; 50; 49; 24; 48; 51; 49; 25; 12; 56; 25; 58; 50; 57; 51; 28; 56;
      57; 48; 49; 24; 59; 48; 29; 49; 14; 29; 60; 58; 61; 59; 30; 60; 61; 56; 57; 28; 62; 56;
      63; 57; 31; 62; 15; 31; 7; 63; 3; 7; 1];
  Witness 7 2 183
     [32; 36; 34; 38; 33; 37; 16; 32; 39; 33; 18; 36; 19; 38; 35; 37; 17; 34; 8; 39; 35; 9; 4; 8; 32;
      9; 33; 16; 40; 32; 41; 33; 20; 40; 41; 34; 35; 17; 44; 34; 45; 35; 22; 44; 45; 36; 37; 18;
      42; 36; 37; 38; 39; 19; 43; 38; 21; 39; 10; 21; 46; 42; 47; 43; 23; 46; 11; 47; 5; 11; 2;
      4; 11; 5; 11; 44; 45; 22; 48; 44; 45; 46; 47; 23; 46; 47; 42; 43; 21; 10; 50; 21; 49; 42;
      24; 48; 43; 40; 41; 20; 51; 40; 25; 41; 12; 25; 52; 50; 54; 51; 48; 24; 53; 48; 55; 49;
      26; 52; 27; 54; 13; 53; 6; 13; 54; 27; 54; 55; 52; 53; 26; 52; 53; 48; 50; 49; 24; 48; 51;
      49; 25; 12; 56; 25; 58; 50; 57; 51; 28; 56; 57; 48; 49; 24; 59; 48; 29; 49; 14; 29; 60;
      58; 61; 59; 30; 60; 61; 56; 57; 28; 62; 56; 63; 57; 31; 62; 15; 31; 7; 63; 3; 7; 1];
  Witness 7 3 167
     [32; 36; 34; 38; 33; 37; 16; 32; 39; 33; 18; 36; 19; 38; 35; 37; 17; 34; 8; 39; 35; 9; 4; 8; 32;
      9; 33; 16; 40; 32; 41; 33; 20; 40; 41; 34; 35; 17; 44; 34; 45; 35; 22; 44; 45; 36; 37; 18;
      42; 36; 37; 38; 39; 19; 43; 38; 21; 39; 10; 21; 46; 42; 47; 43; 23; 46; 11; 47; 5; 11; 2;
      4; 11; 5; 11; 44; 45; 22; 48; 44; 45; 46; 47; 23; 46; 47; 42; 43; 21; 10; 50; 21; 49; 42;
      24; 48; 43; 40; 41; 20; 51; 40; 25; 41; 12; 25; 52; 50; 54; 51; 48; 24; 53; 48; 55; 49;
      26; 52; 27; 54; 13; 53; 6; 13; 56; 12; 54; 27; 58; 54; 57; 55; 28; 56; 57; 52; 53; 26; 59;
      52; 29; 53; 14; 29; 60; 58; 61; 59; 30; 60; 61; 56; 57; 28; 62; 56; 63; 57; 31; 62; 15;
      31; 7; 63; 3; 7; 1];
  Witness 7 13 119
     [32; 34; 33; 35; 16; 17; 8; 16; 36; 32; 38; 33; 37; 17; 39; 34; 18; 36; 19; 37; 9; 35; 4; 9; 40;
      19; 44; 38; 42; 39; 45; 18; 41; 8; 22; 44; 43; 45; 20; 40; 21; 41; 10; 21; 46; 42; 47; 43;
      23; 46; 11; 47; 5; 20; 2; 5; 48; 11; 56; 22; 50; 23; 57; 10; 49; 4; 28; 56; 51; 57; 24;
      48; 25; 49; 12; 25; 58; 50; 59; 51; 29; 24; 14; 29; 60; 58; 62; 59; 61; 28; 30; 60; 63;
      61; 31; 62; 15; 63; 7; 15; 52; 30; 54; 31; 53; 14; 26; 52; 55; 53; 27; 54; 13; 27; 6; 55;
      3; 6; 1];
  Witness 8 0 190
     [32; 40; 34; 33; 35; 16; 17; 8; 16; 42; 32; 41; 33; 43; 17; 20; 34; 21; 35; 10; 20; 44; 40; 46;
      41; 45; 21; 47; 42; 22; 44; 23; 43; 11; 23; 36; 46; 38; 47; 44; 22; 37; 44; 39; 45; 18;
      36; 19; 38; 9; 37; 4; 9; 39; 5; 2; 5; 9; 4; 9; 36; 37; 18; 36; 37; 38; 39; 19; 38; 39; 32;
      34; 33; 16; 32; 35; 33; 17; 8; 17; 34; 35; 32; 33; 16; 32; 33; 40; 42; 41; 43; 20; 40; 21;
      10; 21; 42; 43; 40; 20; 40; 41; 44; 46; 45; 47; 22; 23; 11; 48; 22; 52; 44; 50; 45; 54;
      23; 49; 46; 53; 47; 24; 48; 55; 49; 26; 52; 27; 54; 51; 53; 25; 50; 12; 55; 51; 13; 6; 12;
      48; 13; 49; 24; 56; 48; 49; 50; 51; 25; 58; 50; 51; 52; 53; 26; 57; 52; 28; 56; 53; 54;
      55; 27; 59; 54; 29; 55; 14; 29; 60; 58; 62; 59; 56; 28; 61; 56; 63; 57; 30; 60; 31; 62;
      15; 61; 7; 15; 3; 63; 1];
  Witness 8 1 168
     [32; 36; 34; 38; 33; 37; 35; 18; 36; 16; 32; 39; 33; 19; 38; 17; 37; 8; 17; 9; 34; 4; 9; 38; 19;
      40; 38; 41; 39; 20; 40; 41; 36; 37; 18; 44; 36; 45; 37; 22; 44; 45; 34; 17; 8; 42; 17; 46;
      34; 43; 35; 21; 42; 47; 43; 23; 46; 47; 32; 33; 16; 10; 32; 11; 33; 5; 10; 2; 4; 10; 5;
      48; 10; 49; 11; 24; 48; 49; 40; 41; 20; 52; 40; 53; 41; 26; 52; 53; 42; 43; 21; 50; 42;
      51; 43; 25; 50; 51; 44; 45; 22; 54; 44; 55; 45; 27; 54; 55; 46; 47; 23; 12; 46; 13; 47; 6;
      12; 48; 13; 49; 24; 56; 48; 49; 50; 51; 25; 58; 50; 51; 52; 53; 26; 57; 52; 28; 56; 53;
      54; 55; 27; 59; 54; 29; 55; 14; 29; 60; 58; 62; 59; 56; 28; 61; 56; 63; 57; 30; 60; 31;
      62; 15; 61; 7; 15; 3; 63; 1];
  Witness 8 2 156
     [32; 36; 34; 38; 33; 37; 35; 18; 36; 16; 32; 39; 33; 19; 38; 17; 37; 8; 17; 9; 34; 4; 9; 38; 19;
      40; 38; 41; 39; 20; 40; 41; 36; 37; 18; 44; 36; 45; 37; 22; 44; 45; 34; 17; 8; 42; 17; 46;
      34; 43; 35; 21; 42; 47; 43; 23; 46; 47; 32; 33; 16; 10; 32; 11; 33; 5; 10; 2; 4; 10; 5;
      48; 10; 40; 11; 41; 20; 50; 40; 41; 42; 43; 21; 49; 42; 43; 44; 45; 22; 51; 44; 45; 46;
      47; 23; 24; 46; 25; 47; 12; 24; 56; 48; 58; 49; 57; 25; 59; 50; 28; 56; 29; 51; 14; 29;
      60; 58; 62; 59; 56; 28; 61; 56; 63; 57; 30; 60; 31; 61; 15; 31; 52; 62; 53; 63; 26; 52;
      53; 60; 61; 30; 54; 60; 55; 61; 27; 54; 13; 55; 6; 13; 26; 7; 3; 7; 1];
  Witness 8 3 144
     [32; 36; 34; 38; 33; 37; 35; 18; 36; 16; 32; 39; 33; 19; 38; 17; 37; 8; 17; 9; 34; 4; 9; 38; 19;
      40; 38; 39; 36; 37; 18; 42; 36; 37; 34; 17; 8; 41; 17; 43; 34; 35; 32; 33; 16; 20; 32; 21;
      33; 10; 20; 44; 40; 46; 41; 45; 21; 47; 42; 22; 44; 23; 46; 11; 45; 5; 43; 2; 5; 48; 11;
      50; 10; 49; 4; 46; 23; 51; 46; 47; 44; 45; 22; 24; 44; 25; 45; 12; 24; 56; 48; 58; 49; 57;
      25; 59; 50; 28; 56; 29; 51; 14; 29; 60; 58; 62; 59; 56; 28; 61; 56; 63; 57; 30; 60; 31;
      61; 15; 31; 52; 62; 53; 63; 26; 52; 53; 60; 61; 30; 54; 60; 55; 61; 27; 54; 13; 55; 6; 13;
      26; 7; 3; 7; 1];
  Witness 9 0 161
     [32; 36; 34; 38; 33; 37; 35; 39; 16; 32; 18; 36; 17; 37; 8; 17; 19; 38; 34; 9; 4; 9; 38; 19; 48;
      38; 49; 39; 24; 48; 49; 36; 37; 18; 52; 36; 53; 37; 26; 52; 53; 34; 17; 8; 50; 17; 54; 34;
      51; 35; 25; 50; 55; 51; 27; 54; 32; 16; 13; 32; 12; 33; 6; 13; 56; 12; 54; 27; 60; 54; 57;
      55; 28; 56; 61; 57; 30; 60; 61; 52; 53; 26; 58; 52; 59; 53; 29; 58; 59; 48; 49; 24; 62;
      48; 63; 49; 31; 62; 63; 50; 51; 25; 14; 50; 15; 51; 7; 14; 56; 15; 57; 28; 40; 56; 57; 58;
      59; 29; 42; 58; 59; 60; 61; 30; 41; 60; 20; 40; 61; 62; 63; 31; 43; 62; 21; 63; 10; 21;
      44; 42; 46; 43; 40; 20; 45; 40; 47; 41; 22; 44; 23; 46; 11; 45; 5; 47; 2; 5; 11; 3; 1];
  Witness 9 1 147
     [32; 36; 34; 38; 33; 37; 35; 39; 16; 32; 18; 36; 17; 37; 8; 17; 19; 38; 34; 9; 4; 9; 38; 19; 40;
      38; 41; 39; 20; 40; 41; 36; 37; 18; 44; 36; 45; 37; 22; 44; 45; 34; 17; 8; 42; 17; 46; 34;
      43; 35; 21; 42; 47; 43; 23; 46; 11; 47; 32; 16; 10; 32; 5; 33; 2; 5; 48; 10; 56; 11; 40;
      4; 41; 20; 50; 40; 41; 42; 43; 21; 49; 42; 43; 44; 45; 22; 51; 44; 45; 46; 47; 23; 24; 46;
      25; 47; 12; 24; 58; 48; 57; 49; 59; 25; 28; 50; 29; 51; 14; 28; 60; 56; 62; 57; 61; 29;
      63; 58; 30; 60; 31; 59; 15; 31; 52; 62; 54; 63; 60; 30; 53; 60; 55; 61; 26; 52; 27; 54;
      13; 53; 6; 13; 55; 7; 3; 7; 1];
  Witness 9 2 135
     [32; 36; 34; 38; 33; 37; 35; 39; 16; 32; 18; 36; 17; 37; 8; 17; 19; 38; 34; 9; 4; 9; 38; 19; 40;
      38; 41; 39; 20; 40; 41; 36; 37; 18; 44; 36; 37; 34; 17; 8; 46; 17; 45; 34; 47; 35; 32; 16;
      22; 32; 23; 33; 11; 22; 42; 44; 43; 45; 21; 23; 10; 46; 5; 47; 2; 5; 48; 10; 56; 21; 50;
      42; 49; 43; 51; 11; 40; 4; 41; 20; 24; 40; 25; 41; 12; 24; 58; 48; 57; 49; 59; 25; 28; 50;
      29; 51; 14; 28; 60; 56; 62; 57; 61; 29; 63; 58; 30; 60; 31; 59; 15; 31; 52; 62; 54; 63;
      60; 30; 53; 60; 55; 61; 26; 52; 27; 54; 13; 53; 6; 13; 55; 7; 3; 7; 1];
  Witness 9 3 123
     [32; 36; 34; 38; 33; 35; 16; 17; 8; 16; 37; 32; 39; 33; 18; 17; 19; 34; 9; 35; 4; 9; 40; 18; 44;
      36; 42; 37; 45; 19; 41; 38; 22; 44; 43; 45; 20; 39; 21; 8; 10; 20; 46; 40; 47; 41; 23; 21;
      11; 42; 5; 43; 2; 5; 48; 11; 56; 23; 50; 46; 49; 47; 51; 10; 44; 4; 45; 22; 24; 44; 25;
      45; 12; 24; 58; 48; 57; 49; 59; 25; 28; 50; 29; 51; 14; 28; 60; 56; 62; 57; 61; 29; 63;
      58; 30; 60; 31; 59; 15; 31; 52; 62; 54; 63; 60; 30; 53; 60; 55; 61; 26; 52; 27; 54; 13;
      53; 6; 13; 55; 7; 3; 7; 1]].
Theorem height_five_counts_are_attained : Forall (achievable (tpreds 5) 1) height_five_plays.
Proof.
  apply Forall_forall. intros w Hin. apply checked_play.
  assert (H : forallb (checked (tpreds 5) 1) height_five_plays = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. auto.
Qed.

Definition triangle_five_plays := [
  Witness 7 1 41
     [16; 23; 31; 40; 11; 17; 7; 11; 16; 24; 12; 17; 23; 50; 32; 50; 18; 24; 31; 40; 50; 61; 41; 50;
      61; 25; 13; 25; 40; 41; 50; 32; 40; 50; 4; 8; 2; 4; 5; 8; 1];
  Witness 7 2 37
     [16; 23; 31; 40; 11; 17; 7; 11; 16; 24; 12; 17; 23; 50; 32; 50; 18; 24; 31; 40; 50; 61; 41; 50;
      61; 25; 13; 25; 32; 41; 4; 8; 2; 4; 5; 8; 1];
  Witness 7 3 35
     [16; 23; 31; 40; 11; 17; 7; 11; 16; 24; 12; 17; 23; 31; 50; 61; 32; 40; 41; 50; 61; 18; 24; 25;
      13; 25; 32; 41; 4; 8; 2; 4; 5; 8; 1]].
Theorem triangle_five_counts_are_attained : Forall (achievable (BoardFolding.triangle 5) (BoardFolding.cell 0 0)) triangle_five_plays.
Proof.
  apply Forall_forall. intros w Hin. apply checked_play.
  assert (H : forallb (checked (BoardFolding.triangle 5) (BoardFolding.cell 0 0)) triangle_five_plays = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. auto.
Qed.

Definition height_six_one_mark_plays := [
  Witness 8 1 936
     [64; 65; 32; 65; 64; 66; 67; 33; 67; 66; 16; 66; 67; 33; 67; 66; 64; 65; 32; 65; 64; 68; 69; 34;
      69; 68; 70; 71; 35; 71; 70; 17; 8; 17; 70; 71; 35; 71; 70; 68; 69; 34; 69; 68; 64; 65; 32;
      65; 64; 66; 67; 33; 67; 66; 16; 66; 67; 33; 67; 66; 64; 65; 32; 65; 64; 72; 73; 36; 73;
      72; 74; 75; 37; 75; 74; 18; 74; 75; 37; 75; 74; 72; 73; 36; 73; 72; 76; 77; 38; 77; 76;
      78; 79; 39; 79; 78; 19; 9; 19; 4; 19; 9; 19; 78; 79; 39; 79; 78; 76; 77; 38; 77; 76; 72;
      73; 36; 73; 72; 74; 75; 37; 75; 74; 18; 74; 75; 37; 75; 74; 72; 73; 36; 73; 72; 64; 65;
      32; 65; 64; 66; 67; 33; 67; 66; 16; 66; 67; 33; 67; 66; 64; 65; 32; 65; 64; 68; 69; 34;
      69; 68; 70; 71; 35; 71; 70; 17; 8; 17; 70; 71; 35; 71; 70; 68; 69; 34; 69; 68; 64; 65; 32;
      65; 64; 66; 67; 33; 67; 66; 16; 66; 67; 33; 67; 66; 64; 65; 32; 65; 64; 80; 81; 40; 81;
      80; 82; 83; 41; 83; 82; 20; 82; 83; 41; 83; 82; 80; 81; 40; 81; 80; 84; 85; 42; 85; 84;
      86; 87; 43; 87; 86; 21; 10; 21; 86; 87; 43; 87; 86; 84; 85; 42; 85; 84; 80; 81; 40; 81;
      80; 82; 83; 41; 83; 82; 20; 82; 83; 41; 83; 82; 80; 81; 40; 81; 80; 88; 89; 44; 89; 88;
      90; 91; 45; 91; 90; 22; 90; 91; 45; 91; 90; 88; 89; 44; 89; 88; 92; 93; 46; 93; 92; 94;
      95; 47; 95; 94; 23; 11; 23; 5; 2; 5; 23; 11; 23; 94; 95; 47; 95; 94; 92; 93; 46; 93; 92;
      88; 89; 44; 89; 88; 90; 91; 45; 91; 90; 22; 90; 91; 45; 91; 90; 88; 89; 44; 89; 88; 80;
      81; 40; 81; 80; 82; 83; 41; 83; 82; 20; 82; 83; 41; 83; 82; 80; 81; 40; 81; 80; 84; 85;
      42; 85; 84; 86; 87; 43; 87; 86; 21; 10; 21; 86; 87; 43; 87; 86; 84; 85; 42; 85; 84; 80;
      81; 40; 81; 80; 82; 83; 41; 83; 82; 20; 82; 83; 41; 83; 82; 80; 81; 40; 81; 80; 64; 65;
      32; 65; 64; 66; 67; 33; 67; 66; 16; 66; 67; 33; 67; 66; 64; 65; 32; 65; 64; 68; 69; 34;
      69; 68; 70; 71; 35; 71; 70; 17; 8; 17; 70; 71; 35; 71; 70; 68; 69; 34; 69; 68; 64; 65; 32;
      65; 64; 66; 67; 33; 67; 66; 16; 66; 67; 33; 67; 66; 64; 65; 32; 65; 64; 72; 73; 36; 73;
      72; 74; 75; 37; 75; 74; 18; 74; 75; 37; 75; 74; 72; 73; 36; 73; 72; 76; 77; 38; 77; 76;
      78; 79; 39; 79; 78; 19; 9; 19; 4; 19; 9; 19; 78; 79; 39; 79; 78; 76; 77; 38; 77; 76; 72;
      73; 36; 73; 72; 74; 75; 37; 75; 74; 18; 74; 75; 37; 75; 74; 72; 73; 36; 73; 72; 64; 65;
      32; 65; 64; 66; 67; 33; 67; 66; 16; 66; 67; 33; 67; 66; 64; 65; 32; 65; 64; 68; 69; 34;
      69; 68; 70; 71; 35; 71; 70; 17; 8; 17; 70; 71; 35; 71; 70; 68; 69; 34; 69; 68; 64; 65; 32;
      65; 64; 66; 67; 33; 67; 66; 16; 66; 67; 33; 67; 66; 64; 65; 32; 65; 64; 96; 97; 48; 97;
      96; 98; 99; 49; 99; 98; 24; 98; 99; 49; 99; 98; 96; 97; 48; 97; 96; 100; 101; 50; 101;
      100; 102; 103; 51; 103; 102; 25; 12; 25; 102; 103; 51; 103; 102; 100; 101; 50; 101; 100;
      96; 97; 48; 97; 96; 98; 99; 49; 99; 98; 24; 98; 99; 49; 99; 98; 96; 97; 48; 97; 96; 104;
      105; 52; 105; 104; 106; 107; 53; 107; 106; 26; 106; 107; 53; 107; 106; 104; 105; 52; 105;
      104; 108; 109; 54; 109; 108; 110; 111; 55; 111; 110; 27; 13; 27; 6; 27; 13; 27; 110; 111;
      55; 111; 110; 108; 109; 54; 109; 108; 104; 105; 52; 105; 104; 106; 107; 53; 107; 106; 26;
      106; 107; 53; 107; 106; 104; 105; 52; 105; 104; 96; 97; 48; 97; 96; 98; 99; 49; 99; 98;
      24; 98; 99; 49; 99; 98; 96; 97; 48; 97; 96; 100; 101; 50; 101; 100; 102; 103; 51; 103;
      102; 25; 12; 25; 102; 103; 51; 103; 102; 100; 101; 50; 101; 100; 96; 97; 48; 97; 96; 98;
      99; 49; 99; 98; 24; 98; 99; 49; 99; 98; 96; 97; 48; 97; 96; 112; 113; 56; 113; 112; 114;
      115; 57; 115; 114; 28; 114; 115; 57; 115; 114; 112; 113; 56; 113; 112; 116; 117; 58; 117;
      116; 118; 119; 59; 119; 118; 29; 14; 29; 118; 119; 59; 119; 118; 116; 117; 58; 117; 116;
      112; 113; 56; 113; 112; 114; 115; 57; 115; 114; 28; 114; 115; 57; 115; 114; 112; 113; 56;
      113; 112; 120; 121; 60; 121; 120; 122; 123; 61; 123; 122; 30; 122; 123; 61; 123; 122; 120;
      121; 60; 121; 120; 124; 125; 62; 125; 124; 126; 127; 63; 127; 126; 31; 15; 31; 7; 14; 31;
      15; 31; 126; 127; 63; 127; 126; 124; 125; 62; 125; 124; 120; 121; 60; 121; 120; 122; 123;
      61; 123; 122; 30; 122; 123; 61; 123; 122; 120; 121; 60; 121; 120; 3; 1; 3]].
Theorem height_six_one_mark_counts_are_attained : Forall (achievable (tpreds 6) 1) height_six_one_mark_plays.
Proof.
  apply Forall_forall. intros w Hin. apply checked_play.
  assert (H : forallb (checked (tpreds 6) 1) height_six_one_mark_plays = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. auto.
Qed.
End CountedPlays.
Print Assumptions BoardFolding.a_tree_play_folds_onto_the_triangle.
Print Assumptions CountedPlays.height_five_counts_are_attained.
Print Assumptions CountedPlays.triangle_five_counts_are_attained.
Print Assumptions CountedPlays.height_six_one_mark_counts_are_attained.

From Coq Require Import List Bool Arith Lia Cantor.
Import ListNotations BoardFolding.
Module PyramidRoom.
Open Scope nat_scope.
Lemma cell_inj d i a b : cell d i = cell a b -> d=a /\ i=b.
Proof. unfold cell; intros [=E]. pose proof (Cantor.to_nat_inj (d,i) (a,b) E) as F; inversion F; auto. Qed.

(* A cell in this cone can be reached by taking left and right children
   starting at (d,i). The extreme columns each form a single path. *)
Definition cone d i v := exists a b, v = cell a b /\ d <= a /\ i <= b /\ b+d <= i+a.
Definition edge d i (right : bool) v := exists k, v = cell (d+k) (if right then i+k else i).
Lemma in_own_cone d i : cone d i (cell d i).
Proof. exists d,i; repeat split; lia. Qed.
Lemma deeper d i j v : i <= j <= S i -> cone (S d) j v -> cone d i v.
Proof. intros H [a [b [-> K]]]; exists a,b; intuition lia. Qed.
Lemma outside_left d i v : edge (S d) (S i) true v -> ~cone (S d) i v.
Proof.
  intros [k ->] [a [b [E K]]]. apply cell_inj in E as [A B]; lia.
Qed.
Lemma outside_right d i v : edge (S d) i false v -> ~cone (S d) (S i) v.
Proof.
  intros [k ->] [a [b [E K]]]. apply cell_inj in E as [A B]; lia.
Qed.
Lemma edge_cone d i s v : edge d i s v -> cone d i v.
Proof. intros [k ->]. destruct s; eexists; eexists; split; try reflexivity; lia. Qed.

Fixpoint sealed n d i C :=
  memb (cell d i) C || match n with
  | 0 => false
  | S k => sealed k (S d) i C && sealed k (S d) (S i) C end.

Lemma sealed_local n : forall d i C D,
  (forall v, cone d i v -> In v C <-> In v D) -> sealed n d i C = sealed n d i D.
Proof.
  induction n; intros d i C D H; cbn [sealed];
  assert (E : memb (cell d i) C = memb (cell d i) D)
    by (apply eq_true_iff_eq; rewrite !memb_spec; apply H, in_own_cone);
  rewrite E; [reflexivity|].
  rewrite (IHn (S d) i C D), (IHn (S d) (S i) C D); try reflexivity.
  all: intros; apply H; eapply (deeper d i); [|eassumption]; lia.
Qed.

Lemma sealed_more n : forall d i C D, incl C D -> sealed n d i C = true -> sealed n d i D = true.
Proof.
  induction n; intros d i C D H; cbn [sealed]; rewrite !orb_true_iff, !memb_spec;
    [intuition|rewrite !andb_true_iff; intuition eauto].
Qed.
Lemma sealed_empty n : forall d i, sealed n d i [] = false.
Proof. induction n; intros; cbn [sealed memb]; rewrite ?IHn; reflexivity. Qed.

Lemma edge_hit n : forall d i C s, sealed n d i C = true -> exists x, In x C /\ edge d i s x.
Proof.
  induction n; intros d i C s H; cbn [sealed] in H; apply orb_true_iff in H as [H|H];
    try solve [apply memb_spec in H; exists (cell d i); split; [assumption|exists 0; rewrite !Nat.add_0_r; destruct s; reflexivity]];
    try discriminate.
  apply andb_true_iff in H as [L R].
  destruct s; [destruct (IHn _ _ _ true R) as [x [X [k E]]]|destruct (IHn _ _ _ false L) as [x [X [k E]]]].
  all: exists x; split; [assumption|]; exists (S k); rewrite E; f_equal; lia.
Qed.

Definition cut n d i C := exists L, NoDup L /\ length L = S n /\ incl L C /\
  (forall x, In x L -> cone d i x) /\
  (forall x, In x L -> sealed n d i (del x L) = false).

(* Keep the cut from the newly closed child and one pebble on the
   opposite outer edge. That edge misses the whole cone of the child. *)
Lemma extend_cut n d i j k s C :
  (j=i /\ k=S i /\ s=true) \/ (j=S i /\ k=i /\ s=false) ->
  cut n (S d) j C -> sealed n (S d) k C = true -> cut (S n) d i C.
Proof.
  intros side (L & nd & len & sub & inside & openL) closed.
  destruct (edge_hit n _ _ C s closed) as [x [X edgeX]].
  assert (apart : forall y, edge (S d) k s y -> ~ cone (S d) j y).
  { destruct side as [(-> & -> & ->)|(-> & -> & ->)]; auto using outside_left,outside_right. }
  assert (fresh : ~ In x L) by (intro H; apply (apart x edgeX),inside; assumption).
  assert (inside' : forall y, In y (x::L) -> exists a b, y=cell a b /\ S d<=a).
  { intros y [<-|Y]; [destruct (edge_cone _ _ _ _ edgeX) as (a & b & E & K)|destruct (inside y Y) as (a & b & E & K)];
      exists a,b; tauto. }
  assert (root : ~ In (cell d i) (x::L)).
  { intro H. destruct (inside' _ H) as (a & b & E & K). apply cell_inj in E; lia. }
  exists (x::L). split; [constructor; auto|]. split; [simpl; lia|].
  split; [intros y [<-|Y]; auto|]. split.
  - intros y [<-|Y].
    + apply (deeper d i k); [destruct side as [(? & ? & ?)|(? & ? & ?)]; lia|eapply edge_cone; exact edgeX].
    + apply (deeper d i j); [destruct side as [(? & ? & ?)|(? & ? & ?)]; lia|auto].
  - intros y Y. cbn [sealed].
    assert (R : memb (cell d i) (del y (x::L)) = false)
      by (apply memb_false; rewrite in_del; tauto).
    rewrite R; cbn [orb]. apply andb_false_iff.
    assert (suffices : sealed n (S d) j (del y (x::L)) = false \/
                       sealed n (S d) k (del y (x::L)) = false ->
                       sealed n (S d) i (del y (x::L)) = false \/
                       sealed n (S d) (S i) (del y (x::L)) = false).
    { destruct side as [(-> & -> & ->)|(-> & -> & ->)]; tauto. }
    apply suffices. destruct Y as [<-|Y].
    + right. apply not_true_is_false. intro H.
      destruct (edge_hit _ _ _ _ s H) as [z [Z Ez]]. apply in_del in Z as [[E|Z] N]; [congruence|].
      apply (apart z Ez),inside; assumption.
    + left. rewrite <- (openL y Y). apply sealed_local. intros z Cz.
      rewrite !in_del. simpl. assert (z<>x) by (intro E; subst z; exact (apart x edgeX Cz)). intuition congruence.
Qed.

Lemma closes_at_base n : forall d i C x t,
  x=cell (d+n) t -> sealed n d i C = false ->
  sealed n d i (x::C) = true -> cut n d i (x::C).
Proof.
  induction n; intros d i C x t E before after.
  - cbn [sealed] in *. rewrite !orb_false_r in *.
    apply memb_false in before. apply memb_spec in after as [K|K]; [clear E; subst x|contradiction].
    exists [cell d i]. split; [repeat constructor; simpl; auto|]. split; [reflexivity|].
    split; [intros u [<-|[]]; left; reflexivity|]. split.
    + intros u [<-|[]]; apply in_own_cone.
    + intros u [<-|[]]; cbn [sealed]; rewrite orb_false_r. apply memb_false; rewrite in_del; tauto.
  - assert (D : cell d i <> x) by (rewrite E; intro Q; apply cell_inj in Q; lia).
    cbn [sealed] in before,after. apply orb_false_iff in before as [B K].
    assert (B' : memb (cell d i) (x::C) = false) by (apply memb_false in B; apply memb_false; simpl; intuition congruence).
    rewrite B',orb_false_l in after; apply andb_true_iff in after as [L R].
    apply andb_false_iff in K as [K|K].
    + apply (extend_cut n d i i (S i) true); [auto|eapply IHn; [rewrite E; f_equal; lia|exact K|exact L]|exact R].
    + apply (extend_cut n d i (S i) i false); [auto|eapply IHn; [rewrite E; f_equal; lia|exact K|exact R]|exact L].
Qed.

Lemma ready_inner n : forall d i C a b, a < d+n ->
  In (cell (S a) b) C -> In (cell (S a) (S b)) C ->
  sealed n d i (cell a b::C) = sealed n d i C.
Proof.
  induction n; intros d i C a b below L R; cbn [sealed].
  - assert (cell a b <> cell d i) by (intro E; apply cell_inj in E; lia).
    rewrite !orb_false_r; apply eq_true_iff_eq; rewrite !memb_spec; simpl; intuition.
  - destruct (Nat.eq_dec (cell a b) (cell d i)) as [E|E].
    + apply cell_inj in E as [-> ->].
      assert (L0 : memb (cell (S d) i) C = true) by (apply memb_spec; exact L).
      assert (R0 : memb (cell (S d) (S i)) C = true) by (apply memb_spec; exact R).
      assert (L1 : sealed n (S d) i C = true) by (destruct n; cbn [sealed]; rewrite L0; reflexivity).
      assert (R1 : sealed n (S d) (S i) C = true) by (destruct n; cbn [sealed]; rewrite R0; reflexivity).
      assert (V : memb (cell d i) (cell d i::C) = true) by (apply memb_spec; left; reflexivity).
      rewrite V,L1,R1,andb_true_r,orb_true_r; reflexivity.
    + assert (V : memb (cell d i) (cell a b::C) = memb (cell d i) C)
        by (apply eq_true_iff_eq; rewrite !memb_spec; simpl; intuition).
      rewrite V, !IHn by (auto; lia). reflexivity.
Qed.

Lemma triangle_at h d i : i<=d -> d<=h ->
  triangle h (cell d i) = if d <? h then [cell (S d) i;cell (S d) (S i)] else [0].
Proof.
  intros A B. unfold triangle,cell at 1. rewrite Cantor.cancel_of_to.
  apply Nat.leb_le in A,B. rewrite A,B; reflexivity.
Qed.

Lemma sealed_below n : forall d i C a b, d+n < a ->
  sealed n d i (cell a b::C) = sealed n d i C.
Proof.
  induction n; intros; cbn [sealed];
    assert (cell d i <> cell a b) by (intro E; apply cell_inj in E; lia);
    assert (V : memb (cell d i) (cell a b::C) = memb (cell d i) C)
      by (apply eq_true_iff_eq; rewrite !memb_spec; simpl; intuition congruence);
    rewrite V; [reflexivity|rewrite !IHn by lia; reflexivity].
Qed.

Section Floor.
Variable pred : nat -> list nat.
Variable h : nat.
Hypothesis source_zero : pred 0 = [].
Hypothesis children : forall d i C, d < h -> pred (cell d i) <> [] ->
  (forall u, In u (pred (cell d i)) -> covered pred C u) ->
  In (cell (S d) i) C /\ In (cell (S d) (S i)) C.
Definition snug h sp C := sealed h 0 0 C = false \/
  (length C = sp /\ h+1 <= length C /\ forall v, In v C -> sealed h 0 0 (del v C) = false).

Lemma snug_step sp C m D w : sp <= h+1 -> NoDup C ->
  gmstep pred sp C m D w -> snug h sp C -> snug h sp D.
Proof.
  intros space ND step Sg.
  assert (remove : forall v, In v C -> snug h sp (del v C)).
  { intros v V. left. destruct Sg as [O|[_ [_ T]]]; [|apply T; exact V].
    apply not_true_is_false. intro F. apply (sealed_more _ _ _ _ C) in F; [congruence|].
    intros x H; apply in_del in H; tauto. }
  destruct step as [C v N F Ready L| |]; [|apply remove; assumption..].
  destruct Sg as [O|[T _]]; [|lia].
  destruct v as [|z]; [congruence|]. remember (Cantor.of_nat z) as p eqn:E.
  destruct p as [d i].
  assert (V : S z = cell d i) by (unfold cell; rewrite E,Cantor.cancel_to_of; reflexivity).
  rewrite V in *. destruct (lt_dec d h) as [inner|base].
  - destruct (children d i C inner N Ready) as [L' R']. left.
    rewrite ready_inner; [assumption|lia|assumption|assumption].
  - destruct (Nat.eq_dec d h) as [->|far]; [|left; rewrite sealed_below by lia; assumption].
    destruct (sealed h 0 0 (cell h i :: C)) eqn:Z; [right|left; assumption].
    destruct (closes_at_base h 0 0 C (cell h i) i eq_refl O Z) as (cutset & DC & len & sub & inside & crit).
    pose proof (NoDup_incl_length DC sub) as LB.
    assert (NB : NoDup (cell h i::C)) by (constructor; assumption).
    assert (back : incl (cell h i::C) cutset).
    { apply NoDup_length_incl; [assumption|simpl; lia|assumption]. }
    split; [simpl in *; lia|]. split; [simpl in *; lia|]. intros v I.
    rewrite (sealed_local h 0 0 _ (del v cutset)).
    + apply crit,back; assumption.
    + intros x _; rewrite !in_del; unfold incl in sub,back; intuition.
Qed.

Theorem pyramid_floor sp ms M C :
  1 <= h -> gplay pred sp [] ms M C -> In (cell 0 0) C -> h+2 <= sp.
Proof.
  intros H G R. destruct (le_lt_dec sp (h+1)); [|lia].
  assert (keep : forall B ns m D, gplay pred sp B ns m D -> NoDup B -> snug h sp B -> snug h sp D).
  { intros B ns m D P. induction P; intros; auto.
    apply IHP; eauto using gmstep_nodup,snug_step. }
  assert (Sg : snug h sp C) by (eapply keep; [exact G|constructor|left; apply sealed_empty]).
  assert (held : forall D, In (cell 0 0) D -> sealed h 0 0 D = true).
  { intros D I; apply memb_spec in I; destruct h; cbn [sealed]; rewrite I; auto. }
  destruct Sg as [O|[full [bound tight]]]; [rewrite held in O by assumption; discriminate|].
  destruct (le_lt_dec 2 sp).
  - destruct C as [|a [|b C]]; simpl in full; try lia.
    pose proof (gplay_nodup _ _ _ _ _ _ G (NoDup_nil _)) as ND.
    inversion ND as [|? ? NA _]; subst.
    assert (AB : a<>b) by (intro E; apply NA; left; congruence).
    assert (Y : exists y, In y (a::b::C) /\ y<>cell 0 0).
    { destruct (Nat.eq_dec a (cell 0 0)); [exists b|exists a]; simpl; intuition congruence. }
    destruct Y as (y & Y & N). specialize (tight y Y). rewrite held in tight; [discriminate|apply in_del; intuition congruence].
  - lia.
Qed.
End Floor.

Theorem the_triangle_takes_two_more_than_its_height h sp ms M C :
  1 <= h -> gplay (triangle h) sp [] ms M C -> In (cell 0 0) C -> h+2 <= sp.
Proof.
  apply pyramid_floor; [reflexivity|].
  intros d i B D N Ready.
  assert (I : i<=d).
  { unfold cell,triangle in N. rewrite Cantor.cancel_of_to in N.
    destruct (_ && _) eqn:K; [apply andb_true_iff in K as [K _]; apply Nat.leb_le; assumption|contradiction]. }
  rewrite triangle_at in Ready by lia. replace (d <? h) with true in Ready by (symmetry; apply Nat.ltb_lt; lia).
  assert (K : forall j, j<=S d -> covered (triangle h) B (cell (S d) j) -> In (cell (S d) j) B).
  { intros j J [K|K]; [rewrite triangle_at in K by lia; destruct (_ <? _) in K; discriminate|exact K]. }
  split; apply K; [lia|apply Ready; simpl; auto|lia|apply Ready; simpl; auto].
Qed.

(* The square has coordinates (a,b) equal to the distances along each
   axis from the goal. It sits on the diagonals d=a+b, i=a. *)
Definition square side v :=
  match v with 0 => [] | S z => let '(d,i) := Cantor.of_nat z in
    let j := d-i in
    if (i <=? d) && (i <? side) && (j <? side) then
      match (S i <? side), (S j <? side) with
      | true,true => [cell (S d) i; cell (S d) (S i)]
      | true,false => [cell (S d) (S i)]
      | false,true => [cell (S d) i]
      | false,false => [0]
      end
    else [] end.

Lemma square_stored n d i : i<=d -> i<n -> d-i<n -> square n (cell d i) <> [].
Proof.
  intros I J K. unfold cell at 1; cbn [square]. rewrite Cantor.cancel_of_to.
  apply Nat.leb_le in I; apply Nat.ltb_lt in J,K. rewrite I,J,K.
  destruct (S i <? n), (S (d-i) <? n); discriminate.
Qed.

Theorem the_square_takes_one_more_than_its_side n sp ms M C :
  2<=n -> gplay (square n) sp [] ms M C -> In (cell 0 0) C -> n+1<=sp.
Proof.
  intros H G V. replace (n+1) with ((n-1)+2) by lia.
  eapply (pyramid_floor (square n)); [reflexivity| |lia|exact G|exact V].
  intros d i B D N R. unfold cell at 1 in R; unfold cell at 1 in N. cbn [square] in R,N.
  rewrite Cantor.cancel_of_to in R,N. destruct (_ && _) eqn:K; [|contradiction].
  apply andb_true_iff in K as [K _]. apply andb_true_iff in K as [I _]. apply Nat.leb_le in I.
  replace (S i <? n) with true in R by (symmetry; apply Nat.ltb_lt; lia).
  replace (S (d-i) <? n) with true in R by (symmetry; apply Nat.ltb_lt; lia).
  assert (child : forall j, j<=S d -> covered (square n) B (cell (S d) j) -> In (cell (S d) j) B).
  { intros j J [K|K]; [exfalso; apply (square_stored n (S d) j J ltac:(lia) ltac:(lia)); exact K|exact K]. }
  split; apply child; [lia|apply R; simpl; auto|lia|apply R; simpl; auto].
Qed.
End PyramidRoom.

From Coq Require Import List Arith Bool Lia Cantor.
Import ListNotations BoardFolding.

Module FastConstruction.
Open Scope nat_scope.
Section Plans.
Variable pred : nat -> list nat.
Variable sp : nat.

(* Only nodes still needed by the construction are kept in the lists
   A and B. The actual game can retain the others until it needs room. *)
Inductive plan : list nat -> list nat -> list nat -> Prop :=
| done A : plan A [] A
| trim A B vs F : incl B A -> plan B vs F -> plan A vs F
| put A B v vs F : length A < sp -> pred v <> [] ->
    (forall u, In u (pred v) -> covered pred A u) ->
    incl B (v::A) -> plan B vs F -> plan A (v::vs) F.

Lemma plan_append A a B b C : plan A a B -> plan B b C -> plan A (a++b) C.
Proof. intros P; induction P; simpl; eauto using trim,put. Qed.

Lemma gjoin A a m B b n C : gplay pred sp A a m B -> gplay pred sp B b n C ->
  gplay pred sp A (a++b) (m+n) C.
Proof. intros P; induction P; intros Q; simpl; auto.
  rewrite <- Nat.add_assoc. econstructor; eauto. Qed.

Lemma spare (C A : list nat) : NoDup C -> length A < length C -> exists x, In x C /\ ~In x A.
Proof.
  intros N L. destruct (forallb (fun x => memb x A) C) eqn:E.
  - exfalso. rewrite forallb_forall in E. assert (incl C A) by (intros x X; apply memb_spec,E,X).
    pose proof (NoDup_incl_length N H); lia.
  - destruct (find (fun x => negb (memb x A)) C) eqn:F.
    + apply find_some in F as [I J]. apply negb_true_iff in J; apply memb_false in J; eauto.
    + exfalso. apply not_true_iff_false in E. apply E,forallb_forall.
      intros x X. pose proof (find_none _ _ F x X) as J; apply negb_false_iff in J; exact J.
Qed.

Lemma play_plan A vs B : plan A vs B -> forall C,
  incl A C -> NoDup C -> length C <= sp -> NoDup vs ->
  (forall x, In x vs -> ~ In x C) ->
  exists ms M D, gplay pred sp C ms M D /\ incl B D /\
    length D = Nat.min sp (length C + length vs) /\
    length ms + length D = length C + 2*length vs.
Proof.
  intros P; induction P; intros C S ND Hroom Nv fresh.
  - exists [],0,C. split; [constructor|]. simpl. rewrite Nat.add_0_r, Nat.min_r by lia. intuition lia.
  - apply IHP; auto. unfold incl in *; auto.
  - inversion Nv as [|? ? Fv Nvs]; subst.
    assert (next : forall C' ms M, gplay pred sp C ms M C' -> incl A C' -> incl C' C ->
      length C' < sp -> length C' = Nat.min (sp-1) (length C) ->
      length C' + length ms = length C ->
      exists ns W D, gplay pred sp C ns W D /\ incl F D /\
        length D = Nat.min sp (length C + length (v::vs)) /\
        length ns + length D = length C + 2*length (v::vs)).
    { intros C' ms M G sub inc L Lmin T.
      assert (absent : ~ In v C') by (intro X; eapply fresh; [left; reflexivity|eauto]).
      assert (place : gmstep pred sp C' (Place v) (v::C') 0).
      { constructor; auto. intros u U. destruct (H1 u U); unfold covered; auto. }
      assert (ND' := gmstep_nodup _ _ _ _ _ _ place (gplay_nodup _ _ _ _ _ _ G ND)).
      destruct (IHP (v::C')) as (tail & w & D & K & X & J & Y).
      - intros x Z. destruct (H2 x Z) as [<-|Z']; simpl; auto.
      - exact ND'.
      - simpl; lia.
      - exact Nvs.
      - intros x Z [Eq|Y]; [subst; contradiction|apply (fresh x); [right; assumption|auto]].
      - exists (ms++Place v::tail),(M+(0+w)),D. split.
        + eapply gjoin; [exact G|econstructor; eauto].
        + simpl in *. rewrite app_length. simpl. intuition lia. }
    destruct (lt_dec (length C) sp).
    + eapply (next C [] 0); auto using gplay_nil, incl_refl; simpl; lia.
    + destruct (spare C A ND ltac:(lia)) as [y [Y N]].
      assert (sub : incl A (del y C)) by (intros x X; apply in_del; split; [auto|intro E; subst; auto]).
      assert (inc : incl (del y C) C) by (intros x X; apply in_del in X; tauto).
      pose proof (del_length_nodup y C ND Y) as Len.
      destruct (BoardFolding.all_ready_or_missing pred C y) as [K|K].
      * eapply (next (del y C) [Unplace y] 0); try assumption; simpl; try lia.
        change 0 with (0+0). econstructor; [apply gmstep_unplace; assumption|constructor].
      * eapply (next (del y C) [Merge y] 1); try assumption; simpl; try lia.
        change 1 with (1+0). econstructor; [apply gmstep_merge; assumption|constructor].
Qed.

Lemma fastest vs goal B : NoDup vs -> plan [] vs B -> In goal B -> sp <= length vs ->
  exists ms M D, gplay pred sp [] ms M D /\ In goal D /\ length ms = 2 * length vs - sp.
Proof.
  intros N P G L. destruct (play_plan _ _ _ P [] (incl_refl _) (NoDup_nil _) ltac:(apply Nat.le_0_l)
    N ltac:(simpl; tauto)) as (ms & M & D & K & S & Len & T).
  exists ms,M,D; split; [exact K|]. simpl in *. rewrite Nat.min_l in Len by lia. split; [apply S; assumption|lia].
Qed.
End Plans.

Fixpoint postorder k v :=
  match k with 0 => [v] | S j => postorder j (2*v) ++ postorder j (2*v+1) ++ [v] end.

Lemma in_post k : forall v x, In x (postorder k v) -> descb k v x = true.
Proof.
  induction k; intros v x X.
  - destruct X as [<-|[]]; apply descb_self.
  - cbn [postorder] in X; rewrite !in_app_iff in X; apply descb_step.
    destruct X as [X|[X|[<-|[]]]]; auto.
Qed.

Lemma post_nodup k : forall v, 1<=v -> NoDup (postorder k v).
Proof.
  induction k; intros v V; cbn [postorder]; [repeat constructor; simpl; auto|].
  apply nodup_app_join; [apply IHk; lia| |].
  - apply nodup_app_join; [apply IHk; lia|repeat constructor; simpl; auto|].
    intros x X [<-|[]]. apply in_post,descb_ge in X; lia.
  - intros x X Y; apply in_post in X; apply in_app_iff in Y as [Y|[<-|[]]].
    + apply in_post in Y; exact (descb_apart k v x V X Y).
    + apply descb_ge in X; lia.
Qed.

Lemma post_length k : forall v, S (length (postorder k v)) = 2^(S k).
Proof.
  induction k; intros v; [reflexivity|].
  cbn [postorder]; rewrite !app_length. specialize (IHk (2*v)) as A.
  specialize (IHk (2*v+1)) as B. rewrite Nat.pow_succ_r'. change (length [v]) with 1. lia.
Qed.

Lemma tree_plan h sp k : forall v A, at_level h k v -> length A + k + 2 <= sp ->
  plan (tpreds h) sp A (postorder k v) (v::A).
Proof.
  induction k; intros v A level room; cbn [postorder].
  - eapply put; [lia|eapply at_level_stored; exact level| |apply incl_refl|constructor].
    pose proof (at_level_leaf h v level) as L.
    destruct (tpreds_cases h v (at_level_stored h _ _ level)) as [_ [[H _]|[_ H]]]; [lia|].
    rewrite H. intros u [<-|[]]. left; reflexivity.
  - destruct (at_level_children h k v level) as (La & Lb & Hv & V).
    eapply plan_append; [apply IHk; [exact La|lia]|].
    eapply plan_append; [apply IHk; [exact Lb|simpl; lia]|].
    eapply put; [simpl; lia|eapply at_level_stored; exact level| | |constructor].
    + rewrite (proj2 (stored_inner h v ltac:(lia))). intros u [<-|[<-|[]]]; right; simpl; auto.
    + intros u [<-|U]; simpl; auto.
Qed.

Theorem a_tree_meets_the_floor h sp : h+2 <= sp <= 2^(S h)-1 ->
  exists ms M D, gplay (tpreds h) sp [] ms M D /\ In 1 D /\ length ms=2*(2^(S h)-1)-sp.
Proof.
  intro W. pose proof (post_length h 1) as L.
  replace (2^(S h)-1) with (length (postorder h 1)) by lia.
  eapply (fastest _ sp _ _ [1]); [apply post_nodup; lia|apply tree_plan; [apply root_level|simpl; lia]|left; reflexivity|lia].
Qed.

(* A row is built from left to right. While placing column j the live
   board contains the earlier columns of this row and the tail of the
   row below, starting at j. *)
Definition prefix (f : nat -> nat) n := map f (seq 0 n).
Lemma prefix_at f n x : In x (prefix f n) <-> exists i, i<n /\ x=f i.
Proof.
  unfold prefix. rewrite in_map_iff. split; intros [i [A B]]; exists i;
    [apply in_seq in B; intuition|split; [intuition|apply in_seq; lia]].
Qed.
Lemma skip_seq j : forall a w, skipn j (seq a w) = seq (a+j) (w-j).
Proof.
  induction j as [|j IH]; intros a w.
  - rewrite Nat.add_0_r,Nat.sub_0_r; reflexivity.
  - destruct w as [|w]; [reflexivity|]. cbn [seq skipn Nat.sub]. rewrite IH; f_equal; lia.
Qed.
Lemma tail_at f w j x : In x (skipn j (prefix f w)) <-> exists i, j<=i<w /\ x=f i.
Proof.
  unfold prefix; rewrite skipn_map. replace (skipn j (seq 0 w)) with (seq j (w-j)).
  - rewrite in_map_iff. split; intros [i [A B]]; exists i;
      [apply in_seq in B; intuition lia|split; [intuition|apply in_seq; lia]].
  - rewrite skip_seq; reflexivity.
Qed.

Lemma scan pred sp f w prev :
  w<=sp -> length prev<sp ->
  (forall j, j<w -> pred (f j)<>[] /\
    forall u, In u (pred (f j)) -> covered pred (prefix f j ++ skipn j prev) u) ->
  plan pred sp prev (prefix f w) (prefix f w).
Proof.
  intros W L R.
  assert (loop : forall n j, j+n=w ->
    plan pred sp (prefix f j ++ skipn j prev) (map f (seq j n)) (prefix f w)).
  { induction n as [|n IH]; intros j J.
    - replace j with w by lia. apply (trim _ _ _ (prefix f w)); [apply incl_appl,incl_refl|constructor].
    - cbn [seq map]. destruct (R j ltac:(lia)) as [N Ready].
      eapply put; [unfold prefix; rewrite app_length,map_length,seq_length,skipn_length; lia|exact N|exact Ready| |apply (IH (S j)); lia].
      intros x X. apply in_app_iff in X as [X|X].
      + apply prefix_at in X as [k [K ->]]. destruct (Nat.eq_dec j k) as [->|D]; [left; reflexivity|].
        right; apply in_or_app; left. apply prefix_at. exists k; split; [lia|reflexivity].
      + right; apply in_or_app; right. replace (S j) with (1+j) in X by lia.
        rewrite <- skipn_skipn in X. destruct (skipn j prev); simpl in *; auto.
  }
  exact (loop w 0 eq_refl).
Qed.

Section Rows.
Variable pred : nat -> list nat.
Variable sp : nat.
Variable wire : nat -> nat -> nat.
Variable width : nat -> nat.
Definition row r := prefix (wire r) (width r).
Definition previous r := match r with 0 => [] | S a => row a end.
Fixpoint order n := match n with 0 => [] | S a => order a ++ row a end.

Lemma in_order n x : In x (order n) <-> exists r j, r<n /\ j<width r /\ x=wire r j.
Proof.
  induction n as [|n IH]; [simpl; split; [contradiction|intros (r & j & K & _); lia]|].
  cbn [order]. unfold row. rewrite in_app_iff,IH,prefix_at. split.
  - intros [(r & j & R & J & ->)|(j & J & ->)]; [exists r,j|exists n,j]; auto with arith.
  - intros (r & j & R & J & ->); destruct (Nat.eq_dec r n); subst; eauto; left; exists r,j; intuition lia.
Qed.

Lemma order_distinct n :
  (forall r j s k, r<n -> j<width r -> s<n -> k<width s -> wire r j=wire s k -> r=s /\ j=k) ->
  NoDup (order n).
Proof.
  induction n as [|n IH]; intros U; [constructor|]. cbn [order]; apply nodup_app_join.
  - apply IH; intros; eapply U; eauto; lia.
  - unfold row,prefix. apply map_nodup_inj; [apply seq_NoDup|]. intros x y X Y E.
    apply in_seq in X,Y. apply (proj2 (U n x n y ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) E)).
  - intros x X Y. apply in_order in X as (r & j & R & J & ->).
    apply prefix_at in Y as (k & K & E). destruct (U r j n k ltac:(lia) J ltac:(lia) K E); lia.
Qed.

Lemma build_rows n :
  (forall r, r<n -> width r<=sp /\ length (previous r)<sp /\
    forall j, j<width r -> pred (wire r j)<>[] /\
    forall u, In u (pred (wire r j)) -> covered pred (prefix (wire r) j ++ skipn j (previous r)) u) ->
  plan pred sp [] (order n) (previous n).
Proof.
  induction n as [|n IH]; intros W; [constructor|]. cbn [order previous].
  eapply plan_append; [apply IH; intros; apply W; lia|].
  destruct (W n ltac:(lia)) as (A & B & R). apply scan; assumption.
Qed.
End Rows.

Definition tri_wire h r j := cell (h-r) j.
Definition tri_width h r := S (h-r).
Lemma tri_length h n : n<=S h ->
  2 * length (order (tri_wire h) (tri_width h) n) = n*(2*h+3-n).
Proof.
  induction n as [|n IH]; [reflexivity|]. intros H. specialize (IH ltac:(lia)).
  cbn [order]. rewrite app_length. unfold row,prefix,tri_width at 2. rewrite map_length,seq_length.
  nia.
Qed.

Theorem a_triangle_meets_the_floor h sp : h+2<=sp<=(h+1)*(h+2)/2 ->
  exists ms M D, gplay (triangle h) sp [] ms M D /\ In (cell 0 0) D /\
    length ms=2*((h+1)*(h+2)/2)-sp.
Proof.
  intros bound. set (w := tri_wire h). set (size := tri_width h).
  assert (len : length (order w size (S h)) = (h+1)*(h+2)/2).
  { pose proof (tri_length h (S h) ltac:(lia)) as E. fold w size in E.
    replace ((h+1)*(h+2)) with (2*length (order w size (S h))) by nia. rewrite Nat.mul_comm, Nat.div_mul by lia. reflexivity. }
  rewrite <- len. eapply (fastest (triangle h) sp _ _ (previous w size (S h))).
  - apply (order_distinct (triangle h) sp). intros r j s k R J S0 K E.
    unfold w,tri_wire in E; apply PyramidRoom.cell_inj in E; lia.
  - apply build_rows. intros r R. split; [unfold size,tri_width; lia|].
    split.
    + destruct r; simpl previous; [simpl; lia|]. unfold row,prefix,size,tri_width; rewrite map_length,seq_length; lia.
    + intros j J. unfold size,tri_width in J. unfold w,tri_wire.
      rewrite PyramidRoom.triangle_at by lia. destruct r as [|r].
      * rewrite Nat.sub_0_r,Nat.ltb_irrefl. split; [discriminate|].
        intros u [<-|[]]; left; reflexivity.
      * replace (h-S r <? h) with true by (symmetry; apply Nat.ltb_lt; lia).
        split; [discriminate|]. intros u U. right. apply in_or_app; right.
        apply tail_at; unfold size,tri_width,w,tri_wire; destruct U as [<-|[<-|[]]];
          [exists j|exists (S j)]; split; [lia|f_equal; lia|lia|f_equal; lia].
  - apply prefix_at. exists 0. unfold w,tri_wire,size,tri_width; rewrite Nat.sub_diag; auto.
  - lia.
Qed.

Definition square_wire n r j :=
  let a := n-1-r in let b := n-1-j in cell (a+b) a.
Lemma square_length n k : length (order (square_wire n) (fun _ => n) k) = k*n.
Proof.
  induction k; [reflexivity|]. cbn [order]. rewrite app_length,IHk.
  unfold row,prefix. rewrite map_length,seq_length; lia.
Qed.

Theorem a_square_meets_the_floor n sp : 2<=n -> n+1<=sp<=n*n ->
  exists ms M D, gplay (PyramidRoom.square n) sp [] ms M D /\ In (cell 0 0) D /\
    length ms=2*(n*n)-sp.
Proof.
  intros N bound. set (w := square_wire n). set (size := fun _ : nat => n).
  rewrite <- (square_length n n). fold w size.
  eapply (fastest (PyramidRoom.square n) sp _ _ (previous w size n)).
  - apply (order_distinct (PyramidRoom.square n) sp). unfold w,square_wire,size.
    intros r j s k R J S0 K E. apply PyramidRoom.cell_inj in E; lia.
  - apply build_rows. intros r R. split; [unfold size; lia|]. split.
    + destruct r; cbn [previous]; [simpl; lia|unfold row,prefix,size; rewrite map_length,seq_length; lia].
    + intros j J. unfold size in J. assert (stored : PyramidRoom.square n (w r j) <> []).
      { unfold w,square_wire. apply PyramidRoom.square_stored; lia. }
      split; [assumption|]. intros u U. unfold w,square_wire at 1 in U.
      unfold cell at 1 in U. cbn [PyramidRoom.square] in U. rewrite Cantor.cancel_of_to in U.
      set (a := n-1-r) in *. set (b := n-1-j) in *.
      replace (a+b-a) with b in U by lia.
      assert (A : (a <=? a+b) && (a <? n) && (b <? n) = true).
      { apply andb_true_iff; split; [apply andb_true_iff; split; [apply Nat.leb_le|apply Nat.ltb_lt]|apply Nat.ltb_lt]; unfold a,b; lia. }
      rewrite A in U.
      assert (prior_row : S a<n -> In (cell (S (a+b)) (S a)) (skipn j (previous w size r))).
      { intro X. destruct r; [unfold a in *; lia|]. apply tail_at; exists j.
        split; [unfold size; lia|unfold w,square_wire,a,b; f_equal; lia]. }
      assert (prior_col : S b<n -> In (cell (S (a+b)) a) (prefix (w r) j)).
      { intro X. apply prefix_at; exists (j-1). unfold w,square_wire,a,b in *; split; [lia|f_equal; lia]. }
      destruct (S a <? n) eqn:AX, (S b <? n) eqn:BX;
        try apply Nat.ltb_lt in AX; try apply Nat.ltb_lt in BX; simpl in U;
        repeat destruct U as [<-|U]; try contradiction; try (right; apply in_app_iff; auto; fail); left; reflexivity.
  - destruct n as [|k]; [lia|]. cbn [previous]. apply prefix_at; exists k.
    unfold w,square_wire,size; split; [lia|]. replace (S k-1-k) with 0 by lia. reflexivity.
  - unfold w,size; rewrite square_length; lia.
Qed.
End FastConstruction.
Print Assumptions PyramidRoom.the_triangle_takes_two_more_than_its_height.
Print Assumptions PyramidRoom.the_square_takes_one_more_than_its_side.
Print Assumptions FastConstruction.a_tree_meets_the_floor.
Print Assumptions FastConstruction.a_triangle_meets_the_floor.
Print Assumptions FastConstruction.a_square_meets_the_floor.

From Coq Require Import List Bool Arith Lia Cantor.
Import ListNotations.
Module TriangleFive.
Local Open Scope nat_scope.

(* A diagram describes a set of boards. A branch tests the penny on
   the numbered node. Leaves can decide membership before the last node. *)
Inductive diagram := Leaf (inside : bool) | Branch (index : nat) (lo hi : diagram).
Definition follow i b tree := match tree with
  | Branch j lo hi => if Nat.eqb i j then (if b : bool then hi else lo) else tree
  | _ => tree end.
Fixpoint reads i bits tree := match bits with
  | [] => match tree with Leaf b => b | _ => false end
  | b::bs => reads (S i) bs (follow i b tree) end.
Lemma reads_leaf i bits b : reads i bits (Leaf b)=b.
Proof. revert i; induction bits; simpl; auto. Qed.

Inductive rule := Keep | Held | Put | Take.
Definition permits r (b : bool) := match r with
  | Keep => true | Held | Take => b | Put => negb b end.
Definition after r (b : bool) := match r with Put => true | Take => false | _ => b end.
Inductive matches : list rule -> list bool -> list bool -> Prop :=
| end_rules : matches [] [] []
| next_rule r rs b bs ds : permits r b = true -> matches rs bs ds ->
    matches (r::rs) (b::bs) (after r b::ds).

(* Check an implication between two sets of boards for the prescribed
   move. The room budget counts occupied nodes on the starting board. *)
Fixpoint preserves rules i room src dst :=
  match src,dst with Leaf false,_ | _,Leaf true => true | _,_ =>
  match rules with
  | [] => negb (reads i [] src) || reads i [] dst
  | r::rs =>
    let side b n := negb (permits r b) ||
      preserves rs (S i) n (follow i b src) (follow i (after r b) dst) in
    side false room && match room with 0 => true | S n => side true n end
  end end.
Fixpoint occupied (bs : list bool) := match bs with
  | [] => 0 | b::bs => if b then S (occupied bs) else occupied bs end.
Lemma preserves_sound rules bs ds : matches rules bs ds ->
 forall i n src dst, preserves rules i n src dst = true ->
 occupied bs<=n -> reads i bs src=true -> reads i ds dst=true.
Proof.
  induction 1 as [|r rs b bs ds G T IH]; intros i n src dst H B A.
  - destruct src as [[]|], dst as [[]|]; simpl in *; congruence.
  - destruct src as [[]|j l h], dst as [[]|k p q];
      try solve [rewrite reads_leaf in A; discriminate | apply reads_leaf].
    all: cbn [preserves] in H; apply andb_true_iff in H as [L R];
      destruct b; cbn [reads occupied] in *.
    all: try (destruct n as [|n]; [lia|]; apply orb_true_iff in R as [K|K];
        [rewrite G in K; discriminate|eapply IH; [exact K|lia|exact A]]).
    all: apply orb_true_iff in L as [K|K]; [rewrite G in K; discriminate|eapply IH; eauto].
Qed.

Definition flags C nodes := map (fun v => memb v C) nodes.
Lemma flags_space nodes : NoDup nodes -> forall C, occupied (flags C nodes) <= length C.
Proof.
  intros N C. assert (H : occupied (flags C nodes) = length (filter (fun x=>memb x C) nodes)).
  { induction nodes; cbn [flags map occupied filter]; auto.
    destruct (memb a C); simpl; f_equal; apply IHnodes; inversion N; assumption. }
  rewrite H. apply NoDup_incl_length; [apply NoDup_filter; assumption|].
  intros x E; apply filter_In in E as [_ E]; apply memb_spec; assumption.
Qed.
Definition rule_for pred v placing x :=
  if Nat.eqb x v then (if placing : bool then Put else Take)
  else if memb x (pred v) then Held else Keep.
Definition rules_for nodes pred v placing := map (rule_for pred v placing) nodes.
Lemma set_flags nodes pred C D v as_put :
  (forall x, In x nodes -> pred x <> []) ->
  (forall x, In x (pred v) -> covered pred C x) ->
  memb v C = negb as_put -> memb v D = as_put ->
  (forall x, x<>v -> memb x D = memb x C) ->
  matches (rules_for nodes pred v as_put) (flags C nodes) (flags D nodes).
Proof.
  intros stored ready src dst same. induction nodes as [|x xs IH]; [constructor|].
  cbn [rules_for flags map]. assert (tailmatch :
    matches (rules_for xs pred v as_put) (flags C xs) (flags D xs)).
  { apply IH. intros y Y. apply stored; right; assumption. }
  unfold rule_for at 1. destruct (Nat.eqb x v) eqn:E.
  - apply Nat.eqb_eq in E; subst x. rewrite src,dst. destruct as_put; constructor; auto.
  - apply Nat.eqb_neq in E. rewrite (same _ E). destruct (memb x (pred v)) eqn:P.
    + apply memb_spec in P; specialize (ready x P).
      assert (memb x C=true) by (apply memb_spec; destruct ready; [exfalso; apply (stored x); [left; reflexivity|assumption]|assumption]).
      rewrite H. constructor; auto.
    + constructor; auto.
Qed.
Definition nodes := flat_map (fun d => map (BoardFolding.cell d) (seq 0 (S d))) (seq 0 6).
Definition pred := BoardFolding.triangle 5.
Lemma nodes_nd : NoDup nodes.
Proof. vm_compute; repeat constructor; simpl; intuition congruence. Qed.
Lemma stored : forall x, In x nodes -> pred x <> [].
Proof.
  assert (H : forallb (fun x=>negb (Nat.eqb (length (pred x)) 0)) nodes=true) by reflexivity.
  rewrite forallb_forall in H. intros x I Z; specialize (H x I); rewrite Z in H; discriminate.
Qed.
(* This shared decision diagram encodes the empty board's zero-mark component
   on boards of at most seven pennies. The underlying search starts at zero
   and toggles a node when its predecessors are held and the result fits.
   Bits are tested in row-major order from the root. Branches beyond the room
   limit can take either value. handles_moves checks closure independently
   of how the diagram was obtained. *)
Definition invariant :=
  let b0 := Leaf false in let b1 := Leaf true in
  let b2 := Branch 14 b1 b0 in
  let b3 := Branch 13 b2 b1 in
  let b4 := Branch 12 b1 b3 in
  let b5 := Branch 11 b1 b4 in
  let b6 := Branch 10 b1 b5 in
  let b7 := Branch 9 b1 b6 in
  let b8 := Branch 8 b1 b7 in
  let b9 := Branch 13 b1 b2 in
  let b10 := Branch 12 b9 b1 in
  let b11 := Branch 11 b1 b10 in
  let b12 := Branch 10 b1 b11 in
  let b13 := Branch 13 b2 b0 in
  let b14 := Branch 12 b13 b3 in
  let b15 := Branch 11 b4 b14 in
  let b16 := Branch 10 b1 b15 in
  let b17 := Branch 9 b12 b16 in
  let b18 := Branch 8 b1 b17 in
  let b19 := Branch 7 b8 b18 in
  let b20 := Branch 10 b5 b4 in
  let b21 := Branch 9 b1 b20 in
  let b22 := Branch 8 b1 b21 in
  let b23 := Branch 12 b1 b9 in
  let b24 := Branch 11 b23 b1 in
  let b25 := Branch 10 b1 b24 in
  let b26 := Branch 12 b1 b13 in
  let b27 := Branch 11 b26 b1 in
  let b28 := Branch 10 b1 b27 in
  let b29 := Branch 9 b25 b28 in
  let b30 := Branch 12 b9 b2 in
  let b31 := Branch 11 b30 b10 in
  let b32 := Branch 10 b11 b31 in
  let b33 := Branch 14 b0 b1 in
  let b34 := Branch 13 b0 b33 in
  let b35 := Branch 13 b0 b1 in
  let b36 := Branch 12 b34 b35 in
  let b37 := Branch 12 b0 b3 in
  let b38 := Branch 11 b36 b37 in
  let b39 := Branch 12 b13 b1 in
  let b40 := Branch 11 b0 b39 in
  let b41 := Branch 10 b38 b40 in
  let b42 := Branch 9 b32 b41 in
  let b43 := Branch 8 b29 b42 in
  let b44 := Branch 7 b22 b43 in
  let b45 := Branch 6 b19 b44 in
  let b46 := Branch 11 b1 b23 in
  let b47 := Branch 10 b1 b46 in
  let b48 := Branch 12 b1 b2 in
  let b49 := Branch 11 b1 b48 in
  let b50 := Branch 10 b1 b49 in
  let b51 := Branch 9 b47 b50 in
  let b52 := Branch 9 b50 b6 in
  let b53 := Branch 8 b51 b52 in
  let b54 := Branch 11 b23 b9 in
  let b55 := Branch 10 b1 b54 in
  let b56 := Branch 11 b48 b14 in
  let b57 := Branch 10 b1 b56 in
  let b58 := Branch 9 b55 b57 in
  let b59 := Branch 11 b4 b39 in
  let b60 := Branch 10 b1 b59 in
  let b61 := Branch 9 b57 b60 in
  let b62 := Branch 8 b58 b61 in
  let b63 := Branch 7 b53 b62 in
  let b64 := Branch 10 b46 b23 in
  let b65 := Branch 11 b48 b4 in
  let b66 := Branch 10 b49 b65 in
  let b67 := Branch 9 b64 b66 in
  let b68 := Branch 11 b4 b1 in
  let b69 := Branch 10 b5 b68 in
  let b70 := Branch 9 b66 b69 in
  let b71 := Branch 8 b67 b70 in
  let b72 := Branch 12 b9 b13 in
  let b73 := Branch 11 b72 b10 in
  let b74 := Branch 10 b54 b73 in
  let b75 := Branch 13 b0 b2 in
  let b76 := Branch 12 b34 b75 in
  let b77 := Branch 11 b76 b37 in
  let b78 := Branch 10 b77 b40 in
  let b79 := Branch 9 b74 b78 in
  let b80 := Branch 12 b0 b1 in
  let b81 := Branch 11 b36 b80 in
  let b82 := Branch 11 b0 b1 in
  let b83 := Branch 10 b81 b82 in
  let b84 := Branch 9 b78 b83 in
  let b85 := Branch 8 b79 b84 in
  let b86 := Branch 7 b71 b85 in
  let b87 := Branch 6 b63 b86 in
  let b88 := Branch 5 b45 b87 in
  let b89 := Branch 11 b1 b26 in
  let b90 := Branch 10 b1 b89 in
  let b91 := Branch 9 b47 b90 in
  let b92 := Branch 11 b1 b9 in
  let b93 := Branch 10 b1 b92 in
  let b94 := Branch 11 b4 b13 in
  let b95 := Branch 10 b1 b94 in
  let b96 := Branch 9 b93 b95 in
  let b97 := Branch 8 b91 b96 in
  let b98 := Branch 9 b12 b60 in
  let b99 := Branch 8 b96 b98 in
  let b100 := Branch 7 b97 b99 in
  let b101 := Branch 10 b89 b26 in
  let b102 := Branch 9 b64 b101 in
  let b103 := Branch 10 b92 b31 in
  let b104 := Branch 12 b0 b13 in
  let b105 := Branch 11 b36 b104 in
  let b106 := Branch 10 b105 b40 in
  let b107 := Branch 9 b103 b106 in
  let b108 := Branch 8 b102 b107 in
  let b109 := Branch 12 b9 b3 in
  let b110 := Branch 11 b109 b1 in
  let b111 := Branch 10 b11 b110 in
  let b112 := Branch 9 b111 b83 in
  let b113 := Branch 8 b107 b112 in
  let b114 := Branch 7 b108 b113 in
  let b115 := Branch 6 b100 b114 in
  let b116 := Branch 11 b23 b72 in
  let b117 := Branch 10 b46 b116 in
  let b118 := Branch 12 b13 b0 in
  let b119 := Branch 11 b48 b118 in
  let b120 := Branch 10 b49 b119 in
  let b121 := Branch 9 b117 b120 in
  let b122 := Branch 11 b48 b13 in
  let b123 := Branch 10 b46 b122 in
  let b124 := Branch 9 b123 b60 in
  let b125 := Branch 8 b121 b124 in
  let b126 := Branch 11 b30 b13 in
  let b127 := Branch 10 b92 b126 in
  let b128 := Branch 10 b38 b0 in
  let b129 := Branch 9 b127 b128 in
  let b130 := Branch 9 b60 b1 in
  let b131 := Branch 8 b129 b130 in
  let b132 := Branch 7 b125 b131 in
  let b133 := Branch 10 b116 b72 in
  let b134 := Branch 11 b76 b0 in
  let b135 := Branch 11 b0 b118 in
  let b136 := Branch 10 b134 b135 in
  let b137 := Branch 9 b133 b136 in
  let b138 := Branch 11 b76 b104 in
  let b139 := Branch 10 b138 b40 in
  let b140 := Branch 9 b139 b83 in
  let b141 := Branch 8 b137 b140 in
  let b142 := Branch 12 b0 b75 in
  let b143 := Branch 11 b142 b104 in
  let b144 := Branch 10 b143 b40 in
  let b145 := Branch 9 b144 b0 in
  let b146 := Branch 9 b83 b0 in
  let b147 := Branch 8 b145 b146 in
  let b148 := Branch 7 b141 b147 in
  let b149 := Branch 6 b132 b148 in
  let b150 := Branch 5 b115 b149 in
  let b151 := Branch 4 b88 b150 in
  let b152 := Branch 11 b1 b30 in
  let b153 := Branch 10 b1 b152 in
  let b154 := Branch 11 b4 b118 in
  let b155 := Branch 10 b5 b154 in
  let b156 := Branch 9 b153 b155 in
  let b157 := Branch 8 b91 b156 in
  let b158 := Branch 10 b1 b23 in
  let b159 := Branch 10 b1 b26 in
  let b160 := Branch 9 b158 b159 in
  let b161 := Branch 11 b30 b109 in
  let b162 := Branch 10 b11 b161 in
  let b163 := Branch 10 b38 b135 in
  let b164 := Branch 9 b162 b163 in
  let b165 := Branch 8 b160 b164 in
  let b166 := Branch 7 b157 b165 in
  let b167 := Branch 8 b29 b112 in
  let b168 := Branch 7 b165 b167 in
  let b169 := Branch 6 b166 b168 in
  let b170 := Branch 9 b120 b155 in
  let b171 := Branch 8 b121 b170 in
  let b172 := Branch 10 b54 b72 in
  let b173 := Branch 10 b77 b135 in
  let b174 := Branch 9 b172 b173 in
  let b175 := Branch 9 b173 b83 in
  let b176 := Branch 8 b174 b175 in
  let b177 := Branch 7 b171 b176 in
  let b178 := Branch 10 b138 b135 in
  let b179 := Branch 9 b172 b178 in
  let b180 := Branch 8 b179 b175 in
  let b181 := Branch 11 b23 b10 in
  let b182 := Branch 11 b72 b1 in
  let b183 := Branch 10 b181 b182 in
  let b184 := Branch 9 b183 b83 in
  let b185 := Branch 8 b184 b146 in
  let b186 := Branch 7 b180 b185 in
  let b187 := Branch 6 b177 b186 in
  let b188 := Branch 5 b169 b187 in
  let b189 := Branch 11 b26 b118 in
  let b190 := Branch 10 b89 b189 in
  let b191 := Branch 9 b117 b190 in
  let b192 := Branch 10 b105 b0 in
  let b193 := Branch 9 b127 b192 in
  let b194 := Branch 8 b191 b193 in
  let b195 := Branch 11 b30 b72 in
  let b196 := Branch 10 b92 b195 in
  let b197 := Branch 10 b105 b135 in
  let b198 := Branch 9 b196 b197 in
  let b199 := Branch 8 b198 b112 in
  let b200 := Branch 7 b194 b199 in
  let b201 := Branch 12 b34 b0 in
  let b202 := Branch 11 b201 b104 in
  let b203 := Branch 10 b202 b135 in
  let b204 := Branch 9 b172 b203 in
  let b205 := Branch 11 b142 b37 in
  let b206 := Branch 10 b205 b40 in
  let b207 := Branch 9 b206 b0 in
  let b208 := Branch 8 b204 b207 in
  let b209 := Branch 9 b1 b0 in
  let b210 := Branch 8 b112 b209 in
  let b211 := Branch 7 b208 b210 in
  let b212 := Branch 6 b200 b211 in
  let b213 := Branch 11 b142 b0 in
  let b214 := Branch 10 b213 b0 in
  let b215 := Branch 9 b0 b214 in
  let b216 := Branch 10 b202 b0 in
  let b217 := Branch 10 b81 b0 in
  let b218 := Branch 9 b216 b217 in
  let b219 := Branch 8 b215 b218 in
  let b220 := Branch 10 b213 b135 in
  let b221 := Branch 9 b220 b0 in
  let b222 := Branch 8 b221 b146 in
  let b223 := Branch 7 b219 b222 in
  let b224 := Branch 11 b0 b104 in
  let b225 := Branch 10 b224 b0 in
  let b226 := Branch 9 b225 b0 in
  let b227 := Branch 8 b226 b0 in
  let b228 := Branch 12 b0 b35 in
  let b229 := Branch 11 b228 b80 in
  let b230 := Branch 10 b229 b82 in
  let b231 := Branch 9 b230 b0 in
  let b232 := Branch 8 b231 b0 in
  let b233 := Branch 7 b227 b232 in
  let b234 := Branch 6 b223 b233 in
  let b235 := Branch 5 b212 b234 in
  let b236 := Branch 4 b188 b235 in
  let b237 := Branch 3 b151 b236 in
  let b238 := Branch 11 b26 b13 in
  let b239 := Branch 10 b1 b238 in
  let b240 := Branch 9 b55 b239 in
  let b241 := Branch 11 b30 b14 in
  let b242 := Branch 10 b11 b241 in
  let b243 := Branch 11 b118 b0 in
  let b244 := Branch 10 b15 b243 in
  let b245 := Branch 9 b242 b244 in
  let b246 := Branch 8 b240 b245 in
  let b247 := Branch 7 b157 b246 in
  let b248 := Branch 10 b152 b161 in
  let b249 := Branch 11 b36 b0 in
  let b250 := Branch 10 b249 b135 in
  let b251 := Branch 9 b248 b250 in
  let b252 := Branch 8 b102 b251 in
  let b253 := Branch 10 b202 b40 in
  let b254 := Branch 9 b74 b253 in
  let b255 := Branch 8 b254 b207 in
  let b256 := Branch 7 b252 b255 in
  let b257 := Branch 6 b247 b256 in
  let b258 := Branch 11 b72 b13 in
  let b259 := Branch 10 b54 b258 in
  let b260 := Branch 10 b77 b0 in
  let b261 := Branch 9 b259 b260 in
  let b262 := Branch 11 b23 b109 in
  let b263 := Branch 11 b72 b118 in
  let b264 := Branch 10 b262 b263 in
  let b265 := Branch 10 b59 b243 in
  let b266 := Branch 9 b264 b265 in
  let b267 := Branch 8 b261 b266 in
  let b268 := Branch 7 b171 b267 in
  let b269 := Branch 10 b249 b82 in
  let b270 := Branch 9 b136 b269 in
  let b271 := Branch 8 b137 b270 in
  let b272 := Branch 10 b224 b40 in
  let b273 := Branch 9 b272 b0 in
  let b274 := Branch 10 b0 b82 in
  let b275 := Branch 9 b274 b0 in
  let b276 := Branch 8 b273 b275 in
  let b277 := Branch 7 b271 b276 in
  let b278 := Branch 6 b268 b277 in
  let b279 := Branch 5 b257 b278 in
  let b280 := Branch 11 b1 b72 in
  let b281 := Branch 10 b280 b263 in
  let b282 := Branch 9 b127 b281 in
  let b283 := Branch 8 b191 b282 in
  let b284 := Branch 11 b109 b39 in
  let b285 := Branch 10 b11 b284 in
  let b286 := Branch 9 b285 b265 in
  let b287 := Branch 8 b193 b286 in
  let b288 := Branch 7 b283 b287 in
  let b289 := Branch 11 b201 b0 in
  let b290 := Branch 10 b289 b135 in
  let b291 := Branch 9 b133 b290 in
  let b292 := Branch 9 b144 b274 in
  let b293 := Branch 8 b291 b292 in
  let b294 := Branch 8 b145 b231 in
  let b295 := Branch 7 b293 b294 in
  let b296 := Branch 6 b288 b295 in
  let b297 := Branch 9 b117 b155 in
  let b298 := Branch 8 b297 b130 in
  let b299 := Branch 9 b285 b217 in
  let b300 := Branch 8 b299 b1 in
  let b301 := Branch 7 b298 b300 in
  let b302 := Branch 10 b116 b182 in
  let b303 := Branch 9 b302 b269 in
  let b304 := Branch 8 b303 b146 in
  let b305 := Branch 7 b304 b232 in
  let b306 := Branch 6 b301 b305 in
  let b307 := Branch 5 b296 b306 in
  let b308 := Branch 4 b279 b307 in
  let b309 := Branch 11 b30 b118 in
  let b310 := Branch 10 b152 b309 in
  let b311 := Branch 10 b249 b0 in
  let b312 := Branch 9 b310 b311 in
  let b313 := Branch 8 b191 b312 in
  let b314 := Branch 10 b205 b135 in
  let b315 := Branch 9 b314 b0 in
  let b316 := Branch 8 b204 b315 in
  let b317 := Branch 7 b313 b316 in
  let b318 := Branch 11 b201 b80 in
  let b319 := Branch 10 b318 b82 in
  let b320 := Branch 9 b183 b319 in
  let b321 := Branch 8 b320 b231 in
  let b322 := Branch 7 b316 b321 in
  let b323 := Branch 6 b317 b322 in
  let b324 := Branch 10 b289 b0 in
  let b325 := Branch 9 b324 b311 in
  let b326 := Branch 8 b215 b325 in
  let b327 := Branch 10 b0 b135 in
  let b328 := Branch 9 b327 b0 in
  let b329 := Branch 8 b328 b0 in
  let b330 := Branch 7 b326 b329 in
  let b331 := Branch 11 b0 b80 in
  let b332 := Branch 10 b331 b82 in
  let b333 := Branch 9 b332 b0 in
  let b334 := Branch 8 b333 b0 in
  let b335 := Branch 7 b227 b334 in
  let b336 := Branch 6 b330 b335 in
  let b337 := Branch 5 b323 b336 in
  let b338 := Branch 8 b0 b226 in
  let b339 := Branch 8 b221 b231 in
  let b340 := Branch 7 b338 b339 in
  let b341 := Branch 6 b340 b233 in
  let b342 := Branch 11 b228 b0 in
  let b343 := Branch 10 b342 b0 in
  let b344 := Branch 9 b0 b343 in
  let b345 := Branch 10 b318 b0 in
  let b346 := Branch 9 b345 b0 in
  let b347 := Branch 8 b344 b346 in
  let b348 := Branch 10 b342 b82 in
  let b349 := Branch 9 b348 b0 in
  let b350 := Branch 8 b349 b0 in
  let b351 := Branch 7 b347 b350 in
  let b352 := Branch 10 b331 b0 in
  let b353 := Branch 9 b352 b0 in
  let b354 := Branch 8 b353 b0 in
  let b355 := Branch 7 b354 b0 in
  let b356 := Branch 6 b351 b355 in
  let b357 := Branch 5 b341 b356 in
  let b358 := Branch 4 b337 b357 in
  let b359 := Branch 3 b308 b358 in
  let b360 := Branch 2 b237 b359 in
  let b361 := Branch 9 b242 b128 in
  let b362 := Branch 8 b240 b361 in
  let b363 := Branch 7 b157 b362 in
  let b364 := Branch 11 b118 b39 in
  let b365 := Branch 10 b241 b364 in
  let b366 := Branch 9 b365 b0 in
  let b367 := Branch 8 b254 b366 in
  let b368 := Branch 7 b252 b367 in
  let b369 := Branch 6 b363 b368 in
  let b370 := Branch 9 b260 b217 in
  let b371 := Branch 8 b261 b370 in
  let b372 := Branch 7 b171 b371 in
  let b373 := Branch 8 b273 b0 in
  let b374 := Branch 7 b271 b373 in
  let b375 := Branch 6 b372 b374 in
  let b376 := Branch 5 b369 b375 in
  let b377 := Branch 8 b193 b299 in
  let b378 := Branch 7 b194 b377 in
  let b379 := Branch 8 b291 b145 in
  let b380 := Branch 11 b72 b39 in
  let b381 := Branch 10 b116 b380 in
  let b382 := Branch 9 b381 b324 in
  let b383 := Branch 11 b118 b1 in
  let b384 := Branch 10 b284 b383 in
  let b385 := Branch 9 b384 b0 in
  let b386 := Branch 8 b382 b385 in
  let b387 := Branch 7 b379 b386 in
  let b388 := Branch 6 b378 b387 in
  let b389 := Branch 9 b214 b0 in
  let b390 := Branch 9 b217 b0 in
  let b391 := Branch 8 b389 b390 in
  let b392 := Branch 7 b219 b391 in
  let b393 := Branch 6 b392 b0 in
  let b394 := Branch 5 b388 b393 in
  let b395 := Branch 4 b376 b394 in
  let b396 := Branch 9 b264 b324 in
  let b397 := Branch 8 b204 b396 in
  let b398 := Branch 7 b313 b397 in
  let b399 := Branch 8 b320 b385 in
  let b400 := Branch 7 b316 b399 in
  let b401 := Branch 6 b398 b400 in
  let b402 := Branch 5 b401 b336 in
  let b403 := Branch 8 b191 b299 in
  let b404 := Branch 7 b403 b210 in
  let b405 := Branch 7 b321 b209 in
  let b406 := Branch 6 b404 b405 in
  let b407 := Branch 5 b406 b356 in
  let b408 := Branch 4 b402 b407 in
  let b409 := Branch 3 b395 b408 in
  let b410 := Branch 9 b343 b0 in
  let b411 := Branch 8 b410 b0 in
  let b412 := Branch 7 b347 b411 in
  let b413 := Branch 6 b412 b0 in
  let b414 := Branch 5 b0 b413 in
  let b415 := Branch 4 b0 b414 in
  let b416 := Branch 8 b0 b353 in
  let b417 := Branch 7 b416 b350 in
  let b418 := Branch 6 b417 b355 in
  let b419 := Branch 5 b418 b0 in
  let b420 := Branch 4 b0 b419 in
  let b421 := Branch 3 b415 b420 in
  let b422 := Branch 2 b409 b421 in
  let b423 := Branch 1 b360 b422 in
  let b424 := Branch 0 b423 b0 in
  b424.

Lemma handles_moves :
  forallb (fun v => preserves (rules_for nodes pred v true) 0 6 invariant invariant &&
                    preserves (rules_for nodes pred v false) 0 7 invariant invariant) nodes = true.
Proof. vm_compute; reflexivity. Qed.
Definition safe C := reads 0 (flags C nodes) invariant=true.
Lemma empty_safe : safe [].
Proof. vm_compute; reflexivity. Qed.
Lemma root_branch : follow 0 true invariant=Leaf false.
Proof. vm_compute; reflexivity. Qed.
Lemma head_node : nodes = BoardFolding.cell 0 0 :: tl nodes.
Proof. reflexivity. Qed.
Local Opaque invariant nodes.
Lemma excludes_head t xs C g : follow 0 true t=Leaf false ->
  reads 0 (flags C (g::xs)) t=true -> ~In g C.
Proof.
  intros branch A I. apply memb_spec in I. unfold flags in A; cbn [map reads] in A.
  rewrite I,branch,reads_leaf in A; discriminate.
Qed.
Lemma omits_root C : safe C -> ~In (BoardFolding.cell 0 0) C.
Proof. unfold safe; rewrite head_node. apply excludes_head; exact root_branch. Qed.

Lemma lift_member C v x : x<>v -> memb x (del v C)=memb x C.
Proof. intro E. destruct (memb x C) eqn:I; [apply memb_spec|apply memb_false].
  - apply in_del; split; [apply memb_spec|]; assumption.
  - intros H; apply in_del in H; apply memb_false in I; tauto.
Qed.
Lemma add_member C v x : x<>v -> memb x (v::C)=memb x C.
Proof. intro E; simpl. destruct (Nat.eqb x v) eqn:B; [apply Nat.eqb_eq in B; contradiction|reflexivity]. Qed.
Lemma outside_on ns C D v : ~In v ns -> (forall x, x<>v -> memb x D=memb x C) ->
  flags D ns=flags C ns.
Proof. intros E H; unfold flags. apply map_ext_in; intros x X; apply H; congruence. Qed.
Section Closure.
Variable ns : list nat.
Variable graph : nat -> list nat.
Variable cap : nat.
Variable set : diagram.
Hypothesis distinct : NoDup ns.
Hypothesis non_sources : forall x, In x ns -> graph x <> [].
Hypothesis closed : forallb (fun v =>
  preserves (rules_for ns graph v true) 0 cap set set &&
  preserves (rules_for ns graph v false) 0 (S cap) set set) ns=true.
Let accepts C := reads 0 (flags C ns) set=true.
Lemma safe_step C m D : gmstep graph (S cap) C m D 0 -> length C<=S cap -> accepts C -> accepts D.
Proof.
  intros step room I. pose proof closed as H; rewrite forallb_forall in H.
  inversion step as [C0 v V F R B|C0 v V R|]; subst.
  - destruct (in_dec Nat.eq_dec v ns) as [X|X].
    + specialize (H v X); apply andb_true_iff in H as [H _].
      eapply preserves_sound; [eapply (set_flags ns graph C (v::C) v true); [exact non_sources|exact R|apply memb_false; exact F|apply memb_spec; left; reflexivity|apply add_member]|exact H| |exact I].
      pose proof (flags_space ns distinct C); lia.
    + unfold accepts in *; rewrite (outside_on ns _ _ _ X (add_member C v)); assumption.
  - destruct (in_dec Nat.eq_dec v ns) as [X|X].
    + specialize (H v X); apply andb_true_iff in H as [_ H].
      eapply preserves_sound; [eapply (set_flags ns graph C (del v C) v false); [exact non_sources|exact R|apply memb_spec; exact V|apply memb_false; intro E; apply in_del in E; tauto|apply lift_member]|exact H| |exact I].
      pose proof (flags_space ns distinct C); lia.
    + unfold accepts in *; rewrite (outside_on ns _ _ _ X (lift_member C v)); assumption.
Qed.
Lemma zero_preserves C ms M D : gplay graph (S cap) C ms M D -> M=0 ->
  length C<=S cap -> accepts C -> accepts D.
Proof.
  intro G; induction G; intros Z B I; [assumption|].
  assert (w=0 /\ M=0) as [-> ->] by lia. apply IHG; auto.
  - inversion H; subst; simpl; try lia; pose proof (del_length_le v C); lia.
  - eapply safe_step; eauto.
Qed.
End Closure.
Lemma outside C D v : ~In v nodes -> (forall x, x<>v -> memb x D=memb x C) ->
  flags D nodes=flags C nodes.
Proof. intros E H; unfold flags. apply map_ext_in; intros x X; apply H; congruence. Qed.
Theorem triangle_five_needs_a_mark ms D :
  gplay (BoardFolding.triangle 5) 7 [] ms 0 D -> ~In (BoardFolding.cell 0 0) D.
Proof. intro G; apply omits_root. exact (zero_preserves nodes pred 6 invariant nodes_nd stored handles_moves [] ms 0 D G eq_refl (Nat.le_0_l _) empty_safe). Qed.
Theorem tree_five_needs_a_mark ms C : gplay (tpreds 5) 7 [] ms 0 C -> ~In 1 C.
Proof.
  intros G root. destruct (BoardFolding.a_tree_play_folds_onto_the_triangle _ _ _ _ _ G) as (ns & W & D & P & L & M & E).
  assert (W=0) by lia; subst W. apply (triangle_five_needs_a_mark _ _ P).
  apply E. exists 1; split; [exact root|reflexivity].
Qed.
End TriangleFive.
Print Assumptions TriangleFive.triangle_five_needs_a_mark.
Print Assumptions TriangleFive.tree_five_needs_a_mark.

From Coq Require Import List Arith Bool Cantor Lia.
Import ListNotations TriangleFive.
Module FiveTickFloor.
Local Open Scope nat_scope.
Lemma inner d i : d<5 -> i<=d ->
  pred (BoardFolding.cell d i)=[BoardFolding.cell (S d) i;BoardFolding.cell (S d) (S i)].
Proof.
  intros D I. unfold pred, BoardFolding.cell,BoardFolding.triangle.
  rewrite Cantor.cancel_of_to. replace (i<=?d) with true by (symmetry; apply Nat.leb_le; lia).
  replace (d<=?5) with true by (symmetry; apply Nat.leb_le; lia).
  replace (d<?5) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
Qed.
Lemma in_row d i : d<=5 -> i<=d -> In (BoardFolding.cell d i) nodes.
Proof.
  intros D I. unfold nodes. apply in_flat_map. exists d; split; [apply in_seq; lia|].
  apply in_map, in_seq; lia.
Qed.
Lemma root_needs d : forall i, d<=5 -> i<=d -> needs pred (BoardFolding.cell 0 0) (BoardFolding.cell d i).
Proof.
  induction d; intros i D I; [replace i with 0 by lia; constructor; apply stored,in_row; lia|].
  destruct (le_lt_dec i d) as [L|L].
  - eapply (needs_down pred _ (BoardFolding.cell d i)); [apply IHd; lia|rewrite inner by lia; left; reflexivity|apply stored,in_row; lia].
  - replace i with (S d) by lia. eapply (needs_down pred _ (BoardFolding.cell d d)); [apply IHd; lia|rewrite inner by lia; simpl; auto|apply stored,in_row; lia].
Qed.
Theorem triangle_five_tick_floor ms M D :
  gplay pred 7 [] ms M D -> In (BoardFolding.cell 0 0) D -> 35<=length ms.
Proof.
  intros G I. assert (V : gvisits pred 7 ms (BoardFolding.cell 0 0)).
  { exists ms,[],M,D; rewrite app_nil_r; auto. }
  assert (A : forall x, In x nodes -> needs pred (BoardFolding.cell 0 0) x).
  { intros x X. unfold nodes in X. apply in_flat_map in X as (d & R & X).
    apply in_map_iff in X as (i & <- & I'). apply in_seq in R,I'; apply root_needs; lia. }
  pose proof (any_graph_takes_two_ticks_a_node pred _ _ _ _ _ _ G V nodes_nd A) as F.
  change (42<=length ms+7) in F; lia.
Qed.
Theorem tree_five_tick_floor ms M D :
  gplay (tpreds 5) 7 [] ms M D -> In 1 D -> 119<=length ms.
Proof.
  intros G I. assert (V : gvisits (tpreds 5) 7 ms 1) by (exists ms,[],M,D; rewrite app_nil_r; auto).
  assert (A : forall x, In x (seq 1 63) -> needs (tpreds 5) 1 x).
  { intros x X.
    apply the_root_needs_every_node; apply in_seq in X; simpl in *; lia. }
  pose proof (any_graph_takes_two_ticks_a_node (tpreds 5) _ _ _ _ _ _ G V (seq_NoDup 63 1) A) as F.
  rewrite seq_length in F; lia.
Qed.
End FiveTickFloor.
Print Assumptions FiveTickFloor.triangle_five_tick_floor.
Print Assumptions FiveTickFloor.tree_five_tick_floor.

From Coq Require Import List Arith Lia.
Import ListNotations CountedPlays.
Module SmallTreeBudgets.
Definition play1 := Witness 3 0 3 [2;3;1].
Definition play2 := Witness 4 0 10 [4;6;5;2;4;7;5;3;6;1].
Definition play3 := Witness 5 0 29 [8;10;9;11;4;8;5;9;2;5;12;10;13;11;6;12;13;8;9;4;14;8;15;9;7;14;3;15;1].
Definition play4 := Witness 6 0 84 [16;18;17;19;8;9;16;4;9;20;18;22;19;16;8;21;16;23;17;10;20;11;22;5;21;2;5;22;11;22;23;20;21;10;20;21;16;18;17;8;16;19;17;9;4;24;9;26;18;25;19;12;24;25;16;17;8;27;16;13;17;6;13;28;26;29;27;14;28;29;24;25;12;30;24;31;25;15;30;7;31;3;7;1].
Theorem four_small_trees_need_no_marks h : 1<=h<=4 ->
  exists ms C, gplay (tpreds h) (h+2) [] ms 0 C /\ In 1 C.
Proof.
  intro B. assert (h=1 \/ h=2 \/ h=3 \/ h=4) as [->|[->|[->|E]]] by lia.
  - pose proof (checked_play (tpreds 1) 1 play1 ltac:(vm_compute; reflexivity)) as (ms & D & G & L & I). exists ms,D; split; assumption.
  - pose proof (checked_play (tpreds 2) 1 play2 ltac:(vm_compute; reflexivity)) as (ms & D & G & L & I). exists ms,D; split; assumption.
  - pose proof (checked_play (tpreds 3) 1 play3 ltac:(vm_compute; reflexivity)) as (ms & D & G & L & I). exists ms,D; split; assumption.
  - subst h. pose proof (checked_play (tpreds 4) 1 play4 ltac:(vm_compute; reflexivity)) as (ms & D & G & L & I). exists ms,D; split; assumption.
Qed.
Theorem fastest_no_mark_room_two_and_four h sp ms C :
  (h=2 \/ h=4) -> gplay (tpreds h) sp [] ms 0 C -> gvisits (tpreds h) sp ms 1 ->
  length ms+sp=2*(2^(h+1)-1) -> (h=2 -> 4<=sp) /\ (h=4 -> 8<=sp).
Proof.
  intros H G V E. pose proof (the_fastest_pace_with_no_marks_needs_this_much_room _ _ _ _ G V E) as B.
  split; intros ->; simpl in B; nia.
Qed.
End SmallTreeBudgets.
Print Assumptions SmallTreeBudgets.four_small_trees_need_no_marks.
Print Assumptions SmallTreeBudgets.fastest_no_mark_room_two_and_four.

From Coq Require Import List Bool Arith Lia NArith FSets.FMapPositive.
Import ListNotations TriangleFive.
Module TriangleClock.
Local Open Scope nat_scope.
Inductive value_tree := Value (n : nat) | Test (index : nat) (lo hi : value_tree).
Definition descend i b t := match t with Test j l r =>
  if Nat.eqb i j then (if b : bool then r else l) else t | _ => t end.
Fixpoint value i bs t := match bs with
  | [] => match t with Value n => n | _ => 0 end
  | b::xs => value (S i) xs (descend i b t) end.
Lemma at_leaf i bs n : value i bs (Value n)=n.
Proof. revert i; induction bs; intros; simpl; auto. Qed.
Fixpoint mandatory rs := match rs with [] => 0 | r::rest =>
  match r with Held | Take => S (mandatory rest) | _ => mandatory rest end end.
Lemma mandatory_fits rs bs ds : matches rs bs ds -> mandatory rs <= occupied bs.
Proof. induction 1; [simpl; lia|]. destruct r,b; simpl in *; try discriminate; lia. Qed.
Fixpoint check_price rules i room price src dst :=
  match src,dst with
  | Value a,Value b => Nat.leb a (price+b) || Nat.ltb room (mandatory rules)
  | _,_ => match rules with
    | [] => Nat.leb (value i [] src) (price+value i [] dst)
    | r::rs => let side b cap := negb (permits r b) ||
      check_price rs (S i) cap price (descend i b src) (descend i (after r b) dst) in
      side false room && match room with 0 => true | S n => side true n end
    end end.
Lemma price_sound rules bs ds : matches rules bs ds -> forall i room price a b,
  check_price rules i room price a b=true -> occupied bs<=room ->
  value i bs a <= price+value i ds b.
Proof.
  induction 1 as [|r rs x bs ds P T IH]; intros i room price a b H cap.
  - destruct a,b; apply Nat.leb_le; try exact H.
    cbn [check_price mandatory] in H.
    replace (room <? 0) with false in H by (symmetry; apply Nat.ltb_ge; lia).
    rewrite orb_false_r in H. exact H.
  - destruct a as [m|j l h], b as [n|k p q].
    1: { rewrite !at_leaf. cbn [check_price] in H. apply orb_true_iff in H as [L|K]; [apply Nat.leb_le; assumption|].
         apply Nat.ltb_lt in K. pose proof (mandatory_fits _ _ _ (next_rule _ _ _ _ _ P T)); lia. }
    all: cbn [check_price] in H; apply andb_true_iff in H as [L R];
      destruct x; cbn [value occupied] in *.
    all: try (destruct room as [|room]; [lia|]; apply orb_true_iff in R as [K|K];
      [rewrite P in K; discriminate|eapply IH; [exact K|lia]]).
    all: apply orb_true_iff in L as [K|K]; [rewrite P in K; discriminate|eapply IH; eauto].
Qed.

(* Each group gives the low and high child indices of the nodes testing
   one penny. The first 46 entries in the table are leaves of value 0..45.
   Each hexadecimal word packs up to sixteen pairs, least significant
   pair first, with a leading 1 marking the end. *)
Definition book := (positive * PositiveMap.t value_tree)%type.
Definition register t (acc : book) : book :=
  (Pos.succ (fst acc), PositiveMap.add (fst acc) t (snd acc)).
Definition lookup (acc : book) id := match PositiveMap.find (N.succ_pos id) (snd acc) with
  | Some t=>t | None=>Value 0 end.
Fixpoint unpack fuel i (word : N) acc := match fuel with
  | 0 => acc | S n => if N.eqb word 1 then acc else
    let l := lookup acc (N.land word 65535) in
    let r := lookup acc (N.land (N.shiftr word 16) 65535) in
    unpack n i (N.shiftr word 32) (register (Test i l r) acc) end.
Definition group acc (g : nat * list N) := fold_left (fun a w => unpack 16 (fst g) w a) (snd g) acc.
Definition leaves := fold_left (fun a n => register (Value n) a) (seq 0 46) (1%positive,PositiveMap.empty value_tree).
(* Regenerate these entries with scripts/generate_ch22_triangle_certificate.py.
   A reverse shortest-path search clips the cost at 45. The kernel checks the
   bound on every legal transition, without assuming the search is correct. *)
Definition table : list (nat * list N) := [
  (20, [0x10026002500250026002700260026002700280027002900280027002800280029002a0029002b002a002c002b002d002c0029002a002a002b002b002c002c002d%N;
    0x100200021001a0019001d001c001c001b001b001a001e001d0022002300230024001f001e0020001f002100200022002100240025002300220024002300250024%N;
    0x1000f000e000e000d00170018001800190019001a001a001b001b001c0016001500150014001c001d001d001e0018001700190018001e001f00210022001f0020%N;
    0x1000d000c000c000d000a000b000b000c000a0009000900080008000700170016001600170014001300120011001300120012001300100011001100120010000f%N;
    0x100060007000700080005000400040003000f0010001300140014001500150016000e000f000b000a000800090009000a000700060006000500110010000c000b%N;
    0x100020001000d000e00030002%N]);
  (19, [0x1002a00350035003800310035002c0033002a0030003700360036003100340035003300340032003300300034002f0033002e0032003100300030002f002f002e%N;
    0x1003b00390026003d0039003800380039002c002e00280036003c003a002800390039003b003a0037003800350035003400380036003600380037003900390037%N;
    0x1003e003f003b003d0024003f0022003f004200400026003a0041003c003d003e0040003f003a003b003b003a0024003d003f003e00260039003e003d003d003b%N;
    0x1004700460046004100440045004300440020004400400042003f0040002c002d003d003c003e004100280035002a003300330032003400330022004200420043%N;
    0x10020004d0050004e004d004f004e004d001a004c004b004a004500480048004b004000470033002f001c004a004a0049001e0048003f00460020004200240041%N;
    0x10041003e003c003d0016005600560055001c004800480045001e00500054005300180052004c00510049004c002200470042004f001e00440044004300430042%N;
    0x1001a004a004c00490049004a004a004b004b0048005000450053005000450044004e0044004f0042004d00430044004e004f00470043004d004700400046003f%N;
    0x10060005f0010005e005e005d005d005c0048005300450050001a0058005a0059005b005a0051004c001c00540057005400590058005800570018004c00520051%N;
    0x100640055005500560056006600660052006600560052006600510052001600520016006500120063006400620014006400120064001000630063006200120061%N;
    0x10032002d000e005c000c006e005c006d00100060000c005c000a006e006e006d000c006c006b006a000a006900690068006800670018005a0065005b00140056%N;
    0x10057004a000e005e006e0074000e00750008006900690074000a006b007300720008006700670071007100700063006f0055006400350031002e002d002d0032%N;
    0x10053004800560076005a00510059004c005e006f00620064004a0057004c0059004900580063005f0077007600780077007600650052005b005800490054004b%N;
    0x1006f005e006f006300620063006700680008007300060067007d007c000600700070007b007b007a007a00030051005a005e00790014007700610078005f0061%N;
    0x100800001006400780055007700750079007f00750077005500760056006600650079006000650066005b00520004007a007a007e007e0002005c005d005d005e%N;
    0x100020080%N]);
  (18, [0x1008d008800880089008c0082008b008a0086008900850088008300860082008500810084008a0083008900880088008700860085008500840083008200820081%N;
    0x1008b0097002a0090008a008e008f0096008e0095008c0086008e0086008f0089002a008c009300940090008a0093008b009200910090008f0086008e0083008a%N;
    0x1002c008d009c0084008d0082008600830085008600840087002a009b0028009b009b0097009900970097009a00280099009900980090009300930092008a008b%N;
    0x10096008f009e009600a100a000a0009e0026009f009500890099009e008f009d0089008f002a008d008d00860090008600890086009000880099008f008c008a%N;
    0x100ab009700aa009a00a500a900a800a4002600a30098009d0099009100a700a600a500a100a400a200a30098009b008a0097008b00a3009e00a200a1009e009d%N;
    0x10024009f00ae00a900a900af00af0098002c009c002c008c00260099009f0098009c0082009d008f002800ab00ab00aa002400ae002400a500ad00a400ac00a8%N;
    0x1002600ab009f00b800a900b7002a00b500b600950091008b009800a600a600970082008300b500b4009500b300960095002200b200b200b100a400b000280090%N;
    0x1009f00aa009a009700b200ba00b000a900b100bb00bb00ba00ba00b000b6008f0095008300b5008600b9008400b5008800b40087009900a700b50082008e008f%N;
    0x100bc00be00c400be00ae00c3002200ad00c200ac002400c100c100aa00ae00c000c000bf002000b200be00bd00bd00b1002000bc00ba00bb00bc00b100b8009a%N;
    0x10087008800c70087009f00a700a7009a009900930093008e0098009200920093001c00c600c600c5002600c100c100c000b100bd002200ae001e00c4001e00bc%N;
    0x100ba00c8009a00aa0093009d008b009300ae00ba00a900b000af00a900a100af00a00098009f00a9009800af009800a0009d009e008d00c700880085002c00b9%N;
    0x100da00d9001800d800cc00d700c500d6001c00c4002200d500b200d400d300d200d200d100d000cf00ce00cd001a00cc00c900cb00ca00c900920098002800b6%N;
    0x1009f00a10092009e00a900a200af00a100a700a000a900df00df00a700af00a700a70092001600de00de00dd001a00c600c600c9001e00d300dc00db002000da%N;
    0x100ae00e200c200b100ad00ba00ac00bb00d100ac0089009500ae00a400df00a1009f00e000ae00e000e000e100a700df00df00e00097009200a700af009a00a7%N;
    0x100c400c9002000d000bc00e5002000c200d500c000b200ce00ce00e400c900ca00ca00be009b0091008f008e00a500aa00b100e300aa00bf00bf00c000c400db%N;
    0x100e000a200c400eb00eb00ea00db00e900cd00ce00bc00e600be00e800b200e200b100e700bd00e6001800cc00d800d700bc00cf00cc00c500c500cb002200d0%N;
    0x100f600d900f300f500f400f3002400d500b200ac00bc00d200b100d1001800f200d800f1001c00dc00f000ed00ef00ee00d000ce00cf00cd00ed00ec00ec00db%N;
    0x101010100001000ff00ff00fe00fe00fd00d500c300c400d900da00e500f600fc00fc00fb001c00fa00fa00f900f900f8001a00f000f200ef00f100f7001e00da%N;
    0x100bf00aa00b000ba00a800ba001600d8001801080012010701050106001601090016010800120105001001070107010600140105001201040103010200140101%N;
    0x100c200ce00cb00c900ad00c000c000e400e400c000be00ca00bd00be00b60093009e008b00a300a7009b009300a3009700a1009a00d500ce00d200bd00e900d2%N;
    0x100ac00e400d300be00f000c500da00cf00d900ea00dc00c900ed00cb00ee00ed010b010c00d300cf00f600f300d900f500d8010b00d7010a00d600d700bb00b1%N;
    0x100f900f4010e010d010d00f1010900f1001a00fa00cc00f9001400de010500dd00dd010c00dc00d9001c00f600c600f300d700d600de010b010b010a010a00d7%N;
    0x1011a0119000e011801180117000a01160116011501150114001e00f600c600ed00cc00ef00c500ee01070102001a0113011301120111010e0110010f00fa00f3%N;
    0x10122002d002c002d008d01210121002d008701210120002d0012011c000e011f000c011e011f011d00100103000c011f000a011e011e011d0010011c000c011b%N;
    0x1008d008400930096009c00c700810122009c012200b90121002d009c002d008401210087002d0122012200810081008200b9002d00b4012000b300b4002d0121%N;
    0x100f000f3010c010b0107012500dd012400f300f4010a010b00a400bf00d600c500be00e9009001230123008e00b700aa00b6008a00840081008500820084002d%N;
    0x1011e012e000e012f000801160116012e000e012d000a011a012c012b000c012a012a012900080128012801270127012600ff01250018011300d8011201060124%N;
    0x100e600cd00cf00ea00b200e600e600e800cd00cf00d500e200ce00e700e200a800e700ac00e200e400e700e200e700ce00e100e000e200e1000e00ff0010012d%N;
    0x100d8013300cc0132013200f400c60131013100f500c50130013000f300f500d900ea00cf00c100c300e200bb00e700b100db00ea00aa00df00e000df00c400fc%N;
    0x100ab00a700d000e600c6013a00fa013a011301390139013800120101010701370108013601360135011300f9011200f80134011200d400e400bc00eb00e600d1%N;
    0x100de013f00d8013e013e00f800d7013d013d00f900d700f700ff013c00140111010401100102013b010f010e00db00ca00de010e00f200d700ef00d600f700ef%N;
    0x100cc013900140143010801330133014500ff014400160143014301420142014101080112013601340135013600ba00a800e500cd00c4013100c9014000eb00e9%N;
    0x1000a014c014c014a000c01180008012c014b014d000601280128014a0008014c014b014a0006014901490148014801470147014600c300bf00c100e000da00eb%N;
    0x1013c014f00de01360125014e013b01100109010b00f1010a00f700d70106014e010c00dd00a500e000a200a900ad00e200e000b000bf00e000e900be01280115%N;
    0x101420135014f010200ed00f5011100dd010e010c01050142011f00fe00fe015001090112014e01060125015000f200f9011201340124010600d200cd010b010d%N;
    0x100d9014000c900ec014000db014000eb014000d900e800e600eb00e8000401550155015401540153015300020105011000dd010f012f013c0152015101430136%N;
    0x10141014200c60132013100ec00de01570157013400f800f9010b0156010a013e012400dd00d000e500eb00ca014000c900ef00f400e600e70131013000f500f3%N;
    0x1011c015d015d015c010101420100014101580100013a00f500cc013e013200ee0105015b015b013500dd015a015a013600f601310143013f013f015901000158%N;
    0x100020161016101600160000100fa01320101015f015f015e%N]);
  (17, [0x101730172017201680171016a016301680170016c016c016a016a0163016f0162016e0168016d016c016b016a016a016901680163016701660165016401630162%N;
    0x1016b01680179017c017701680176016e0174017a0173017b01710165017a0167016701650165016301790177017701780177017601760175017401730173016b%N;
    0x1018d016a0171018c018c01690169016201660164002a018b018a01890188018701860185018401830182018101800174017c017f0168016e0174017e016d017d%N;
    0x10196018e01860193017a019501800194017101660193017a002a0179017901920180019201770182018601740180017101910190018f0162018e016301740170%N;
    0x101a6016801a5016e01a401a001a3019f01a201a1019e01a0019f019e0026019d0193019a002801860196019c0186019b0174019a019a0199002a018001980197%N;
    0x1018901a501ad01a701a701ac002a018a018a01ab018a0188018801aa019d01a901a9019f01a901a801a801a3017901a601a601a501a7019f019f01a30179016f%N;
    0x10192016801bb019301ba01ac019101b90185019a01ac01b8002801b701b701b6002401b501b401b301b301b2018a01b101b101b0019d01af01a801ae018b01a6%N;
    0x101c001c301c2017701c101ba01c001bf002a0198019d01ba01bf01be0028018b018b01890024019d01b501af01af01a8019d01a701ba019f002c01bd01bc016f%N;
    0x1016d017b01800197019701c9019101c801ab01cc01ab01cb01cb01ca018f01c901c901720172018201c801c701c701c601c601a0002201c501c501c401c101af%N;
    0x101d601d501d301c901bb01d401800184002c019101ce01d301cd01c7016d01d2002801d101d101d001d001cf01bc01920192018201ce01cd01cd01a001a0019e%N;
    0x101db01de01dd01dc01dc01db01c201da002801c201bb018501ce01d801cd01d9019801d6019601c701c2018400280180018001d801d801c9002a0191019101d7%N;
    0x101e801c401e701e6002401b4019d01b601c101e101e501c401c401e401e301dd01d001e201b401a901b301a801d101b101b101a501e101b001b001e001df01db%N;
    0x101f101f5002601b4002601d101e801df002401ee01ee01ed01f401ea001e01f301f201f101f001e7002601ec01ec01ef01ee01b301ed01b201ec01eb01ea01e9%N;
    0x101fb01fa0174016d01d6016a01c7016301c60168001c01f901f901f8002401ec002001e501f201e301b501b3002401f7002201b501b501f6001e01e501f301f1%N;
    0x1016f01680171016d016a016b0171017001d601700200016c01700199016c01700028018a01bb018801ff01fe01ce016f01cd016801a0016e01c2019601fd01fc%N;
    0x1020a020901c20174019d02080208020701850206020602050198020401c2019401940203020201c8019801c80198018f01700201019901700191017c01ce017c%N;
    0x1018601890189018201b50208020d020c020c020b01c1020801ba020701b5020d0208020c020a020b01d101b601f401b301df01b201ad01a9018a01a6018801a5%N;
    0x10196016501ef02110189018701870210018601a401a4019f0185020f020f020e020e01a501f4020d002601bb002201f401c501df002601ad01c101a9018b0192%N;
    0x102150214019d01d401d4018700260186019d0185020702130194016d018601d4018601a701850207020f021301c101ff002a01bc01a60182002a01ce021201cd%N;
    0x102220221001802200216021f01f8021e002201ee01e801ed001e01f2021d01f00024021c021c021b01e5021a021a021901e5021802180217021601f801f80215%N;
    0x1001a02160016022802280227002001e8001c021d02260225001e022401f30223001e0222001c01f301f30221001802160220021f021f021e0022021c02240223%N;
    0x101a7023402080233020a02320231020602060230022f022e022e022d01bb01fd01ff0229022c022b022a0229019301fc019e01a501b801fc01be01ac01ac01fa%N;
    0x1019b017e017e023c01c5020d020d023701b402310231022d023b022f022f023a01c0022c01ba01fb01bf022a01c1023901b502390238023702080236020c0235%N;
    0x101c501ed01e502400240021901d101eb019d01eb01eb01e901c5023f023f01b201c4023e023e023d01f401c001b201ae01ae01a8018001da01d6016601ad019b%N;
    0x101e102440244024301ba0229022901e001bf022b022b01b0018001a60208020a002401c101f30242002601f701f701f601b701b101b601b001b50241002001c5%N;
    0x101e8024c024c024b0225024a024a024901c201cd018b0248002801ad0212019b01930247017a017b01b501ef0246024401c001a801af020a021b024501b60244%N;
    0x10018025702200256002002240020025001f20255025402530020024e00200252001a01f901f90251002202500250024f0022024e024e01ed024e021a021c024d%N;
    0x10260025f021a025e01ee024d01ed024b0219025d01f2025c01f0025b01e8025a01e3025901e702580219023d023d01b201e501f1019d01e101e501e301c401dd%N;
    0x1026802670267026602520265021802640224021a0223025e02630262019d01d001a901b001f4023801b501c0019d02310231019f01c50241023b026101ee023b%N;
    0x1027502740274027302720271027102700270026f01f701eb01c5026d001c02680024026e024e026d0224026c026c026b0018026a0220026900200222001e0268%N;
    0x10280027f027f027e021c027d0020027202650264025002650272024f024f0264001e0272021d027c0272027b027a0279001c02780278027702770276001c0275%N;
    0x10285028b0016028e0016028d001202850010028c028c028b0016028a001602890012028802870286001402850014028402840283001402820282028100100280%N;
    0x10219029201ed023e023e01dc01f601e901ed0219023e028f01eb01b001e90291023f01c301b60187029101b001e40290028f01c30018028a0018028d0012028c%N;
    0x101ad029601a90295002a0212021201a401a701a201860297029601a5029501e0021201a601a401a5019f01e001a2020e026e029401ec024d024d024b02400293%N;
    0x1025002180255026402250215025302a001ec029f029f01e901c502940294029e024b029d0251029c029c029b024901e70186029a01a40299017901cd01ad0298%N;
    0x101f301f001f701b601f6024401f502a201c5024001df01e401c401f5023e02a2021c029401f2021a01f0025e002601b701b7029601b1019f022601f8021c02a1%N;
    0x102850227022702a902a502a9021d0223001a022602570254025002a801f902670267026301f902a702a702a6022802a502a502a402a402a301a7020701e5026c%N;
    0x101f902ac02ac026301f802ab02ab02aa0265024b0264025d025e02920262025e0252029400160220028e0256001a027502160274001a02780216027700140228%N;
    0x102b60270025602b502b402b302b302b2019d01ff01ee029f01ed02b101e502b001b5024d01f10293024001dd021602af02af0266025002ae01e502ae02ae02ad%N;
    0x101e502550216025401f80253028c0286001a026a026a02be001a02bd025702bc02bb02b402ba02b9027202b80275026702740266001c02b702b70271022602b6%N;
    0x101f902ca001e02cb027502ca026a02c902c902c800120284028c02c7001a02c602c602c5028a02c402c402c3027802c2027702c1026a027402be027302c002bf%N;
    0x102d902d8001002d7001002d3000c02d602d502d4001202d3000e02d202d202d1000e02d002d002cf000a02ce02ce02cd02cd02cc026802230022026e022202ae%N;
    0x102e402e302e2002d002d02e102e0002d02df02de016602dd02dc002d000e02da001202d7001202db000c02d902da02d800100287001002db000c02da000a02d9%N;
    0x1002c002d019102e2017102e902e902e202de002d01910197002d02ea0191017102e202e9002d02e202e802e1002d02e802e802e702e702e6002d02e502e502e4%N;
    0x101bd016f01bd02ed02ed02e101c801d501c702e3002d0202019802df0194016602ec002d02e402dc02e302e4019101d6002d02eb02eb01b9002c02e002e5002d%N;
    0x1019802f102de02e8020801bf01800177017702f002eb02ef019102df02df02e901b901c902e202e102e102ee01980171002d02ed018001d601d601c7002d01bd%N;
    0x102df02f202e402ee02dd02f20174020f002802120174017f017f016e002c02eb02eb02e8002c01ce01b5023b002c01bc02eb02ed01b9016201a001c601bd01b9%N;
    0x101df021101af01cf01ad01b101a901e201a802f601f3025101b501ea01f101e702e202de002c0179017902f50194016502e002e502f102f4020302f302e502e1%N;
    0x10257021f02720221027c02ad0254021e02b502fa02a1024b02a0024a021c026501f102f901bb01ab018002f801da02f70186018401e5024f01b5023f01f401ef%N;
    0x1028002ff022002be001802c6022002c5028b02fe001e02b7022702fe02260267027702fd02a902fc01f9022501b4024601b302fb01f7024601eb01a8022802b4%N;
    0x101f3027c021f02b50280030500180304028e0303001402bb028802ba0286030202b7030102bd02c202bc02c102b90300022002a502cb0221001c02cb02220218%N;
    0x1000e0312000802ce02ce0311000e0310000e030d000a02d5030f030e0010030d000c030c030c030b000c030a030a0309000803080308030703070306027202ae%N;
    0x1025a03140318029d025903170316024b023801e901e9029d029d024b01db0315031501e901dc03140314029d000e0280001003100010031202d90311000e0313%N;
    0x1025202180218032001e5031f031f021701f1031e031e031d01c5031c031c024b01c4031b031b025d026d031a031a029d026b03190319024b0294024b0217025d%N;
    0x10317024b0208022f0208022c01a702290208032401c101eb01ff01e201c0032301be022901f30322025c0321025a03180259031601b301e901df031401b2029d%N;
    0x1021a0264025e0329026202ad01f7032801b4023b0224024202a1021701e302190240023e01c4032701f5032602a8032502940217024c02170217031d01dd0317%N;
    0x10339033802bd0337033703360336033501c5021b024e0265026d033401f30333026c0332022003310330032f032e032d032c032b022402ae022302ad0263032a%N;
    0x101fe01e001c201a601fd01a501a501e001fa01a501e50340001c02bd02b7033f02bd033f033f02700018028902bd033e033d033c0014033b033b033a028d0339%N;
    0x102ae026402ad032902aa026301b401eb01ee023f018601fd0180017c01ad018502120297018501ac02390244018601b1019d0341034101b0019b01a5022d01e0%N;
    0x10022025201f302ac01c5026502510346026e024d02b001e7024d01e90228034502cb02a7022003440344027301f30271021f034303430342022102ad026602aa%N;
    0x102cb0271021602c9028a02690269034c0014034a0280034b0016034a034a03490349034802c6033702c50336028a02be02c402c002c3034701f302b002b0025e%N;
    0x103580357026d0356026c035501f90354021d02600225035302420352022803510350034f034e034d02680271026702700266026f02aa027001ad01a402680242%N;
    0x101f3036202b7027a001a030402bd036102c202c103040361036102c1001603600304033d035f035e02d3035d0016035c035c035b035b035a0304035903590358%N;
    0x1036c036d0008036a036c036b000a036a036a03690006036803680367036703660366036501ee026d023b036402b702c201b5036301af032401b401af01f9033f%N;
    0x1000a036e000a0371000c02d0030802cd000e036f036e036d03710370000c02d20008030f036c03720308036d000803710006030803080370000c036f0008036e%N;
    0x1020d037501c3037401ae01e9021d025102ac02ab026302aa0223034601c5024c0251024a0346024902230263034603730346026202b00293025d024b03730293%N;
    0x1023f01e401f0029c02510215034602140254026601ec01b3024d01b2028e02a502a8026402fa025301b5037801d101a901c3037701ee0376023f01db02b1029d%N;
    0x101f902af02ac024a0228037d037d02c00273034202a5037c02a7027002a4037b022802c40228033902ff037a028c02ff028b037a0257027402c5027602fe0379%N;
    0x1021202f501da019c01da017f01f7036301b70189034a0345034503820283038102bb03800305037f028d035903390358034a02c4034902c30348037e021c01ed%N;
    0x102ff0387028e02be02bd038603390385037a0384024e02a1021a0383025202a10265021902bb022702bd027702b402a902b802ad0270032a02b202b5018601da%N;
    0x1022702b9001403600288038c03130305038b038a030403890289035903800358037f038802c60277027802a7028503490014035c0285035b02da027f027f0387%N;
    0x101e5025c026802b80226032e0267038f0216034402af02530285038e038e02c3021603370227038d038d034702c2027002c1026f02bf0273021602bc028502ba%N;
    0x1039c02640249039b039b03290004039a039a03990399039803980397028403960396039502d7039403940393035c0392035b0391028403490283034803810390%N;
    0x103a303a2036202ad025103a103a1032a0352032903a0039f039f02ad02a6032a0260039b025f03290353039e039d02ad025c026402640329032902ad01e7039c%N;
    0x102be02c0027302bf027102ad0342026601c4026b01c40259023f031401e80265025a033401e303a402ca03a00353039d01f0039b02a702fd035402a601f803a3%N;
    0x1025203a8024e026c027502c902b802a60225026301f902b602ac0346025103a7021503a6030103a5022102a6027c02a602a603a2024a039e039e02ad0242025e%N;
    0x1039103b1021603b002ca03af03ae03ad027502c2027402c1027303ac028e035002b403ab025703300256034e02b303aa02a502b30304033703030336030203a9%N;
    0x101b5023801ee020d01f4024101b40363020d01db023b01e90375037401f903b50304033102890331033103360289035f03b403b3028103b20289039203920391%N;
    0x103bf03be03be03bd024202f90216036102ca03bc022003bb02c903ba03b903b803b703b6026a033702be033602c0033502bf0336026802ac0254032c01c5025a%N;
    0x103c500010185023401fc016e01bb01b1032302910240031b024e0240021603c4028903510360035103510358036003b403c303c202db03c103c103c0036003bf%N;
    0x1000203c703c703c603c603c5%N]);
  (16, [0x103dd03dc03db03da03d903d803d703d603d503d103d103d403d303d203d203d103d003cb03cb03cf03ce03cd03cd03cb03cc03c803c803cb03ca03c903c903c8%N;
    0x103ca03f303f203f103f103f003ef03ee03ee03ed03ec03eb03eb03ea03e903e803e803e703e603e503e503e403e303e203e203d603e103d103e003df03df03de%N;
    0x103e3040504040403040303f3040203e00401040003ff03fe03fd03d903d903d703fc03d503fb03fa03fa03f903f803d303d303f703f603f503f503f403e003ca%N;
    0x104170416041504110411041404130412041204110028040e040e03ef041003ef03ef040f040e03ec03ec040d040c040b040b040a0409040804080407040603e3%N;
    0x1042a041e041e042904010428042804270426041f041f041d0425041104240423042204210420041f041e041d041c0417041b0416041a04110419041404180417%N;
    0x1041c041b043b041a043a041904390438041804370436041504350411043403d004330413043204120028043104310430042f042e042e042d0424042c042c042b%N;
    0x1002803f2042f044804480447002a040104010446041004450445044404430418041803e50442043504350441002a03f20440043f043e0420043d043c0401041c%N;
    0x10459045803e30457045703e704230452045604550455044f0454044d04230453045204510450044f044f044e044d044c044c044b002604100022044a044a0449%N;
    0x103fc046703fd03f8043404500466044f040e0465040e04640464045b046304620462046103ef040b040b0460045f045e045e045d045c045b045b03ed045a0459%N;
    0x1040e0474002a047304730406041004720472043504090471047104700409046f046f046e0406040204020432002a04090409046d046c0456046b046a04690468%N;
    0x10028045f0485047e042e047d043e04840483047a0482048104800476045f047c045e047f047e041f047d041d047c047b047a047904780477047604750026040e%N;
    0x10495047c0494047800220493049304920022042f042f04910490048f048f048e0026048d048d048c0485048b048b048a04100489048904880487048004800486%N;
    0x104a404a30020049f001c04a204a204a100240493002404a004a00491049f049e049e048e00240485049b049d0024049c049b049a04990482049804970496047e%N;
    0x104b604b504a9040703ec04b404b304b2040b04b104b104b004af04ae04ae04ad03ff045b04ac04ab04ab04aa04a904a804a804a704a603d803d803d604a504a4%N;
    0x103ef04c304c304c2040104c104c004bf043904be04bd044d044304bc045604070433040a03fc03f603f804bb040a04ba044003f1040904b904b804b703ec04b6%N;
    0x1043104cd048504cc04cc04cb04ca041e040104c904c904c80444047703ff041704c404c704c70414040e047200280409040904c6041004c504c504c403ef0433%N;
    0x104d50444044004d804d704d604d504c404d404d30024042f042f049d002a0424041004ca04090400042f04c504d204d1040e043f043f03fe04d004cf04cf04ce%N;
    0x104e504e404e304e204e2041904e104e004e004df042f04de0410048404490481002804dd002404dc04dc04db03f2043f04da04ca04d9041e046c0446043e0445%N;
    0x1042f04d0041004f004f004e5041004ef04ef04e204c504ee04ee04ed04dd04ec04eb0400040004ea04e904e804e8041504c004e704e703cb048c04e604d704e5%N;
    0x1002604dd04dd044504d004d4044304a9002c0443047304c00436040204f404d704f604f504f404e304f304e104c404f2002a0443044304c0040e04c604c604f1%N;
    0x1049005070506050505050504002405030503050204dc0491050105000500048e002404ff04ff04fe049904fd04fd04fc049904fb04fb04fa04f904f804f804f7%N;
    0x1001605160516051500220514001e051305130512001e0511050e0510001e050f050e050d050c04f9050b050a00220503002205090490050004900508001c0490%N;
    0x1052b052a04d5052904d4052804f305270526052505240523052205210520051f051f051e043504a70441051d051c04aa0518051b0432051a05190518001a0517%N;
    0x1053805370537053604730404040404e704a904bf04bf03f3049b052b05350534053305320531053004ec052f0445052e0444052d0435043204410519043e052c%N;
    0x10478053c04c9047b047b04790444041d0477053b00240410040e053a04da03ef040904a904dd040604040539040e046d043e04f304f3043304f403fd03fd04a6%N;
    0x1002804950495048304dc04940494048004af054b047c054a042f05490548054705460545049505440543054205410540053f053e04af047c047c047a053d047d%N;
    0x1055705560555055405530552042f042a0028046c046c0551049b04d504d50550054f044204420425040104bc04bc03d0044504350490054e0026054d049c054c%N;
    0x1056203fe05610560056004590520055f055f055e049b055d049b053d0535047804cd055c04da04d904d9055b043e04f6043e043b04d5055a04fe055904cd0558%N;
    0x105740573051205720020057100200570056f056e0022056d056d056c056b056a056904fc05090568056705660565056404090563002604f40410045e04310562%N;
    0x1057f057e048a057d047d053c053c057c001e049f0490057b0024054f054f057a0501057905790578001c05130018057705060576002005750575050800220574%N;
    0x1058b04110548058a058805890022049b0548053504dc053d048505330588053105730587056b056905690586058505840584058305140582058205810580057f%N;
    0x105090595059505940593059205920591042f04d5041004f30410058c058c052404a005900590058f042f058e04dc058d058d052f0485058c058c041f047e058b%N;
    0x1049f0569041005a2057105a105a1048a001e05a00024059f001e0499050e04980571059e059d059c001a059b059b059a00200599059905070598059705970596%N;
    0x1002204dc05480494057405b205b105b0002005af05af05ae057405ad05ad05ac05ab05aa05aa05a905a805a705a705a605a505a405a405a30024043e049f0482%N;
    0x105c305c2001805c1001805c0001405bf05bf05be001405bd001405bc05bc05bb001405ba05ba05b905b805b705b705b6044a0535042f05b505b4056c056c05b3%N;
    0x1053e057c047c05d105d105d005cf053c05ce0479047905cd05cc05cb05cb053c001605ca001605c9001005c805c805c7001605c6001605c1001605c5001205c4%N;
    0x105da05d9057b05d805d805d705a205d4044905d605d6057d057a05d1057805d505d5057c054d05a2054c05d40547048a05d3057d054305d1054205d0053f05d2%N;
    0x105de05dd04e105dc05dc051b001e0490042f054c04100483049f0487057a054a043e05430482053f04f4054b053505cf048405ce048105cc059f05db042f05da%N;
    0x105e90459002404960496042e00280424049505a2041005e805e805e60026049504da05e704ca05e605e505e405e404e2043b05e305e205e105e105e005df05de%N;
    0x1054805f1056e05ee048d048905f305f2056a048a04fc057d05f105f0056605ef05ee05ed056405ec04010438002604da002804af04f405eb052005ea040105e9%N;
    0x105fc05fb047c05fa053504d400180506001e0575049f0573051705f905f9057204ff05f8049f0593049f05f705f705f604a105f505f505f4048d05f30571056a%N;
    0x106010600059f05ff057105fe05fe05fd048d05da054705d305d305d704950489048405d1048105d205d2057c002005480024054d054d0489002605fc047e05e6%N;
    0x105030492050205d3043e048304820480049c0606049a060504970604049f04fd0024048d049f0603060305d3041004cd049f044904870602054c0557057b0601%N;
    0x1060c060b060b060a0028044000280561002a04eb0026043103f2040004c506090026048504f305e305e30411049f0608049004980020050105010607054d054c%N;
    0x100180517051705aa05bd0515051506150024050900200511051106140501057306130612061205720020057405740611056f06100610060f056f060e060e060d%N;
    0x10570061f0016061e001205c805c805c2001a05770577061d001a061c050c061b001a061a050c06190618060c06170616001e05af05170612001e05b4051705a7%N;
    0x10574062a06290628062706260625062405b2059405000592056505910568062306230622048e062105640620001a056f001e0501001e0599051704a10501049e%N;
    0x104dc0632058006310022059f04900630049b062f0498062e054f05a20579062d04a00483048305d1049e0480001c05a00018059b0506059a050f0507062c062b%N;
    0x1002005b405b4063d05a8063c05a7063b063a063906380637061d063606350634049b043d054f0633040e05e4054f04450514049e04dc048b0494048a04a005da%N;
    0x1051305000512056500160506002204ff050106470577064606460645001205bf05c80644001e0598001a064306430642001c06410641064005c6063f063f063e%N;
    0x10018050c061e050b061c0655065406530014065206520651001a06500650064f05ca064e064e064d063a064c064c064b064a064906490648001c061305750593%N;
    0x106610660000e065f065f065e065d065c065c065b0511059d001c05a8057406580511065a065a060f00220659049f0658061c06570657060f001e0656001c050e%N;
    0x1001005c30010066f0010066e000a066d066d066c0010066b001006660010066a000c0669066806670012066600120665000e06640664066300120662000e0661%N;
    0x1040903ec03ec040b067c067b067b067a06790678067806770676002d002d06750674067306730672002d06710012066b0012066f0012066e000e06700670066c%N;
    0x1002c068b068b068a0689002d002d0688002a04630687002d06860676068506840683002d002c046304690682046306810681067b0680067f067f067e0674067d%N;
    0x10409045a0687069604c00402002d0695068006940694069303ef04ee069204be04be044d0689069106910690069003e00688068e068f068e068e068d0463068c%N;
    0x1002d067c002d0679067e002d002d0683068a069f0686069e069e069d0409069c069c0690002d069b04690454069a06990686068f0673068e002d069806980697%N;
    0x1044206a5040906a4044606a304d204c404440441046306910469068603fc0685046306800674002d06730683046306a2002d0689068906a104090680068006a0%N;
    0x1069a0461046106a9046306820463067e068b06a806a80450068906a706a704bf002d06a6049b04d0002805e504d206a5049f0579040e04ae04de047804dd0442%N;
    0x1046c04c006b006af002a06ae04e9045a046c03fc068b067c03ec04b3048506ad002c06ac06ac045c002d0439043904bc0473043604360435002d06ab06ab06aa%N;
    0x104bf06b9067406b806b706b6067206b5002806b3002a06ac03ef06b406ac0400002c04e9044306a706a703d0043f04e506b305e403fd06b206b206b1002d068b%N;
    0x106be06bd04e90563046c046b0400045b06ae045a04c006bc0402055e040904c0002c0401002c0689068906bb002a0469002c06870689067404bc040706a706ba%N;
    0x1059006c606c506c406c406c3002605610020044a044a04d0049006c2042f06c1057b06c0002c002d002c069206920679044306a106a106bf042f058d002c06be%N;
    0x1001c05ab05b405a5042f06ad05710608060806cf002604a0040e06ce040906cd04af06cd03ec06cc04f406cb057406ca042f06c904a006c806c806c704950590%N;
    0x1049006d606d606d5050506d406d406d30511059305080592057305f6057205f404ff056805f806d2059304fc0592062105f6062205f406d10020056d056d06d0%N;
    0x1059f05680493048b04a00489048506dc048b06db049c06da048906d9001a0613051606d80022056b001c0598049005ae050606d706d70636056d06110490065a%N;
    0x1051305ae05af063d061b063b061906df061606de00280473044a04db0026054f054f058d06b30560058d04440020051404a206dd04990546048905d10503056a%N;
    0x1001005b805b806e7001805c6061e06e6001806e5061e06e405c4061705c206e3001c063a0506061d001c06e2050606420506064f05c706e10022057105a006e0%N;
    0x1064106ee064006ed063f0635063e06ec04a2056e001a05a8001a05ab00140516051606eb0613051205a0065a06e906ea001c06e9001c0656050f06e800140618%N;
    0x1001a04a204a20597051306f705c60576057606f6001406f205b806f5001805ca001a06f406f406f306f206f106f106f0001e06e206e206ef0643064a06420649%N;
    0x100100703000c07020702070100100700000c06ff06ff06fe000c06fd06fd06fc06fb06fa06fa06f9049006070020056b05130607001e063a0598065a05af06f8%N;
    0x1001007080010070b0010070a000c066d066d0709000e070c000e070b000e070a0008065d065d0709000e0708000e0704000e0707000a06680706070500100704%N;
    0x1072507240723072207210720071f071e071d071c071b071a0568071905660718071707160715071407130712070d07110710070f070e070d000806fb000e05b8%N;
    0x10553072f0490072e0499072504980723059e071d059c071b050905670567072d0580072c057f072b058e072a07290728047807100476070e0570072704fb0726%N;
    0x1073a0739049205d30729070d07380737050306ad06ad0736058d073504420734053d044404d507330590054a058e052f052f051e073207310731055407300553%N;
    0x1049307430743041e052f0553049906ca0499049e0498048e0575074205ff074105020740049f0647054805410482073f0482073e0497073d0611073c05ff073b%N;
    0x105000581059d074f06f4074e063a06380638074d05ae074c074c074b074a0749074907480747074607460745044a04de041004d9042f05f3059f074407440557%N;
    0x1063a075c075c075b0014075a075a075905c9075807580757075607550755075405af06ca06ca072d05740753075305840752075107510728050e075005010582%N;
    0x104f4076c076b076a0538076905320768052004c8051f07670766041b076507640518076304990762049f05ad07610760076005a4050e0500075f075e0018075d%N;
    0x1002804da04d50526056104ca05200765051404db044a077304dd0772046c0771041007700410046504ec04ad040e076f052005de0442076e04350518052b076d%N;
    0x1077c05a4077b077a06f807790512060f0572077805b207770777077605f40775049506c5076b052704dc058e0410042604a005850774072a072a072805e5045a%N;
    0x1078907880480057d0020078704a2078605480785056e078404dc0783060707820509049104910781048e0486051607800612063606e9077f077e077d05af05a5%N;
    0x106660792001805c9079107900790078f0641078e078e078d078c078b078b078a061306dd057706120022078704a007830514056a049e04fc04a20657050906d0%N;
    0x1054f053d054f058e04dd07990445041f04a005680489078105a0079805af079705a0063c063c063b04900797059b07960796063b059b06540795079400160793%N;
    0x1072e058706ca0747074a07a507a50583056f07a4051307a3051207a2079807a105c007a00640079f074d079e079d079c079c079b0748079a061c064a002a04af%N;
    0x1050e07b7049007b607b507b407b407b3056f051207b207b1001607b0064107af07af07ae066207ad07ac07ab07ab07aa07a907a807a807a7059e07a6063a072e%N;
    0x106e207bc07bc07b307bb07ba042f07b9048b047d06e205a50761075604a007740774058f0514058005030588063a07b80571056904fd05860509075207520747%N;
    0x107c607c5000a07c407c407c307c207c107c107c007c007bf06e207600511054e040e05e2049307be0509075304a0055d04950774077407bd05b4062a05af07b6%N;
    0x1000c07d306fb07d2000606fb06fb07d1000c07d0000807cf07cb07ce000c07c9000807c807cb07cd000807cc07cb07ca000e07c9000a07c807c807c7000a07c6%N;
    0x1000e07d3000c0661000c065f06fb065c00080706000e07d0000a07cf07cf07ce000a07d707d707d2000a07d607d607d1000c0664000c07d507cb07d406fb07ce%N;
    0x1072705940510059207dd05910785062305b30622078407dc07db062007da06210621062005f005ef05ef07d905ed07d807d80621000c0670000a065d000607c2%N;
    0x106dd07df078505b3078407db049b0783049807da049f062a062a062804a107e307e307e2044a059506c207e107e1059107e0062307df07de07de062007870595%N;
    0x107e9053c0503063204920631054105cf0540053c07bb05f205f207e807e707e607e607e505170505049f0727044a056704a207e407e40565051407e007e00719%N;
    0x1061107ef065a0592060f059106f8077706d5077606d307ee044a04940495054b049b07ed058e06db049507ec07ec041e04d407eb044a07ea07ea063104db07e9%N;
    0x105000565056a063104a007f2056807f105bd05c7061d063504a20638051607f007f006350490063906390637063606340597060f05ae06d5063606d3056d05b2%N;
    0x10727073a04a107f507f507f4059906d606e007f3056d062a051007dd07dd07e205b205f6056505f405f1062305ee07dc07dc062004a2051205710593050905b2%N;
    0x1044a0492054d04cd044907f704dc0580051704f9061306460787072705110508061407dd05480567056e056504a20610078607dd044a05ff04a206c207e407f6%N;
    0x1061807fe06e707fd001a06410516063f001a07610516064e0516075805b807fc07fc07fb001c061c061c07fa06130638063a06ef06e6064906e407f906e307f8%N;
    0x10514059506dd080605740567061a05aa08050804063908010612063b06360803061e077e060c080206e90797060e0801050b077b060b0800001606f2061807ff%N;
    0x1001607ac05bb081005c0080f05be080e06f4080d080d080c080b080a080a0809041007ec0514049405010593056f062705700595050e0789080805d305170807%N;
    0x103fd0815081504aa05fc08130773048a054d08140503048b0492048a054405d1043d047d0813047b07eb053b04a2064c05c1059a059a064905c1079508120811%N;
    0x104dd043604f408180818041505fc047c00260496042f055d05680781002c043904730817002c06ae03fd0816040e05e704060415002a05e504730520040105df%N;
    0x1001806430517064005bd081e081e063e0517064a0517081d081d06ed0515081c081c06ec061c063c05b406f8063d081b063c060f063b07780637081a06340819%N;
    0x105b70827059b08260577064006f1063e0641082507ff078b07fe082407fd082304f9062505b20623059906f805710822059308210570082005b2081f05c807fc%N;
    0x100180650001c0761061a082d0014079305c4082c0014082b05c4082a070c06e708290828001806f405bd06f1001807b505bd0790001205bd05bd07ab067005b7%N;
    0x1083808370016083608360835066b083408340833001a07b507b508320791080b0790080a05c00831080f083005be06f0080e082f05c6061d059b064a06e5082e%N;
    0x10646084205af05730573077706e5064f0841084006410756083f0755083e083d06ee064b061d0649063506480639083c083c083b0634083a0577083905bf0838%N;
    0x1079308120850084f066f084e084e084d05c0084c084c084b084a084908490848050108470513065a0513084608450844050807dd05060843050e077c05010658%N;
    0x1085b085a0855085908580857085608550004085408540853085308520852085105c1080b05140822057406f800160791059b078c0517078e079307800780078b%N;
    0x107a3058707a2086c05820747086b0746048e085805640856060e086a07a408690868086707b708660865086407a108630862086106d50860085f085e085d085c%N;
    0x1060f07780778087405110608060808730579087204db08710482071f075307190582057f057f07150870086f086f070d086e07380738070e04f90868086d0862%N;
    0x1086b0855087a087905a0054e054e059206570626057407e0065a087808780621059b064206e6087707970801063b0803061b05a6077d087606f808750875081a%N;
    0x10887073a05750886088605d3057f0738056f07b804f9057205a8088506d608840614088304a20882056e0881056e088004f8087f06ef087e06d6087d087c087b%N;
    0x10890088f088e088d088d088c0613088206f206d806d8088b0761082505ca078c064e078b06f4088a06f3088906f00888044a050205790480049f061105990887%N;
    0x106f4089c089c089b05b9089a0899089808980897072e074904a2084506dd07a2050c0896065508950655086d06f3089406420877089308920892089105770890%N;
    0x104dc08a7043e076b044a08a6044a08a5042f08a404db08a3058808a2058e04880732054207e708a1056f08a004a2075c075d089f089f0755050c0612089e089d%N;
    0x1089108ab04a208aa06f2063f084508a9050905850574074a05130845050107a307a307a2049604ca058e07130571054705a00597056a04fc04fc0621051408a8%N;
    0x108b708b6079808b506f408b408b4074d064107b807b8079c089308b308b30748061e08b20577088e061d088d065408b1080f08b0089408af08ae08ad08ad08ac%N;
    0x1075d089905740752075205840610059605af079d050c08c0051707af07b008bf08bf07a8061e061d08be08bd05c008bc08bc08bb066e08ba08ba08b908b808b7%N;
    0x1051c08c5048504c5054f04ec04ec051f049508c408c4076504ec055505550518054f0774053d0730073008c3076107bc07b507a9076208c2049f08c107b50756%N;
    0x1000208ca08ca08c908c908c808c808c708c700010473076604da047e047e047d04dd04ae047305df04f405e204f308c6047304c9%N]);
  (15, [0x108e908e808e708e608e508e408e308e208e108e008df08de08dd08d508dc08db08da08d908d808d708d608d508d408d308d208d108d008cf08ce08cd08cc08cb%N;
    0x109050904090309020901090008ff08fe08fd08fc08fb08fa08f908f808f708eb08f608f508f408f308f208d608ef08d408f108f008ef08ee08ed08ec08eb08ea%N;
    0x1092308d2092209210920091f091e091d091c091b091a09190918091709160915091409080913091209110910090f090e090d090c090b090a0909090809070906%N;
    0x109410940093f093e0026093d093c093b093a08e90939093809370936093509340933093209310930092f092e092d092c092b092a092909280927092609250924%N;
    0x1095b095a095908f70958095708ef08dc09050956095509540953095209510950094f094e094d094c094b094a0949094809130947094609450944093f09430942%N;
    0x1097a094f0979097809770976097509740973097209710970096f096e096d096c096b096a0969096809670966096509640963096209610960095f095e095d095c%N;
    0x109950994099309920028090509910990098f098e098d098c098b0978098a097609890974098809870986098509840983098209810980097f097e097d097c097b%N;
    0x1092f09ae09ad09ac09ab09aa08fd09a9095109a609a809a709a609a509a409a309a2094c09a109a0099f099e099d099c099b099a002009990998099709960987%N;
    0x109c7091909c609c5093409c409c3090a09c209c1096b09c009bf09be09bd09bc090409bb09ba09b909b809b709b609b509b409b3095909b209b108ef09b009af%N;
    0x1092f09df09de09dd093709dc09db09da09d909d809d709d60028092009d509d409d3091c09d209c709bf09d109d009cf09ce09cd09cc09cb092009ca09c909c8%N;
    0x109f909f809f709f609f509f409e209f309f209f109f009ef09ee09ed098109ec09eb09ea09e909e809e709e609d509e5093d09e4093b09e3002809e209e109e0%N;
    0x10a140a130a120a110a100a0f0a0e0a0d0a0c0a0b0a0a0a0909fa0a080a060a070a0609fd0a050a040a030a020a0109290a0009ff09fe09fd09fc09fb09d509fa%N;
    0x1001a0a2b0a2a0a2900220a280a270a260a250a240a230a220a210a2000220a1f00220a1e0a1b0a1d0022093c0a1b0a1c0a1b0a1a0a190a180a170a1609e10a15%N;
    0x10a480a470a0408f70a460a450a440a430a420a4109f30a400a3f0a3e0a3d0a3c0a3b0a3a0a390a380a370a360a350a340a330a320a310a300a2f0a2e0a2d0a2c%N;
    0x10a610a600a5f0a5e0a5d0a5c0a5b0a5a0a590a580a570a560a550903096b0a540a5309bb09bf0a520a5108fb0a480a50096b0a4f0a4e0a4d0a4c0a4b0a4a0a49%N;
    0x10a5509350a72093109860a770a760a750a740a7309fe09330a720a710a700a6f0a6e0a3d0a250a6d0a6c0a6b0a6a0a690a680a670a660a6509d50a640a630a62%N;
    0x1096b09010a550a8c0a8b0a8a0a890a880a870a8609950a850a840a8309ca0a820a810a800a7f0a390a7e0a7d0a110a7c0a7b0a7a0a790a78098609fa002a0937%N;
    0x10a9f0a9e0a9d0a9c0a9b0a9a0a260a990a980a100a970a0e0a960a0c0a950a940a930a920a910a900a130a8f0026096b0a55096709bf0a8e0a5109610a8d0a4c%N;
    0x10ab10ab00aaf0aae0aad0aac0aab0aaa097f0aa90aa80aa700240996002409950aa60993002209860a1b0aa5002609820986091e0aa40aa30aa20aa1001e0aa0%N;
    0x10aca0ac90ac80ac709d50ac6093d0ac50ac40ac30ac20ac109860ac00abf0abe0abd0abc0abb0aba0ab70ab90ab40ab80ab70ab60ab509890ab40ab30a9a0ab2%N;
    0x10ae20ae10ae00adf0ade0add00240adc09990adb0aa60ada0a550ad90ad80ad7001e0ad600240ad500240ab70ad40ad30ad20ad10ad00acf0ace0acd0acc0acb%N;
    0x10afb0afa00180af900180af80af70af600140af50af40af30af20af10af00aef093c0aee09860aed0aec0aeb00240a1e0aea0ae90ae80ae70ae60ae50ae40ae3%N;
    0x10b130b120b110b100b0f0b0e0b0d0b0c0b0b0b0a0b090b080b070aa70b060b050b040b0300160afe00160b0200160b010b000aff00180afe00180afd00180afc%N;
    0x10b24097c0aa30b230aa10b130b220a600b210a5e0b200a650b1f0a5a0b1e0b060b1d0b040ad50b1c0ada0ab00b1b0b1a0b190b180ad90b170b160b150b140b08%N;
    0x10a77091a0b330b360b350b340a7109140b330b110b320b310b300b2f0b2e090d0a5d0b090b2d0b2c0b2b0b2a0b290b280b270a6d09860b260aa50b190a550b25%N;
    0x10b460b450b440b430b420b410028093a00260b3309370b4000260a6c0b3f092d0937092b0a7e09290b3e0a660b3d0b3c0b3b0b3a0a4d09220b390b380b37091c%N;
    0x1001c0aa00b570a9e0026099500240a120b560a9c0aa60b550b540b530a120b520b510ac80b500b4f0b4e0b4d09820b4c0b4b0a920b4a0a900b490a8f0b480b47%N;
    0x10a67097b0b620b080b610b60001c0998002609910026098f0b5f098d099109800b5e0b5d0b3f098b0b5c098a0ab609890b330b480b320b5b0b5a0b590b58096d%N;
    0x10b330b780ae90b770b760b7509750b7409990b730b720b660b710b700a550b6f0b6e0b6d0b260b6c0b6b0b6a0ad50b690b680b670b660b1a0b650b640b63097d%N;
    0x1093a0b8409d00b830b8209c909de09c70a6a0b630b810b80001e0b27002409d50aa60b7f0ad40b7e0986098e0aa5098c002409e10b7d0b7c0a6c0b7b0b7a0b79%N;
    0x10b900b8f0b8e0b8d0b8c0b8b0b8a0b8900280b8809860a74002a092f0b8709de00280b330a0a09db0b8609d90a4e09d700240991002a09d30a5509d200260b85%N;
    0x10ba60ba500200b9e0ba40ba30ba20ba10ba00b9f001e0a25001e0b9e0b9a0b9d001e0b9c0b9a0b9b0b9a0b990b980b9700240b960b950b940b7d0b930b920b91%N;
    0x100200a2500200a230baf0a21001e0bae001e0b56001e0bad0b9a0bac00240a170b7d0bab00220a950a980b4b0a970baa0a960b4900160ba90ba80ba7001e0a27%N;
    0x10ad30bc50aa40bc40aa20bc30bc20bc10bc00974001e0bbf0bbe0bbd0ace0bbc0b8e0bbb0bba0bb90bb80bb70aca0bb60bb50bb40bb30bb20bb10bb000160a2a%N;
    0x10ab70bd20aa40bd1096b0bd00bcf0a6e00220a9b0a280bce0a6a0b360bcd0bcc00200ace09820bcb0b960aca0bca0bc90b38091d00220bc80a1b0bc70ab70bc6%N;
    0x10be80a1900220be70bae0be60be50be40be30be2001e0be10be00bdf0bde0bdd0bdc0bdb0bda0bd90bd80bd70bd60bd50bd40bd300240aa40aa40a7200280b3e%N;
    0x10bfa0bf90bf80bf70bf60bf50bf40bf30bf20bf10bf00bef0bee0bed002209880bae0aa200200ae60bec0b9200200bda0a980beb0a1e0ae80bea0be9001c0a1b%N;
    0x10c0b0c0a0c090c080c070c0600220ab700240c000a980c050c040ae0001c0bde0a9b0c030c020c0100220c000a1b0ad30aa60bff0bfe0bfd001e0bfc001e0bfb%N;
    0x100120c1e00120c1d0c1c0c1b00100c1a00100c1500100c1900100c180c170c1600120c1500120c1400120c130c120c1100120c1000120c0f0c0e0c0d00120c0c%N;
    0x10c340c33002d0c320c310c300c2f0c2e002d0c230c2d0c2c002d0c2b0c2a0c290c280c270c260c250c240c230c220c21002d0c2000100b0000120c1a00120c1f%N;
    0x10c4a094b002d0c4909fd0c48002d0c470c460c4509040c440c430c420c410c400c400c3f0c370c3e0c3d0c3c0c360c3b0c3a0c390c380c370c360c2f0c35002d%N;
    0x10c5e0c5d0c5c0c5b095f0c2a0c5a0c280c590c260c580c570c390c560c550c540c530c52002c0c31002d0c510c500c4f0c4e0c4d002a095f093d09bd0c4c0c4b%N;
    0x1095f0c6909bd0c6f09990c6e09050c6d09e50c6c0b880a030a740b580c6b0c6a0c690c680c670c66002d0c590c650c400c640c630c360c620c610c600c310c5f%N;
    0x10c800c7f0c7e0c7d0c7c0c7b0c7a0c790c310c780c350c340c5c0c2d002d0c350c770c580c760c750c740c73002d0c720c24002d00280b8709d50c710c700b30%N;
    0x10c9209f00c910c90092e0c8f0c8e0b2f0c8d0c8c002d0c8b09fe0c8a002d0c890c860959002d0c4c0c880c8709bf0c860c3a0c8509010c840b820c830c820c81%N;
    0x10c9e0c350c9d0c61095d08f40c7f0c9c0c9b0c9a0c990c980c600c9709fe0a050c960a010a4c0a00002a0c95002c0a0609bf0c53096b09ce09030c940c820c93%N;
    0x10cab0caa0c920ca90c9f0ca80a4c0a4d0c810ca70ca6094b0ca50ca4002a09fe002c0c3a09bf0ca3002c0ca209e20a090ca209360a0909340ca10ca00c9f0c64%N;
    0x10cbd0cbc0cbb0cba0cb90cb800260cb70cb60cb500180b570b270cb409950cb30c6e0cb20c360c65002c0c9e002c0cb109bf0c5c0cb00caf0cae0cad0aa40cac%N;
    0x100240aea0a9b0ae40cca0ae20cc90ade09860cc800280b5c0cc70cc600260cc5096b0cc409bf0cc30cc20cc100280a8d0a8d0a7e0a760cc00a9b0cbf09d50cbe%N;
    0x10ce00acc0a1b0cdf0cde0cdd0a950cdc0cdb0c010cda0cd90cd80cd70cd60cd50a0e0cd40a0c0cd30cd20cd10cd00ccf0a0d0cce0a0b0ccd00120ba80ccc0ccb%N;
    0x100200cef09980cee0ced0bc50b760cec00240a1f0a1f0ceb0bc80cea09910ce9098f0ce8098d0bc009950cd20ce70ce60ce50ce4001a0ce30a2a0ce200220ce1%N;
    0x10ad60cfb0a270cfa0ba50bd40b9e0cf90ba30cf80ba10cf70b9f0cf600280cf509d50cac00260a0a093c0cf40ab70aee0cf30cf20c960cf10ac60cf00028097a%N;
    0x100140d0b0d0a0d09001c0bec0d080bdc001e0d020bbe0d070d060d050d040d03001c0bbf001c0d020be80d01001c0d000be80cff0be80cfe0aff0cfd00220cfc%N;
    0x10ba90ba0001a0d15001a0d140d130d1200200b900bec0d110bbf0d100d0e0d0f0bf90a20001e0d0e001c0ce0001c0d0d0a270bea0a250cd60a230d0c0a210a0c%N;
    0x10d270d2600160d250c150d24001c0c040d230bf20d220d210d200d1f0d1e0d1d0d1c0d1b0d1a0d190d180d1700200b5f09980d16001a0ba6001c0ba4001c0ba2%N;
    0x10d360d350d340d330d320d310bae0d30001a0bbe00200d2f0aa00d2e001e0d2d001e0d1e0a250d2c0b900d2b0d110b91001a0d2a00200ccc0d2a0d290aa00d28%N;
    0x100100d4900100d480d470d46000e0d45000e0d40000e0d44000e0d430d420d4100100d4000100d3f00100d3e0d3d0d3c00100d3b00100d3a0d390d3800100d37%N;
    0x10d620d610d600d5f0d5e0d5d0d5c0d5b0d5a0d590d580d570d560d550d540d530d520d510d500d4f0d4e0d4d000c0d470d4c0d32000e0d4b00100d4500100d4a%N;
    0x10d780d770d760d750abf0d740a720d730d720c660ab60a430a740d710ab30a410ac20d700d6f0d6e0d6d0d6c0d6b0d6a0b9e0d690d680d670d660d650d640d63%N;
    0x109860d8d0d8c0d8b0d8a0d890d6f0d880b900d870d860d850a9d0d840b690d830a160d820b900d810b4a0d5a0d800d7f0d7e0d7d0cdc0d7c0d7b0d7a0d790b64%N;
    0x10da00d9f0d9e0d9d0ad40d9c0d9b0d9a0ad20d990d220d980d970d960d950d940d930d920d910d900cb60d8f0a550d8e0abf0cf00ab70a44098609d00ab60b58%N;
    0x109e70db200220aea001e0a230aa60db10aa60db00daf0dae0bae0dad0bd60dac00180dab0daa0da90da80da70da60da50da40da30cb60ab60d760ab30da20da1%N;
    0x109910abd0a0a0dc40a8d0cc00a760dc30dc30a4b0a4d0a3d0adc0a440dc20a420dc10dc00dbf0dbe0dbd0dbc09770dbb0dba0db90db80db70db60db50db40db3%N;
    0x10aa40bcf00280a76002809bf00280b370c700dcb0aa40a840dca0a810b5c09770a4e0dc9091f0a7b0dc809c70dc70a79001e0aa60cef0dc60dc50bcc00240a55%N;
    0x10dd70dd60dd50dd40bb40dd3001e0ad409910ab400240b3909950bc20b330dd20dd20dd10aa40dd00b3f0ab40dcf09710ce10ab10dce0aaf0dcd0dcc00260b3f%N;
    0x10bcc0de900200de80d2a0de70b5f0de60a960de50aea0de40d2e0de30de20de10a130de00afd0ddf0b920dde0bfc0ddd0ba30ddc0ddb0dda0bbb0dd90c030dd8%N;
    0x10bbf0bd80b9e0bd60df10bd400200cb60aea0abf0b5f0d800aea0dd00ab50d7200220df00b7d0a140cc50def0dee0ded0bbf0dec0a120deb0a100dea09870d79%N;
    0x10d2a0a960a1b0e000dff0dfe001c0cca001c0baf0d0e0b8c0dfd0dfc00160dfb0c100dfa0df90da60df80df70df60df50df40df300180b9a0ce30df2001a0be0%N;
    0x10a8d0a4e002a0e0b0aa40e0a00220a980cf30e090b870dc80e080e070ab6097509950e060b630e0500220a970a250e04001a0d220ae60e030e020e0100200a97%N;
    0x10c050e130af80e120bdd0e110d960e100e0f0e0e0d920e0d0b950c02001c0bfb001a0bfa0bbf0bf8001a0bf40d2d0bf00e0c0bee0bae0bea00180a9f00260a8d%N;
    0x10e280e270aa00e260d1a0e2500160e240e230e220c0c0e210e200e1f0e1e0e1d00220b5f0aa6098d0ad80e1c0e1b0e1a0da20e190e180e170bfb0e160e150e14%N;
    0x10e370e360d000e350d2d0daa0e340da40a1e0de209950e330e330e320aea0e3109910e300d2d0e2f0e2e0e2d0e2c0e2b00220cef001c0d0e0a1b0e2a0a1b0e29%N;
    0x10e490e480e470e460e460e450d1e0e440b950e4300280a6a0a760e4209960e410b960e400cc50e3f0e3e0e3d0b9c0e3c0ae60e3b0e3a0e390a1f0e300e330e38%N;
    0x1000c0e5d0e580e5c000c0e56000c0e530e580e5b000c0e5a0e580e590e580e57000e0e560e550e54000e0e530e520e510e500e4f000e0e4e0e4d0e4c0e4b0e4a%N;
    0x10e6b0e47000a0e4d000e0e6a000c0c12000c0e69000c0e680e580e67000e0e5e000e0e5d0e660e5c000e0e650e640e63000a0e490e620e610e600e5f000c0e5e%N;
    0x10e790e780e770e760e750e740e730e720e710e700e6f0e6e00080e6600060e6b000c0e6d000e0c12000e0c0e000e0c0b000e0c090e6c0c07000a0e55000a0e6c%N;
    0x10df00d5c0a240bb80de60e890de50e880e870d540e860bb10b440e710b420e6f0d290acb0e850e840e830e820e810ac90e800e7f0e7e0bb20e7d0e7c0e7b0e7a%N;
    0x10a1e0aca0e9d0e9c0e9b0e9a0a1e0e7b0e990e980e970e960e060bb30e950e940e930e920a2b0e910aa60e900bac0e830cb60e8f0e8e0e8d0e8c0e8b0e8a0e7d%N;
    0x10ea90ea80ea70ea60cd30ea500240b5e0aa60b710cb60ea40b330ea30dc60e9b0a1f0a630b330a610d800a5f09950def0ea20ea10ea00e9f0b580e9e0d2f0ab1%N;
    0x10d010eb500220b900bbf0b8e0bf90b8a0d2c0eae0d2b0ead0b910eac0d150ae00d2a0eb40eb30eb20eb10eb00cdd0eaf0d100eae0a220ead0a200eac0eab0eaa%N;
    0x109950a910bab0a130d2a0ebd0cfc0ebc0a1e0ebb0a1d0eba0a1f0a930c000a910ad30a130a1e0eab0e990eb90eb80eb70bc00de00af50eb600200a9d0d020d97%N;
    0x10ccc0ec50de70ece0cb60ecd0ecc0ecb0e900eca0ec90ec80ace0ec70cfb0ec60ec50e840ec40ec30ebb0ec20eba0ec10ec00bb20ebf0ebe0aa00a260bfb0a96%N;
    0x10ed70aab0b1f0b070d2a0dec00200ad40baf0ed60aa60a0e0bac0a0c00200b7d0bec0ed50df00ed40ed30ed20a1e0ed10dad0ed00baa0a0d0b490a0b09980ecf%N;
    0x10bdc0d180d020ede0d070edd0d050edc0d030edb0024098f09960b7a0b5c0b7600200a980cb60eda0b5e0ed90b6e0ed80cfc0b6809820b660b7a0d790b960ebb%N;
    0x10eee0eed00200b950eec0d20001c0ee80afd0eeb0afc0eea0afa0ee9001a0ba4001a0ee80d130ee7001a0ee60d130ee50d130ee40ee30ee20ee10ee00bec0edf%N;
    0x10b9a0efb0cef0efa0df20ef90ad40a0e0cef0e8c0df20e8a0ef80a900be90a8f0cca0ef70d070ef60d2d0d970ba50eb50e030ef50ef40ef30ef20ef10ef00eef%N;
    0x10d0b0d040f0c0f0b0f0a0e200af30f090af80f080af60f070f060f050f040f030ad4098d0a550f020f0109890f000bb50bfb0eff0a1e0efe0efd0de509870efc%N;
    0x10f1c0a330f1b0b2b0f1a0f190bd20a5b0f180f110dc50f17098a0b09093d0f160f150f14098a0f130f120aa80f110a580e9e0f100b9a0a210d2a0f0f0f0e0f0d%N;
    0x109950f250f150b460ce80f24002c0f230a0a0a51002c0cab0a8d0a010a760f220f210ca60a4c0f20096b0f1f0a510f1e09910cc80f1d0b300a0109e90e0b0a5d%N;
    0x10ab70d800bcf0d720b33098a00180ba900160be80bfa0a2100280a0a002c0b860f290f280f270b090cef0bab0bae0a140ad40bab09950e990f260eb80f010bc0%N;
    0x10f380f370f360bee0f350f340f330f320f310bd70b8c0bd50b8a0bd30f300f2f0f2e0f2d0b8b0f2c0b890f2b000e0c1c0aa00d11002a0c880a0a0f2a09910bcd%N;
    0x109e10a680b330ea00eff0f420b960d640a140eba0baa0f410a250c020bad0f400a970ae80a960be90b900f300f3f0f3e0f3d0f3c0ba80f3b0f3a0bdf0b9a0f39%N;
    0x100180bbe00180f510f4d0f5000180f4f0f4d0f4e0f4d0f4c0f4b0f4a0ad00f490ba60f480d200f470ee80f460eeb0f450eea0f440ee90f430b5f0f010b5f0ced%N;
    0x10d040b9f001a0d0600180f3a00180f5a0f4d0b980ba60df1001c0f590ba40f310ba20f580ba00b8a00100d0a00180d08001a0f510f570f560f550f540f530f52%N;
    0x10d020d1a0f5d0d180a9f0f6c0f6b0f6a00180d230f690f680f670f660f650f640f630f620f610f600f5f0f5e00160eec001a0ad00d080f5d0bbe0f5c0d060f5b%N;
    0x10f750f740ef60f730bf00f720f710f700f6f0f6e0ef30f6d00080d4c001a0baf0baf0a960ab70ab50b330ce70b4b0cd000160f570a9f0be5001a0f650ba40d1c%N;
    0x10bfb0efd0bae0f820bab0bc00f810dd70bda0ddb0f800f7f0a9c0f7e0be80f7d0bfb0f7c0bf90eee0bae0f7b0be50f7a0f790f780b910cd30bf40f770eeb0f76%N;
    0x10b900f900ebd0a990ebb0dd50ba40dfd0f8f0df800160f690bde0df60f8e0df40be80bf90b9a0f8d0f8c0f8b00180df90f8a0f890f880f870f860f850f840f83%N;
    0x10ad60e020a9f0f5d0a1f0dee09950ce80ee10e0c00180bfa00160d0b0bbe0f0c00160f0a0d220f060f920f0400140d250cef0bce0a1e0f910c000b4a0ad30b49%N;
    0x10fa80fa70fa60fa50ddd0fa40fa30fa20fa10fa00f9f0f9e0dd80f9d0f9c0f9b0f9a0f990f980f9700040f960f960f950f950f940f940f9300260cf30c960e08%N;
    0x10fbc0fbb0fba0fb90fb80fb70aa20fb60dc60fb50ad30d67098d0fb40ad10d650da00fb30fb20fb10fb00faf0fae0fad0e160fac0e130fab0ae50d950faa0fa9%N;
    0x10efd0fd00fcf0fce0d1d0fcd0fcc0fcb0f7e0ec30fca0fc90cb60e810fc80fc70aa60e850bfe0fc60fc50e7e0fc40fc30fc20fc10e030fc00e010fbf0fbe0fbd%N;
    0x10cb60fde0aa20fdd0ad40d680aa60b6e0ad3098c0aa60fdc0fdb0fda0fd90fd80fb20fd70d020fd60e260fd50c040fd40ec70fd30b940fd20d020fd10a220fa3%N;
    0x10df20ff30baf0ff20e040ff10e040ff00d210fef0bdf0fee0fed0fec0feb0fea0fe90fe80ce30fe70fe60fe50f590fe40fe30fe20fe10fe00f470fdf0a1b0984%N;
    0x10def0d5410030d5210020d5010010d4e001a0ba20d2a10000d2a0fff0ffe0ffd0ce30ffc0fe10ffb0ffa0ff90af10ff80ff70ff60fb80ad10e1b0ff50d2a0ff4%N;
    0x10be1100e0a950ec50ed30ec4100d100c0a980ad80cef100b0aea100a0adc100910090dc90b5f0d6810080d6610070d6210060d6010050d5e0bc60d5810040d56%N;
    0x110150d930a271014101310120ebc0ac80cef0f010ab70a740b3910110cef0d860ea40a670ab60d7e0b1c0d7b10100d7800240b720a98100f0b3309770d800975%N;
    0x10afe0d2700160f8f0bbe0fe30ee80fe110180f470bae0d9b1014101700200bae0a980ad20a1e10160cef0e310a1f0f150f150e970a1f0ad20dc50b460be10acc%N;
    0x11028102710261025102410230bfa1022102110200bf8101f0f08101e0fef101d101c101b0fec101a0ce30df10cb60dee0a280aad0b900c0310190dd700140d13%N;
    0x10b9e0f790b901039103910380bae0e15100e103710360e0f00180d060b9a10350b9a1034103310320a9f10310f611030102f102e102d102c102b102a0fc81029%N;
    0x110410d5e10400d4e0f590e340b3310090ce10e2e0b960e2c0ee6103f0bde0e23103e0e1e0a250c051039103d103c0cd00f4f103b001a0a9f0d220ffa103a0ff7%N;
    0x1104d104c0e0b0a66104b0db6092b0db40c8d104a09d50cc8104810440f150e36099110490ab40a421048104710461045104410430e300d660a150d6210420d60%N;
    0x109910bd209860f150a9b10150b7d10130ceb100d00280dca10520dc710511050002a0c9f0a760a4c0c9f0c860a4c0a04096b104f09bf104e0f2a0c7d0b3e0dba%N;
    0x100021057105710561056105510551054105410530cc50dce0d1e0e3a0a5509790ad00f8e%N]);
  (14, [0x110771076107510741073107210711070106f106e106d106c106b106a1069106810671066106510641063106210611060105f105e105d105c105b105a10591058%N;
    0x1109510941093109210911090108f108e108d108c108b108a1089108810871086108510841083108210811080107a107f107e107d107c107b107a1079105b1078%N;
    0x1109510af10ae10ad107710ac10ab10aa10a910a810a710a6109b10a5109910a410a310a210a110a0109f109e109d109c109b109a1099106c109810971096105c%N;
    0x1002410ca10ca10c9109510c810c710c610c510c410c310c210b710c110c010bf109510be10bd10bc10bb10ba10b910b810b710b610b510b410b310b210b110b0%N;
    0x1109510e210e110df107710e010df10de10ae10dd10dc10d910db10da10d910d810d710a210d610d510d410d310d210d110d010cf10ce105d10cd10cc10cb105c%N;
    0x1110010ff10fe10fd10c510fc10fb10fa10f910f810f710f610f510f410f310f210f110f010ef10ee10ed10ec10eb10ea10e910e8108310e710e610e510e410e3%N;
    0x11116111511141113002410c510c5111210ca11081108111110c51110110f110e1108110d110c110b10c510ed110a110911081107110611051104110311021101%N;
    0x1112f112e112d112c112b112a11291128001e1127112711260026112511251124111d11231122112100261120111f111e111d111c111b111a1095111911181117%N;
    0x111491148114711461145114411431142109511411140113f113e113d113c1136113b113a11391138113711361135107010941134108c11331132113110881130%N;
    0x1115f10e510fc115e115d10f2115c115b10e7115a10c51159115811571152115610c5115511541153115211511150114f10ca114e114d1148114c114b114a1144%N;
    0x111751174111d1173117211711170116f116e116d0024116c10f9116b109510ed116a116910c511681167113a116611651164116310ca116210f8116110941160%N;
    0x110c4118c118b118a118910b210c91188118711861185118411831182002411811180117f0026117e117e117d117c117b117a1179002011781178117710ca1176%N;
    0x1001e119f119e1173119d119c10c3119b1127119a11991198119711960024109510c51194109511951194119310ca10bd117b119211911190118f118e10ca118d%N;
    0x1001e111f112511ae1127111b111c11ad001e11ac112511ab11271122112311aa112711a9112411a8112611a711a611a50026111d11a411a3119e11a211a111a0%N;
    0x111c211c111c011bf001811b3001c11be001811bd11bc11bb001c11ba001811b911b811b7001811b611b511b411b311b211b111b000261095001e111d111d11af%N;
    0x111e111e011df11de11dd11dc112011db11da11d911d811d711d611d511d411d311d211d111d011cf11ce11cd11cc11cb11ca11c911c811c711c611c511c411c3%N;
    0x111fa11f911f811f711f611f50024111d11f4115511f3115711f2115111f111f011ef11ee11ed11ec11eb11ea119e11e911e811e711e611e511e111e411e311e2%N;
    0x11212121112041210120f11d7117c120e120d120c120b120a12091208002212071207120611811203120511731204120312021201120011ff11fe11fd11fc11fb%N;
    0x1119d122e122d122c122b122a122912281227122612251224119e1223122212211220121f121e121d121c121b121a121912181217121612150020121400261213%N;
    0x10024119d124312420024122b12411240123f123e123d123c0024123b123a12391238116b12371236119e123510ef12341233113211e11232002212311230122f%N;
    0x1125c125b001c125a125a1259002212581258125712561255125412530024125212511250124f124e124d124c124b124a1249124812471246124512440028123b%N;
    0x11276127512741273127212711270126f126e126d126c126b126a1269001a12680020126712661265002412640020126312621261002412601180125f125e125d%N;
    0x10026128a115812890024117e1288128711f3128612851284001e12721283128212811280127f1173127e1148127d127c127b114400221272127a127912781277%N;
    0x11180129f001e1292129e129d129c129b129a12990022129200221298129812971296111c1295129411ba1293129212911290128f128e128d128c128b0028117e%N;
    0x112a912b112b0129d12af12ae00221252002212a812ad12ac12a9124e12ab12aa001c11b612a9125512a812a7112212a611b612a512a412a312a212a1002412a0%N;
    0x1001612c212c112c0001612bf001612be12bd12bc001612bb12ba12b912b812b712b612b5002812b400221263002012641180125d00221267001e12a812b312b2%N;
    0x1002d12d7002d12d612d512d412d312d212d1002d12d012cf12ce12cd12cc002d12cb002d001612ca001612c9001612c8001212c712c612c5001612c4001612c3%N;
    0x112ed12ec002d12e0002d12eb12ea12e912e812e712e612e512e412e3107712e212e1109912e012df12de12dd10c512dc12db12d0002d12da002d12cc12d912d8%N;
    0x112ee12fd002d12fc12ee002d002d12fb12fa002d002d12f912ea12f812f712f612f512f412f312f2107712f112e112f012ce12d3002d110a002d12ef12ee1077%N;
    0x112de130b002a130a002a109510c5130912ea13081307130600281230128a130510c5124013041303109512e9130213011077130012ff12fe002812ea12ea10ae%N;
    0x1131e131d002d131c131b131a10c51319131811e1131713161315131412ee12f5131312d012ea12f7002d1312002d13111310130f002d12d210ae130e130d130c%N;
    0x1123011950028132c132c133012301302132f132e0028132d132c132b1230132a1285132910f913281327132610bb1325132413231322131d002d13211320131f%N;
    0x1133b133a002612ea002d133912ee1338133712fb002d1336111d12e9111012e51077133512ec10d91334133313321331002612601204125d002810f900201230%N;
    0x1134c134b12ea131b134a134900221095123013481095134713461316109513451345134412e9134313421341002d1340133f1140002d133e002d113c133d133c%N;
    0x1135c135b135a1300121413591358127b10fc13571356135500281354116c1353001c1352111d1351123010c81350134f002810c5002a002d002d134e002a134d%N;
    0x100221367001a12661267129a001a129e125813661268136512b1136410f113631362118b11ce1361002a10c512ea10770020136010c5128510c5135f135e135d%N;
    0x111ac11231378137713761375137413731372137112001370136f136e136d136c136b136a0016136900141369136912c5002212b400221180001a126212631368%N;
    0x113871386117c13821204129b10c31385138410b40024138312b3119c00221378125e1382138110bc12041380137f137e137d137c137b10b40020137a137a1379%N;
    0x1139e139d139c139b139a1399139813971396139513941393139213911390138f138e138d00241230135c138c1095138b138a1389002613780024126713881380%N;
    0x1125e13b113b013af13ae12a7001e13ad13ac129700221398111f13ab129c13aa13a913a8001a13a713a713a6002013a513a513a413a313a213a113a00022139f%N;
    0x113c813c7001a13c613c613c513c413c313c213c113c013bf13be13bd002213bc13bc13bb001e13ba002013b913b813b7002013b613b513b40022119f13b313b2%N;
    0x113d613d50022111d136713d4002613d2001e13d3125e13ce002213d2111f13d1001c13c413d0125713cf13ce13cd13cc002013c4002013cb13cb13b413ca13c9%N;
    0x113ec13eb001413ea001413e9001413e8001013e713e613e5001413e4001413e3001413e213e113e0001413df001413de13dd13dc001413db13da13d913d813d7%N;
    0x11155140611d814051404140311da14021401140013ff13fe13fd13fc13fb13fa114813f913f813f713f613f513f413f313f213f113f013ef13ee13ed001013ec%N;
    0x1122b141d11811220141c141b1230141a14191418141714161415141412311413122a141214111410140f1217140e140d140c140b140a14091408140711ac1353%N;
    0x1123b1242119d142a1242142913d0120211a21427120214281427142613d014251173142314251424142311f7142214211198141f14211420141f141e0022117e%N;
    0x11438143700221436001c143512521434001c125112581433142f124d124e1432001c125612581431142f125412551430142f12901257142e142d142c12a3142b%N;
    0x11360128211e6144911df1144144814471446128411f414451444134411f2134414431442111d144111f01440114c143f143e143d114d143c143b143a114a1439%N;
    0x1145814570028145614551168145412371453134400221205122b1452118110e91451109012051450135b144f11fc144e144d144c0024144b0026138711f3144a%N;
    0x1002412b411a414630020118014621460118014611460145f0020119d1213145d119d145e145d145c12141175145b145a117513f8145a1459002812a000241238%N;
    0x1147814771476147514741473147214711470146f13b9146e11a9146d146c146b146a14691468146714661465001412c7002013bc00241464001a11b6002611a4%N;
    0x1001e13b913cf148714861485002614840024143612881483002210ca11f314821180148112391480147f1123129e147e147d147c12a9147b147a147912af1185%N;
    0x10020139f00201493149814971494139b14961495001a1490149413a2149313b7149214911490148f148e148d148c148b001e148a13b31489001c148812b013a4%N;
    0x114a214a1145014a010ca147b124b147e149f10c6149e1477002613bc002013ad001e1207111f13aa00201272001c1493149d149c14941291149b1257149a1499%N;
    0x113b313b1001e14af126614ae14ad13c314ac14ab11ac14aa001e14a9002a128a002c14a8002a1390115814a7002414a414a614a5002214a4138810c4136014a3%N;
    0x1111c14bb137614bc14bb14ba12b014b9112314b714b914b814b7136c14b614b511a614b314b514b414b314b2001e13c4001c13a5128314b1002214b0001e13b6%N;
    0x113a514c814c4139a139b14c7001a13a313a514c614c413a113a214c514c413c213a414c314c214c1148d14c0002014bf1120142a14bf14be142a14bd12b01376%N;
    0x1001c128312a0117b111f14d314d214d1001c12a8126712b214bf14d014cf114b135214ce117614cd11a9118814cc1186002014cb001a14ca139f14c9001a139e%N;
    0x1138314cf14cf14d712b011a9117614cc001e13b3001613b513b614d6001c1178001613b813b91486001612b013ba14d51369148e13c314d4001c13d314a81157%N;
    0x1111d14df14de14dd001413e7001e1464001a13ac13ad14dc001a13ae127213cd001a13d013a514db14c412a4129114da12b414d90020111f12a014d214d214d8%N;
    0x114ea14e914e814e614e714e614e614e5001e125e001e10ca00161127112714e4111d14e3002810950026130a002614e214a614e110c5138b001c10ca111d14e0%N;
    0x1000e14ef14ff14fe000e14fd14ea14fc14fb14fa14f914e6001214f814f714f6001214f514f414f314f214f114f014e6001214ef14ed14ee14ed14ec14eb14e6%N;
    0x10012150f0012150e0012150d000e150c150b150a000e1509001214fd000e15081508150700121503000e1506150514fa00121504000e15031502150100121500%N;
    0x115291528152715261525152415231522152115201199151f151e151d151c151b151a15191518151715161515126a1514151315120012150c000e1511000a1510%N;
    0x1111f154215411540147f153f153e153d153c153b153a1539127f153815371536127b153515341533127b1532153115301459152f1231152e152d152c152b152a%N;
    0x1155912b11558155715561555149215541374155315521551129c1550154f154e128e1499154d154c1374154b154a15491548154715461545001e123115441543%N;
    0x115711570156f156e156d156c156b156a12831569149d1568156715660020155913b31565129c156415631562125e15611560155f155e155d155c155b1352155a%N;
    0x1158d158c127f158b158a158915881587127b158610ca158515841583158215811580157f157e157d157c157b157a1579127f1578157715761575157415731572%N;
    0x1159d159c159b159a129e15991598159715961595159415930024158f00201584159214be0020158011f1159111ac11ab159014a00020158f117c158e127a141d%N;
    0x115b315b215b115b015af15ae15ad15ac15ab15aa149215a915a815a7001c13b9001c13b6002015a613cf13b113ba15a515a415a315a215a1002015a0159f159e%N;
    0x10020144b159215bf111f144a15be15bd00181352127f155513d01124127d15bc13ae15bb15ba15b913cd142415b8155b126215b715b615b5144b126115b413a8%N;
    0x115cc15cb001c137a001a14af0012136911b513a4001e15a0143515ca14ad159c15c915c814ad15a314af15c7125415c615c515c415c315c215c115c000221387%N;
    0x114e215dd15da15dc123015db15da15d915d815d715d615d511f3154211f1153f11ed15d415d31539119e153811e615d215d1153515d015cf15ce153211df15cd%N;
    0x1118015eb11ac15ea15e915e8002614a400241559111d15641230156115e715e615e5155b002a14480028138e15e415e30026123015e215e114a615e015df15de%N;
    0x10028116c132d1141123a14a214e2110415da15ef0024158400241580123f11ab1238141d119e158b1233114b15ee1586120515ed00201398124b15ec00221383%N;
    0x1123f15f71205145e14a215f615f515bd12831124149d15bb001c15f4001c15f3001e1252143515f2002415a610ca13b1002a11a4002815f115f014a7002a1354%N;
    0x113c0160616051604128e160316021601160015ff15fe15fd001215fc15fc150a001e1267155615fb002413d210ca13ce002c138e15fa15f90022112514e215f8%N;
    0x1124b16171616120c001e1488125e1611129c14871172161516141613161211f913cf161116101201160f160e160d160c160b11f91268160a1292160916081607%N;
    0x1162c11b4162b162a16291628001e1627162616251624162316221621119f1620161f161e161d161c161b161a0024121311f3161900221260002014a412121618%N;
    0x1001c11b9001c11bd001e163b139e163a13cf163916381637001a13d3163615c7001a1635163416331251163216311630162f162e0014162d162d13e5001c162c%N;
    0x1002213ad001a164b13cf16481251164a00181643149b15a51649164816471646001c164315f311bb16451644164311b2164216411640163f163e163d001a163c%N;
    0x1000c16510022117800201650002012521498164f001e1635129c163000281436002614bf130a164e00281213109516171205164d137d164c000a1508150714e6%N;
    0x113b31666158e16650016126812af166414ad12551663126f14ac16621661126b13ac1660165f165e165d165c165b165a16591658165716561655165416531652%N;
    0x113ae16740010162d166c1673167215a516711670001c162714ca166f166c1623166e166d166c162a15f411b713a1166b11b1166a16691668001e1298111f1667%N;
    0x1167f11b2167e167d001a167c11f3118b1360167b120411731283167a10c812801679167812141271167716761675126b001c1635001a14a912511630001815f4%N;
    0x1001a13b913a31686121416481354145713601685001e121416841665001a16430018162c13d01683001e1682001a11bd139e1639001a11b9001a168113b81680%N;
    0x116911690168f168e0008168d00081651168d168c1651168c168c168b168b168a002215a6002c135c002a16890026123f130a168812331280001a13ba129e1687%N;
    0x114da16a816a716a61231117d154316a5152b16a416a31273152d16a216a116a0169f169e169d169c152e169b1526169a16991698169716961695169416931692%N;
    0x116c216c116c016bf135216be157f16bd16bc16bb16ba156c16b916b816b716b616b516b416b316b2127f13c916b116b016af16ae16ad16ac136516ab16aa16a9%N;
    0x116d41547155a16d316d216d116d016cf16a916a6148a163316ce16cd1488167316cc16cb16ca16c9001c144b158016c81559157516c716c610ca16c516c416c3%N;
    0x115a516dd12c516dc15c416db001614901369148f001c1464158f14be158412ac14be16da1352154f13c916d916d816d716b016ac135216d6155516d5126513cc%N;
    0x1001013e2001013de001013db13ec13d7001e1264001616e315a016e20016159f13ba16e11369159b159c16e0001615a413ba16df136915a215a316de136915c3%N;
    0x1001e144b148416f3111f16f216f115bd1544141a16f013011541130116ef1208123116ee153f16ed161416ec16eb16ea1527140d16e916e816e716e616e516e4%N;
    0x116fb158d17011301001c1556158017001559121c111916ff1556167915f716fe137416fd147816fc16fb16fa16f916f8127f16f7127d11ff16f616f5153116f4%N;
    0x113d2170e1387170d170c170b001c158414a4170a158415ed170a1709135215ad1708170717061705170416f4002412630020127a11201703002411a414481702%N;
    0x11283171b171a1719001a1718139e171700181716164917151714171313b31712001611b314ad127114ac1711001c14b0001e17100020146413bc170f001c13b3%N;
    0x112a8149712ac172812681608124e17261608172717261725126817241255172217241723172215ff160a172112a3171f17211720171f171e1256171d1360171c%N;
    0x1001417311627173000141626162c172f162d16221623172e0014162b162c172d162d1629162a172c162d164211b4172b13e5172a166a1729001a12a8125212ac%N;
    0x115fc11b111b217380018164b12b41542001813d0126311a21251173717361735001614af13b914ae12a8173412b2161311b3142212b11733129014211732141f%N;
    0x1001e14b01464173e001a1251126317361736173d12b2173c1268129012b11732000c1508001211bc11bd173b0018173a001211b811b91714001211b5163c1739%N;
    0x1002414620024118011f317441213161715591743129e11751742145a001a165000141634163517410014163613d316470014149b162c1740162d15c51673173f%N;
    0x1170117511119114b11f3170c15f51750127d17041448174f16f0174e1541174d174c174b153f174a161417491748174716e51746001c124f0012166c16431745%N;
    0x1139015f9002a1456175f175e15e4175e175d175c14e2175b175a175911f11450175817571756175517541753001015fc002010ca12301752170c1750170a15e6%N;
    0x113831766129217651258176415641763002a132d15fa175e002410f11762111200261362135c14a7117c108514a21761002a145814e21210117c159115d81760%N;
    0x1001e13ca001e1556001c129e001414ad1488176a002411f3121317691559174211f3146012b2164c0020119f12b01768002417100026168900221120123b1767%N;
    0x100021770000617701770176f176f176e176e176d176d176c001816310028135c0026122b0020137800201283124b176b%N]);
  (13, [0x11790178f178e178d178c178b178a1789178817871786178517841783178217811780177f177e177d177c177b177a177917781777177617751774177317721771%N;
    0x117b017af17ae17ad17ac17ab17aa17a917a817a717a617a517a417a317a217a117a0179f179e179d179c179b179a179917981797179617951794179317921791%N;
    0x117b017ce179017cd17cc17cb17ca17c917c817c717c617c517c417c317c217c117c017bf17be17bd17bc17bb17ba17b917b817b717b617b517b417b317b217b1%N;
    0x1001e17ec17ec17eb17ea17e917e817e717e617e517e417e317e217e117e017df17de17dd17dc17db17da17d917d817d717d617d517d417d317d217d117d017cf%N;
    0x117b0180b180a180918081807180618051804180318021801180017ff17fe17fd17fc17fb17fa17f917f817f717f617f517f417f317f217f117f017ef17ee17ed%N;
    0x1182b182a1829182818271826182518241823182218211820181f181e181d181c181b181a1819181818171816181518141813181218111810180f180e180d180c%N;
    0x1184618450020184417b0184318401842182818411840183f183e183d183c183b1820183a1839183818371836183518341833183218311830182f182e182d182c%N;
    0x1186218611860185f0018185e001c185d185c185b001c185a18591858185718561855185400261853185218511850184f184e184d184c184b184a184918481847%N;
    0x118811880187f187e187d187c187b187a1879187818771876187518741873187218711870186f186e186d186c186b186a18031869186818671866186518641863%N;
    0x1189e189d189c189b189a18991898189718961895189418930020189218911890188f188e188d188c188b188a18891888188718841886181e1885188418831882%N;
    0x118bd18bc18bb18ba18b918b818b718b618b518b418b318b2002218b118b018af18ae18ad18ac18ab18aa18a918a818a718a618a518a418a318a218a118a0189f%N;
    0x1182818d018d218d118d018cf18ce18cd182018cb18cd18cc18cb18ca001a18c9002218bd18c818c7002418c618c518c418c318c218c118c0001c18bf18bf18be%N;
    0x118ed18ec18eb18b818ea18e918e818e7185a18e618e518e418e318e2002218e118e018df18de18dd18dc18db18da183f18d918d818d718d618d518d418d318d2%N;
    0x1001c1903190219011857190018ff18fe001c18fd18fc18fb18f818fa18b818f918f818f718f618f518f418f318e418f2002218c6002218ea18f118f018ef18ee%N;
    0x1191b191a191919180016191700161916001619151914191300161912001619111910190f0016190e190d190c190b190a1909190800221907001c190619051904%N;
    0x119361935191b1934184419311933193219311930192f192e192d192c192b192a1929192819271926192519241923192219211920002d191f191e191d191c002d%N;
    0x1195419531952193519511950194f17ce194e194d194c194b194a1949194819471946194519441943194219411940193f193e193d193c193b193a193919381937%N;
    0x11969196819671966196519640022194e194e192d194a196319621961194e1960195f195e195d195c195b195a19421931195919581957193d19561920193a1955%N;
    0x1197e192f197d197c197b193b197a1929197919271978197719761975190318c7190618c4197418c2197318c00028197219711970196f196e196d196c196b196a%N;
    0x1002a19941993199219911990198f198e198d198c198b198a198919881987198619851983194e19841983198218a21790198119801790178c1980178a197f1931%N;
    0x1199719a70028194e19a619a519a419a319a219a11971194619a0199f199e199d199c199b0026184400241844199a1999001c1998187d199717b0199719961995%N;
    0x119b919b8001619b719b619b5002219b4002419b319b219b1002419b019af19ae19ad19ac19ab19aa0024194a001c1844184419a9001c17b0184419a819981997%N;
    0x119d119c518eb19d019cf19c719ce19cd180219cc002019c219cb19ca19c917e519c819c719c619c519c419c319c219c119c017e719bf19be19bd19bc19bb19ba%N;
    0x119e919e8001a19e719e719e619e519e419e319e219e119e019df19de19dd19dc19db19da199419d9002217b0185319d819d719d619d519d419d317e519d219ca%N;
    0x11a011a0019ff19fe19fd19fc19fb19fa19f919f8001c19f719f619f5001e19c219f419f319f219f119f019ef002019e518da19ee0022188919ed19ec19eb19ea%N;
    0x11a111a10001e18921a0f1a0e001c1a031a0d1a091a041a071a0c19ee1a0b1a050020188900201a031a0a1a091a081a071a061a05001a19ff1a0419e01a031a02%N;
    0x11a291a281a271a261a251a241a231a2200101a211a211a2000141a1f00141a1e00141a1d1a1c1a1b00141a1a00141a191a181a1700141a161a151a141a131a12%N;
    0x11a491a481a471a461a451a441a431a421a411a401a3f1a3e1a3d1a3c1a3b1a3a1a391a381a371a361a351a341a331a321a311a301a2f1a2e1a2d1a2c1a2b1a2a%N;
    0x11a671a661a651a641a631a621a611a6000241a5f1a5e1a5d1a5c1a5b1a5a1a591a581a571a561a551a541a531a521a5119b41a501a4f1a4e1a4d1a4c1a4b1a4a%N;
    0x11a7b1a7a1a791a781a771a761a751a74001e1a731a721a7118e118dd18df194518d3183f1a701a6f183f18d618d81a6e18de1a6d18dc1a6c1a6b1a6a1a691a68%N;
    0x100241a911a901a8f1a8e1a8d1a8c1a8b1a8a1a891a881a871a861a851a841a831a8218f018eb18ee19d218c719ce18ec002418de1a811a801a7f1a7e1a7d1a7c%N;
    0x11aa11aa019f61a9f17e51a9d1a9f1a9e1a9d1a9c1a9b1a991a9a1a971a991a981a971a961a95191300201a94001e1a9318c6190418fc19011a92190018ee18fe%N;
    0x11abb1aba1ab91ab81ab71ab619fc1ab5001e1ab419061ab31ab21ab11ab019f51aaf1aae001c1aad1aac1aab1aaa1aa91aa81aa719981aa61aa51aa41aa31aa2%N;
    0x11aab1acf19981ace1acd1acc1aa61aa21aa41acb00201aca00161ac91ac81ac700161ac61ac51ac419b71ac31ac21ac1001a1ac01abf1abe1abb1abd19e01abc%N;
    0x100241a72001e19e500201abf1ad31adb001c1ada18d319ee00241ad900241ad81ad71ad6001c1ad518ae1ad41ad31ad21ad11ad0001c18ea18c618f01aad1aa9%N;
    0x11aef1aee1aed1aec1aeb1aea1ae91ae81ae71ae6002017e6001e1ad500161ae51ae41ae3001c1ae200161ae119c21ae000161ab01adf1ade19b71add1ab11adc%N;
    0x11b0e1b0d1b0c1b0b1b0a1b091b081b071b061b0500221b041b031b021b011b001aff1afe1afd1afc1afb1afa1af91af81af71af61af51af41af31af21af11af0%N;
    0x11af51b201b0a1b1f1b1e1b1d00201b1c1b1b1b1a001e1b191b181b171b161b151b141b1318891ac700161b121abf1ac41a071ac100221a901a911b111b101b0f%N;
    0x118531b331b321b311b301b2f1b2e1a1b001e1b2d00221b231b2c1b2b1b2a1b291b281b271b261b25001a1ac9001a1ac61abb1ac319f91b241b231b221b0e1b21%N;
    0x11b481b471b461b451b441b431b421b411b401b3f1b3e1b3d001e1b3c001e1b3b1b3a1b39002019740016189218921b3800261b3700241b361b351b34002219d7%N;
    0x1000e1b591b591b58000e1b4a1b571b52000e1b511b441b4f1b561b4d1b551b4b00121b541b531b5200121b511b501b4f1b4e1b4d1b4c1b4b00121b4a1b481b49%N;
    0x11b6f1b6e1b6d1b6c1b6b1b6a1b691b681b671b661b651b64000e1b5e1b631b5c000e1b62000a1b6100121b6000121b5f00121b5e1b5d1b5c000e1b5b1b5a1b4d%N;
    0x11b8e1b8d1b8c1b8b1b8a1b891b881b871b861b851b841b831b821b811b801b7f1b7e1b7d1b7c1b7b1b7a18991b791b781b771b761b751b741b731b721b711b70%N;
    0x11baa1ba91ba81ba71ba61ba51ba41ba31ba21ba11ba01b9f1b9e1b9d1b991b9c1ad31b9b1b951b9a1b991b981b971b961b951b941b931b9219981b911b901b8f%N;
    0x119b719b519f71bc51bc41bc31bc21bc11bc01bbf1bbe1bbd1bbc1bbb001c1bba1bb91bb81bb71bb61bb51bb41bb31bb21bb11bb01baf1bae1bad1bac19981bab%N;
    0x11bda1bd91bd81bd71bd61bd519981bd41b981bd31bd21bd11bd01bcf1b911bce1bcd1bcc1bcb1bca1b8b1b83001e19f71bc919f51bc819f31bc719f11bc619ef%N;
    0x11bec1adc00161beb1adf1bea19b71be91bc11be819b71be71be61be519b51be41be31be2001619ff19b719fe001c1a731be11a711be01bdf1bde1bdd1bdc1bdb%N;
    0x11bfc1bfb18a21b811bfa1b7f1bf91b7d1bf81bf71bf618991bf51bf41bf31bf21bf11bf000101a1d00101a1900101a161a211a121bef1ae01bee1ade1bed1add%N;
    0x11c111c101c0f1c0e1c0c1b9c1c0d1b9b1c0a1b9a1c0c1b981c0b1b961c0a1b941c091c0800221c071c061c051c041c031c021c01187d18a91c001bff1bfe1bfd%N;
    0x11c231c2200221c211c201c1f187d1c1e1c1d1c1c1c1b1bb81c1a1bb61c191bb41bba1bb21c181bb01c171bae1c161c15002018bd002218fc1c111c141c131c12%N;
    0x11c321c311aaa1c301c2f1c2e1a731bdf1a711c2d19981bdb1c2c1bd91c2b1bd71b9a1c08001c1c2a001c1c291c281c271c2619f11c2519ef00241c240024194f%N;
    0x11c451c4418c91c431c421c411c401c3f1c3e1c3d1c3c1c3b00121c3a00101c3a1c3a1c39001e1adf1c381c371c361a090016185e1c351a0500261c341c061c33%N;
    0x11c571c5600201c1b1c551c54001e18891c5318281c521c511c501c4f19f618c719ce1c461c4e18881c4d1c471c4c1c4b1c4a1c4918ef18b81c481c4718ed1c46%N;
    0x11c6f185b1c6e1c6d1c6c1c6b001c1c611c6a1c69001e1ada1c681c6718401c661c651c6400141c631c631c621c611c601c5f1c5e1c5d1c5c1c5b1c5a1c591c58%N;
    0x11c801c7d00101c631c781c7b1c7f1c691c7e1c7919ed1c7d1c7c1c7b1c7a1c791c781c5c1c291c7719df1c761c751c741c731c7200181c711c701858001a185d%N;
    0x100261c8900221c8818ae1c871c861c54197418281ad51c511c85188c00241c1b19d71c541c841c4f1c831c49000a1b591c821b581b581c81001a1adf00181c29%N;
    0x11c981c971c961c951c431c9418e41c921c941c931c921c91000c1c9000201c8f19031c3700201c8e1c8d1c271bb31c8c1a0c1c691c8b1c6719f21c661c8a1c64%N;
    0x11c631ca91c5c1ca81c631ca71ca61ca51c621ca41c741ca3001a18ea190518f01ca21ca11ca01c9f1c9e18f718ff1c9d1c9c1c9b1c9a1c9918c91c9818b81c96%N;
    0x100161ab419c21ab318ea1ca118f01cb8185e1cb718ee1cb618f71c9b1c9d1cb500141cb41cb31cb200141b121cb11cb01caf1cae1cad1cac00141cab1c2a1caa%N;
    0x100121cc91cc81cc700181cc600121cc5185d1cc400121cc31cc21cc11c3a1cc018561cbf00181cbe00201a7218e01cbd00181ac61bb71cbc1c381cbb1cba1cb9%N;
    0x11c2a1cb01c631cae1c7b1cac001a1cc21cd01ccf1ac91c7d1cce1c790020190718e01ccd001a19031bb71ccc1ccb1cbb18f01cca18c918f718ee1c9d000c1b59%N;
    0x11cda1cd9001c1cd81c611cc718c81c37002a1cd700241cd600201c861cd51cd41ad919a81c1a1cbc19031cbb1ccc1cd3001e1bba00141ab21cd21cd11ada1cb2%N;
    0x11cee1ced1cec1ceb1cea1ce91ce81ce71ce61ce51ce41ce31ce21ce11ce01cdf1cde1cdc00081cde00081c901cde1cdb1cdd1cdb1cdc1cda1c901cdb1cdb1cda%N;
    0x11d061d051d041d031d021d011d001cff1cfe1cfd1cfc1cfb1cfa1cf91cf81cf719981cf61b981cf51bd41cf41bd31cf31b911cf21bcd1cf11bce1cf01bcc1cef%N;
    0x11d1d1abd19b71aba1d1c1ab61d1b1d1a1d191d181d171d161d151d141d131d121d111d101d0f1d0e1d0d1d0c1c4e1bc11ab41d0b18b71d0a1d091be31d081d07%N;
    0x11d361d351d341d331d321d311d301a171d2f1a141d2e1a121d2d1a1000201d2c1d2b1d2a1d291d281d271d261d251d241d231d221d211d201d1f1d1e00161ac0%N;
    0x11d4e1d4d1d4c1d4b1d4a1d491d481d4700181ac91a731d461a711d4519981d441c2c1d431bdb1d421bd91d411d401d3f1d3e1d3d1d3c1d3b1d3a1d391d381d37%N;
    0x11d1d1ac3002019f91d631d621d611d601d5f1d5e1d5d1d5c1d5b1d5a1d591d581d571d561d551ab31c4e1ab11c4c1aae00201be01d541d531d521d511d501d4f%N;
    0x118da1cbb1d701cb918ee1d6f001a1d6e1ae11d6d1d6c18561cc318581d6b1d6a001818ea1ccb1ca11d691c9f1d6818f71d671c9b1d661c99001c1d6500201d64%N;
    0x11d8a1d891d881d871d861d851d841d831d821d811d801d7f1d7e1d7d1d7c1d7b1d7a1d791d781d771d761d751d741d73001a1c6118da1d72001819031bb71d71%N;
    0x1001a1da51da41da31da21da11da01d9f00101d9e001e1d6319f91d9d1d9c1d9b1d9a1d991d981d971d961d951d941d931d921d911d901d8f1d8e1d8d1d8c1d8b%N;
    0x11dbb1dba001a1db9001e1a5c1db81db71db61db51db41db31db21db11db01daf1dae1dad1d9a1dac1d821b0b1d961dab1daa1da91da81b58001c1b011da71da6%N;
    0x11d3c1dca1dc91dc81d381dc71dc61dc51d321dc4001c1dc3001c1a58001c1b281dc21dc119f71cd100221aac00221dc01dbf1dbe001e1c5219b01dbd1d9c1dbc%N;
    0x11dd71dd61dd51c3900201dd4002017b01d681ac300241c04187d1dd31d5f1dd21d5b1dd11d501dd01d4c1dcf001c1c361a721dce1a711dcd1c2c1dcc1a411dcb%N;
    0x11dec1deb0022187d1dea1de91de81de71de61de500241de41c341c2217ea1de31ad51de21c311de11c061de01ddf1dde1ddd1ddc1a0f1bfe1ddb1dda1dd91dd8%N;
    0x100221c861df31cd4001a18921c1a1d71001c189200161ab200201df2002219b31a5f1df100201c111b041df01d9c1def1dee1ded1ad51adb00281c06002a1ddf%N;
    0x1001e1e00001e1dff001e1dfe1dfd1dfc002218aa00241dfb19b01dfa19ad1df900121ab21dbf1df81d961df7001a1df600181ab000101d6c1c711df500221df4%N;
    0x100021e0c00021e0b00061e0b1e0c1e0a1e0b1e0a1e0a1e091e091e081e081e0700181e0600261e0500241e04001e1e031e021e01%N]);
  (12, [0x11e2c1e2b1e2a1e291e281e271e261e251e241e231e221e211e201e1f1e1e1e1d1e1c1e1b1e1a1e191e181e171e161e151e141e131e121e111e101e0f1e0e1e0d%N;
    0x11e4c1e4b1e4a1e491e481e471e461e451e441e431e421e411e401e3f1e3e1e3d1e3c1e3b1e3a1e391e381e371e361e351e341e331e321e311e301e2f1e2e1e2d%N;
    0x11e4c1e6b1e6a1e691e681e671e661e651e641e631e621e611e601e5f1e5e1e5d1e5c1e5b1e5a1e591e581e571e561e551e541e531e521e511e501e4f1e4e1e4d%N;
    0x100181e8a1e891e881e871e861e851e841e831e821e811e801e7f1e7e1e7d1e7c1e7b1e7a1e791e781e771e761e751e741e731e721e711e701e6f1e6e1e6d1e6c%N;
    0x11ea61e6b1ea51ea31e6b1ea41ea31ea21ea11ea01e9f1e9c1e9e1e9d1e9c1e9b1e9a1e991e981e971e961e951e941e931e921e911e901e8f1e8e1e8d1e8c1e8b%N;
    0x1001a1ec51ec41ec31ec21ec11ec01ebf1ebe1ebd1ebc1ebb1eba1eb91eb81eb71eb61eb51eb41eb31eb21eb11eb01eaf1eae1ead1eac1eab1eaa1ea91ea81ea7%N;
    0x1001a1ee01edf1ede1e871edd1ec31edc1e871edb1eda1ed91ed81ed71ebb1ed61ed51ed41ed31ed21ed11ed01ecf1ece1ecd1ecc1ecb1eca1ec91ec81ec71ec6%N;
    0x11efc1efb00161efa00161ef91ef81ef700161ef61ef51ef41ef31ef21ef11ef000241eef1eee1eed1eec1eeb1eea1ee91ee81ee71ee61ee51ee41ee31ee21ee1%N;
    0x11f1b1f1a1ea61f191f181f171f161f151f141f131f121f111f101f0f1f0e1f0d1f0c1f0b1f0a1f091f081f071f061f051f041f031f021f011f001eff1efe1efd%N;
    0x11f391f381f371f361ec41f351ec21f341f331f321f311f301f2f1f2e1f2d1f2c1f2b1f2a1f291f281f271f261f251f241f231f221f211f201f1f1f1e1f1d1f1c%N;
    0x11f571f561f551f54001c1f531f521f511f501f4f1f4e1f4d1f4c1f4b1f4a1f491f481f471f461f451f291f441f431f421f411f401f3f1f3e1f3d1f3c1f3b1f3a%N;
    0x11f711f6f1f701f6d1f6f1f6e1f6d1f6c00161f6b1f6b1f6a00261f691f681f671f661f651f641f6300241f621f611f601f5f1f5e1f5d1f5c1f5b1f5a1f591f58%N;
    0x11f8d1f8c1f8b1f8a1f891f881f871f861f851f841f521f831f821f811f801f7f1f501f7e1f7d1f7c1f7b1f7a1f791f781f771f751f761f731f751f741f731f72%N;
    0x1001a1fa41fa31fa21f9f1fa11f901fa01f9f1f9e1f9d1f9c1f9b1f9a1f881f99001e1e4c1f821f981f971f961f951f941f931f92001a1f8b1f911f901f8f1f8e%N;
    0x100101fb81fb81fb700141fb600141fb51fb41fb300141fb21fb11fb01faf1fae1fad1fac00201f5300161ea61fab1faa00161fa41fa91fa81f6b1fa71fa61fa5%N;
    0x11fd81fd71fd61fd51fd41fd31fd21fd11fd01fcf1fce1fcd1fcc1fcb1fca1fc91fc81fc71fc61fc51fc41fc31fc21fc11fc01fbf1fbe1fbd1fbc1fbb1fba1fb9%N;
    0x100181f951edf1ff41e871ff31ff21ff11ff01fef1fee1fed1fec1feb1fea1fe91fe81fe71fe61fe51fe41fe31fe21fe11fe01fdf1fde1fdd1fdc1fdb1fda1fd9%N;
    0x1200f200e200d200c200b200a2009200820072006200520041ef8200300242002002020011eee20001eec1fff1ffe1ffd1ffc1ffb1ffa1ff91ff81ff71ff61ff5%N;
    0x1202b202a20292028002220272026202520242023202220212020201f201e201d201c201b201a201900161f95201820171f6b2016201520142013201220112010%N;
    0x1001e2043204220412040203f203e203d001e203c0016203b203a2039001620381fa31fa820371fa500222036203520342033203220312030202f202e202d202c%N;
    0x120222060205f205e205d205c205b205a2059205820572056205520542053205220512050204f204e204d204c204b204a20492048002020470020204620452044%N;
    0x12057207520742073207220632071206120702060205f206f206e206d206c206b206a205800222002206920682067206620652064001e20272026206320622061%N;
    0x1208c208b208a20892088208700242086002220862085208400202083001e1e7b2082208100242080207f207e207d207c207b207a1fb420790022207820772076%N;
    0x1000e20a120a0209f000e2094208e2099209e2097209d2095000e209c209c209b209a2099209820972096209500122094208e2093209220912090208f208e208d%N;
    0x120ba20b920b820b720b620b520b420b320b220b120b020af20ae20ad20ac20ab20aa20a920a820a720a620a5001220a1000e20a420922097000a20a3001220a2%N;
    0x120d920d820d720d620d520d420d320d220d120d020cf20ce20cd20cc20cb20ca20c920c820c720c61f5020c520c420c320c220c120c020bf20be20bd20bc20bb%N;
    0x120f31fa11f6b1f9e20f21f9a20f120f020ef20ee20ed20ec20eb20ea20e920e820e720e620e520e420e320e220e120e01f7720df20de20dd1f6b20dc20db20da%N;
    0x1210d210c210b210a21092108210721062105210421031fb321021fb021011fae21001fac204220ff204020fe20fd20fc20fb20fa20f920f820f720f620f520f4%N;
    0x12129212820d5212721262125212421232122212100182120211f211e1fa4211d211c211b1f50211a2119211821172116211521142113211221112110210f210e%N;
    0x1212e213d2033213c213b213a20f11fe7213921382137213621352134001a2133001c21321fa4213120e11f961f771f942130212f0026212e212d212c212b212a%N;
    0x11ec3214d214f214e214d214c214b214a1ebb2148214a2149214821470012214621452144001c1ee000161f97214321421fa3214121401fa72037213f0024213e%N;
    0x12169216821672166216521642163216221612160215f215e215d215c00181ee0215b215a215921582157215621401edb2155215421532152215121501ec5214f%N;
    0x1217d217c217b217a21792178001420382132217721632176216821752163217421732172216221712160217021592131216f216e216d216c216b216a00142163%N;
    0x1218b218a215b218921592188218721862185215a1ee02158218421831ec51edb1ff221541edb2152215421822181209b209c2180209b217f00141f97217e2142%N;
    0x1000c2196001a219500121f97217e21942132217c2163217a21902178001e219321592192001c2143001e20181ee02191216921902167218f218e218d0020218c%N;
    0x121b621b521b421b321b221b121b021af21ae21ad21ac21ab21aa21a921a821a721a621a521a421a321a221a121a0219f219e219d219c219b219a219921982197%N;
    0x121cd209b001c1ee8001c207121cc21cb001a21ca21c921c821c721c621c521c4001021c3001e21c21eef21c121c021bf21be21bd21bc21bb21ba21b921b821b7%N;
    0x1001e21e0001e1eec21df21de21b421dd21b221dc21db21da0010216f21d921d8213221d7219021d621d521d421d321d221d121bd21a6202e21ba21d021cf21ce%N;
    0x121f221ee21f121ed219621f021f021ef219621ee21ee21ed21ed21ec001c21eb21cc21ea214321e9002821e8002221e721e621e51eef21e421c021e321e221e1%N;
    0x1220a220922082207220622052204220322022201220021ff21fe21fd21fc21fb21fa21f921f821f721f621f5000821f321f321f40008219621f321ee21f221f0%N;
    0x12223222222212220221f221e221d201f221c201d221b201b221a2019221922182217221622152214221322121f6b22112210220f20dc220e20da220d220c220b%N;
    0x1223e223d223c223b223a22392238206322372236223522342233223222312230222f222e222d222c222b222a00101fb21fb122291fb822282227222622252224%N;
    0x1225121a12250224f00101fb50020224e224d206620242061224c2060224b224a2249224822472246224522440012216d201822431f6b22421f9622412240223f%N;
    0x122682267226622652264226322622261001222602133225f21d521c1225e225d225c225b21cf225a000c209c225922582146225722562255225421a522532252%N;
    0x1000a209c209c227f001e224e227e227d227c227b227a2279001a2043227821dc227722762275227422732272227122702067226f226e226d226c226b226a2269%N;
    0x1001e229622952294001a1eec21df22930020229222912290228f228e228d228c001e228b228a2289206722882287228622772285228422832282228122802270%N;
    0x1002422aa002222a922a8206022a722a6224922a5224722a4223e22a3223c22a222a122a02237229f2235229e229d1fdf229c229b229a2299222b229800222297%N;
    0x122c122c0203a22bf002422be22bd22bc22bb22ba22b922b800221eb622b722b61f5f22b522b422b322a722b222b122b022af22ae22ad22ac00102146214622ab%N;
    0x1001a22d1001a2020001a22d022cf22ce001c22cd21432194002022b722cc22cb22ca22c9001e22c8225e21d20020229622c72293002222c622c522c422c322c2%N;
    0x122e322e2001e22e1002622e0002222df22de22dd002422dc002222db22da22d9002422d822d72290207d22d622d5228c22d42293229122d322842274228222d2%N;
    0x122e722e5000222e9000222e722e922e622e922e5000622e722e822e622e822e522e722e622e622e422e522e422e422e3%N]);
  (11, [0x1230923082307230623052304230323022301230022ff22fe22fd22fc22fb22fa22f922f822f722f622f522f422f322f222f122f022ef22ee22ed22ec22eb22ea%N;
    0x12329232823272326232523242323232223212320231f231e231d231c231b231a2319231823172316231523142313231223112310230f230e230d230c230b230a%N;
    0x12349234823472346234523442343234223412340233f233e233d233c233b233a2339233823372336233523342333233223312330232f232e232d232c232b232a%N;
    0x10014236823672366236523642363236223612360235f235e235d235c235b235a2359235823572356235523542353235223512350234f234e234d234c234b234a%N;
    0x1234923872386238523842383238223812380237f237e237d237c237b237a2379237823772376237523742373237223712370236f236e236d236c236b236a2369%N;
    0x1001423a523a523a423a323a223a123a0239f239e239d239c239b239a2399239823972396239523942393239223912390238f238e238d238c238b238a23892388%N;
    0x1001623c123c123c023a523bf23be23bd23bc23bb23ba23b923b823b723b623b5239723b423b323b223b123b023af23ae23ad23ac23ab23aa23a923a823a723a6%N;
    0x123dd23dc23db23da001023d923d923d8001423d723d623d523d423d323d223d1002023d023cf23ce23cd23cc23cb23ca23c923c823c723c623c523c423c323c2%N;
    0x123fd23fc23fb23fa23f923f823f723f623f523f423f323f223f123f023ef23ee23ed23ec23eb23ea23e923e823e723e623e523e423e323e223e123e023df23de%N;
    0x12419241824172416241524142413241224112410240f240e240d240c240b240a2409240824072406240524040012236823672403240223a22401240023ff23fe%N;
    0x12436243524342433243224312430242f242e242d0022242c242b242a2429242824272426001c2425242424232422242123cb2420241f241e241d241c241b241a%N;
    0x1245224512450244f244e244d001023d723d6244c244b244a24492448242924472446244524442443244224412440243f243e243d243c243b243a243924382437%N;
    0x1000a246b0012246a246924682467246624652464000e246324632462245e24612460245f245e245d245c245b245a245924582457002224562455245400222453%N;
    0x1248524842483248224812480247f247e247d247c247b247a2479247824772476247524742473247224712470246e246f000e246a246e2468246d2466246c2464%N;
    0x1249f249e249d249c249b249a23cd23c8249923c6249823c4249723c22496249524942493249224912490248f23a5248e248d248c248b248a2489248824872486%N;
    0x124bc24bb24ba24b924b824b724b624b524b424b324b224b124b024af24ae24ad24ac24ab24aa24a924a824a724a624a523d624a423d924a324a224a1240124a0%N;
    0x1001024d224d224d10024242c24012428001e24d024cf24ce23cd24cd24cc24cb24ca24c924c824c724c624c524c424c3001224c224c124c023a524bf24be24bd%N;
    0x124f024ef24c124ee24d224ed24ec24eb24ea24e924e824e724e624e524e424e324e224e124e024df24de24dd24dc24db24da24d924d824d724d624d524d424d3%N;
    0x124e2250825072506235925052504250325022501250024ff000c2463246324fe246324fd246224fc24fb24fa24f624f924f824f724f624f524f424f324f224f1%N;
    0x1251d251c251b251a000c2519001a25182517251624fb24ce24f62515251425130018251224c1251100142510250f250e24ea250d250c250b0020250a24252509%N;
    0x1001e2538253725362535253425332532001a24d0253125152530252f252e252d252c252b252a25292429252825272526252525242523252225212520251f251e%N;
    0x12530254c254b254a00222549254825472429254625452544001a23f92543254224f6254125142540241f253f253e253d253c253b253a2529000a246324632539%N;
    0x1255e255d255c2557255c2555255b25542519255a251925592559255825192557255725562555255425542553002225522537255124fb25500026254f254e254d%N;
    0x12576257525742573257225712570256f256e256d256c256b256a2569256825672566256525642563256225612560255f2519255500082519255e25550008255e%N;
    0x12595243d25942593259225912590258f258e258d258c258b258a2589258825872586258525842583258225812580257f257e257d257c257b257a257925782577%N;
    0x125a925a825a725a6001e254925352546001823c925a525a4253025a325a225a125a02529259f24fd258e259e259d259c259b259a25992598259723d52596243f%N;
    0x125c725c625c525c425c325c225c125c025bf25be25bd25bc25bb25ba25b925b825b725b625b525b425b3254625b2254425b125b025af25ae25ad25ac25ab25aa%N;
    0x1001224d225db25da25d9243f25d82586259425d725d625d525d4258f240f258d23f525d325d2258725d125d025cf258325ce25cd25cc25cb001e25ca25c925c8%N;
    0x125f1254a0020254925f02546001c23c925ef25a125ee25c8254825ed25ec25eb25ea25e9242425e825e725e625e525e425e325e225e125e025df25de25dd25dc%N;
    0x126032602254825c62601260025ff25fe002025ca25c725fd245025fc244b25c0244425fb25fa25ba002025f9001a25f825f725f6001c25f524fb25f425f325f2%N;
    0x12613260e2611260c2613260d2612260c2611260b2610260f260f260c260e260c260d260c260c260a260b260a260a260900202608002426072606260500202604%N;
    0x1261026152613261500022614261426122610260e2610260d2615260b26142615000226102614260e2614260d2612260b000626102613260f%N]);
  (10, [0x1263526342633263226312630262f262e262d262c262b262a2629262826272626262526242623262226212620261f261e261d261c261b261a2619261826172616%N;
    0x1265526542653265226512650264f264e264d264c264b264a2649264826472646264526442643264226412640263f263e263d263c263b263a2639263826372636%N;
    0x1267526742673267226712670266f266e266d266c266b266a2669266826672666266526642663266226612660265f265e265d265c265b265a2659265826572656%N;
    0x1001026932693269226912690268f268e268d268c268b268a2689268826872686268526842683268226812680267f267e267d267c267b267a2679267826772676%N;
    0x126b226b126b026af26ae26ad26ac26ab26aa26a926a8267226a726a626a526a426a326a226a126a0269f269e269d269c269b269a269926982697269626952694%N;
    0x126d226d126d026cf26ce26cd26cc26cb26ca26c926c826c726c626c526c426c326c226c126c026bf26be26bd26bc26bb26ba26b926b826b726b626b526b426b3%N;
    0x126ee26ed26ec26eb000e26e026e926ea26e926e826e726e6000a26e526e426e326e226e126e026df26de26dd26dc26db26da26d926d826d726d626d526d426d3%N;
    0x1270d270c270b270a26d2270927082707270627052704270327022701270026ff26fe26fd26fc26fb26fa26f926f826f726f626f526f426f326f226f126f026ef%N;
    0x1272b272a272927282727272627252724272326bf272226bd27212720271f271e271d271c271b271a2719271827172716271527142713271227112710270f270e%N;
    0x127472746274527442743274227412740273f273e26e0273d26df273c2721273b273a27392738273727362735271927342733273227312730272f272e272d272c%N;
    0x12760274e275f275e275d275c275b275a275927582757275627552754000c2753002027522721275127212750274f274e0018274d2719274c274b274a27492748%N;
    0x1277c277b0024277a276527792761277827772776277527742773277227712770276f276e276d276c276b276a2769276827672766276527642763276227612750%N;
    0x1278b278a2788278927532783275327802753277e2789277c278827802788277e2787277c00082786278627852753278427832782275327812780277f277e277d%N;
    0x127a927a826d227a727a627a526ce27a427a327a227a127a0279f279e279d279c279b279a2799279827972796279527942793279227912790278f278e278d278c%N;
    0x127c227c127c027bf26e027be27bd27bc27bb27ba27b927b827b727b627b527b4276726df27b3277227b2277027b127b027af27ae275d27ad26e027ac27ab27aa%N;
    0x126bc27dc27db27da27d927d827d727d627d527d427d327a527d227d127d027cf27ce27a027cd27cc27cb27ca27c927c82788278327c727c627b327c527c427c3%N;
    0x127ef27c327ee27c127ed27ec002227eb27ea27e9002227e8276127e7277727e6277527e527e4277227e3277027e227b0276b27e127c727e027b327df27de27dd%N;
    0x1280827fb280728062805280428032802280127fc280027ff27fe27fc27fd27fc27fb27fa002027f927f827f727f627f527b327f427f327f227f127c6277327f0%N;
    0x1280c280d0002281128072805280728032812280128112810280f27fe280e27fd280d27fb00062807280b2805280b2803280c2801280b2800280a27fe280927fd%N;
    0x128072813280b2813280728122807280f2807280e2813280d28072800280b2812280b280f280b280e%N]);
  (9, [0x12833283228312830282f282e282d282c282b282a2829282828272826282528242823282228212820281f281e281d281c281b281a281928182817281628152814%N;
    0x12853285228512850284f284e284d284c284b284a2849284828472846284528442843284228412840283f283e283d283c283b283a283928382837283628352834%N;
    0x12863286b286a2869286828672866286528522850286428632862284c28612860285f285e285d285c285b285a285928582832285728302856282e2855282c2854%N;
    0x128832882000a287d2881287a28812880287f287e287d287a287c287b287a287928782877285328762875287428732872287128702852286f286e286d2850286c%N;
    0x128a228a1285328a0289f289e289d289c289b289a2899289828972896289528942893289228912890288f288e288d288c288b288a288928882887288628852884%N;
    0x128c028bf28be28bd000a28bc28bb28ba28b928b828b728b628b528b428b328b228b128b0288128af28ae28ad28ac28ab28aa28a928a828a728a628a528a428a3%N;
    0x128bc28dd28dc28db28da28d928d828d728d628d528d428d328d228d128bb28d028cf28ce28cd28cc28cb28ca28c928c8288128c728c628c528c428c328c228c1%N;
    0x128f328bd28f228f128f028ef28ee28ed28ec28eb28ea28e928e828e728e628e528e428e3000828bc28bc28e2000428da28bc28e128da28e028df28de000828da%N;
    0x128da28dd28d928d5288129062905290428fb290328f929022901290028ff28fe28ad28fd28bf28fc288128fb28fa28f928f828c328f728f628f528ad28f428a9%N;
    0x12920291f291e291d291c291b28bc287a291a2919291828b8291728c828532916291529142913291229112910290f290e290d290c290b290a2909290828bc2907%N;
    0x1293829372936293529342933293229312930292f292e292d292c292b000628da000a292a29202929288129282927292628bc292529242923287a292228cc2921%N;
    0x1293a294b2942294a2949294800022942293a29452942293e2947293d0002293a293a29462942294529442943294229412940293f293e293d293c293b293a2939%N;
    0x1293a294d293a294a293a29410006293a293a294c%N]);
  (8, [0x1296d296c296b296a2969296829672966296529642963296229612960295f295e295d295c295b295a2959295829572956295529542953295229512950294f294e%N;
    0x1298c298b298a2989298829872986298529842983298229812980297f297e297d296d297c297b297a2979297829772976297529742973297229712970296f296e%N;
    0x129ab298b29aa29a929a829a729a629a529a429a329a229a129a0299f299e299d299c299b299a2999299829972996299529942993299229912990298f298e298d%N;
    0x1000629be29c429c329c229c129c029bf29be29bb29bd29bc29bb29ba29b929b829ab29b729b629b5298829b429b329b229b129b029af29ae29a329ad29a129ac%N;
    0x129e029df29be29de29dd29bc29dc29b829db29da29d929d829d729d629d529d429d329d229d129d029cf29ad29ce29cd29cc29cb29ca29c929c829c729c629c5%N;
    0x129fc29fb29fa29f929f829f7000429be29f629c129f529f429f329f229f129f029ef29ee298c29ed29ec29eb29ea29e929e829e729e629e529e429e329e229e1%N;
    0x12a062a0d2a0a2a082a102a0100022a0f2a062a0e2a0a2a0d2a0c2a0b2a0a2a052a092a032a082a012a0729ff2a062a052a042a032a022a012a0029ff29fe29fd%N;
    0x100062a0f2a062a122a0f2a0e2a112a0b00022a0a%N]);
  (7, [0x12a322a312a302a2f2a2e2a2d2a2c2a2b2a2a2a292a282a272a262a252a242a232a222a212a202a1f2a1e2a1d2a1c2a1b2a1a2a192a182a172a162a152a142a13%N;
    0x12a522a512a502a4f2a4e2a4d2a4c2a4b2a4a2a492a482a472a462a452a442a432a422a412a402a3f2a3e2a3d2a3c2a3b2a3a2a392a382a372a362a352a342a33%N;
    0x12a6f2a512a6e2a4f2a6d2a6c2a6b2a6a2a692a682a672a662a652a642a632a622a612a602a4c2a5f2a5e2a5d2a5c2a5b2a5a2a592a582a572a562a552a542a53%N;
    0x100022a872a7f2a862a832a852a7d2a842a832a7e2a822a7c2a812a7a2a802a782a7f2a7e2a7d2a7c2a7b2a7a2a792a782a772a762a752a742a732a722a712a70%N]);
  (6, [0x12aa72aa62aa52aa42aa32aa22aa12aa02a9f2a9e2a9d2a9c2a9b2a9a2a992a982a972a962a952a942a932a922a912a902a8f2a8e2a8d2a8c2a8b2a8a2a892a88%N;
    0x12ac72ac62ac52ac42ac32ac22ac12ac02abf2abe2abd2abc2abb2aba2ab92ab82ab72ab62ab52ab42ab32ab22ab12ab02aaf2aae2aad2aac2aab2aaa2aa92aa8%N]);
  (5, [0x12ae72ae62ae52ae42ae32ae22ae12ae02adf2ade2add2adc2adb2ada2ad92ad82ad72ad62ad52ad42ad32ad22ad12ad02acf2ace2acd2acc2acb2aca2ac92ac8%N]);
  (4, [0x12af72af62af52af42af32af22af12af02aef2aee2aed2aec2aeb2aea2ae92ae8%N]);
  (3, [0x12aff2afe2afd2afc2afb2afa2af92af8%N]);
  (2, [0x12b032b022b012b00%N]);
  (1, [0x12b052b04%N]);
  (0, [0x100002b06%N])].
Definition potential := lookup (fold_left group table leaves) 11015%N.
(* SAFE: paying for removal waives every predecessor requirement. The room
   and price checks below still apply to the move. *)
Definition relaxed (_ : nat) : list nat := [].
Definition checks t := forallb (fun v =>
  check_price (rules_for nodes pred v true) 0 6 1 t t &&
  check_price (rules_for nodes pred v false) 0 7 1 t t &&
  check_price (rules_for nodes relaxed v false) 0 7 5 t t) nodes.
Lemma valid_prices : checks potential=true.
Proof. vm_compute; reflexivity. Qed.
Lemma initial_value : value 0 (flags [] nodes) potential=45.
Proof. vm_compute; reflexivity. Qed.
Lemma goal_branch : descend 0 true potential=Value 0.
Proof. vm_compute; reflexivity. Qed.
Local Opaque potential nodes.
Definition credit C := value 0 (flags C nodes) potential.
Lemma read_head_goal xs C g t : descend 0 true t = Value 0 ->
  In g C -> value 0 (flags C (g::xs)) t=0.
Proof.
  intros G I; apply memb_spec in I. unfold flags; cbn [map value].
  rewrite I,G. apply at_leaf.
Qed.
Lemma goal_value C : In (BoardFolding.cell 0 0) C -> credit C=0.
Proof.
  intro I. unfold credit. rewrite head_node. exact (read_head_goal _ _ _ _ goal_branch I).
Qed.
Lemma one_move C m D w : gmstep pred 7 C m D w -> length C<=7 ->
  credit C<= 1+4*w+credit D.
Proof.
  intros G B. unfold credit. pose proof valid_prices as H. unfold checks in H.
  rewrite forallb_forall in H.
  destruct G as [C v node fresh ready room|C v held ready|C v held missing].
  - destruct (in_dec Nat.eq_dec v nodes) as [X|X]; [|rewrite (outside _ _ _ X (add_member C v)); lia].
    specialize (H v X); apply andb_true_iff in H as [H _]; apply andb_true_iff in H as [H _].
    eapply price_sound; [apply (set_flags nodes pred C (v::C) v true);
      [exact stored|assumption|apply memb_false; assumption|apply memb_spec; left; reflexivity|apply add_member]|exact H|].
    pose proof (flags_space nodes nodes_nd C); lia.
  - destruct (in_dec Nat.eq_dec v nodes) as [X|X]; [|rewrite (outside _ _ _ X (lift_member C v)); lia].
    specialize (H v X); apply andb_true_iff in H as [H _]; apply andb_true_iff in H as [_ H].
    eapply price_sound; [apply (set_flags nodes pred C (del v C) v false);
      [exact stored|assumption|apply memb_spec; assumption|apply memb_false; intro E; apply in_del in E; tauto|apply lift_member]|exact H|].
    eapply Nat.le_trans; [apply flags_space; exact nodes_nd|exact B].
  - destruct (in_dec Nat.eq_dec v nodes) as [X|X]; [|rewrite (outside _ _ _ X (lift_member C v)); lia].
    specialize (H v X); apply andb_true_iff in H as [_ H].
    assert (T : matches (rules_for nodes relaxed v false) (flags C nodes) (flags (del v C) nodes)).
    { unfold rules_for, flags. generalize nodes. intro xs. induction xs as [|x xs IH]; [constructor|].
      simpl map. unfold rule_for at 1. destruct (Nat.eqb x v) eqn:E.
      - apply Nat.eqb_eq in E; subst x. apply memb_spec in held. rewrite held.
        assert (J : memb v (del v C)=false) by (apply memb_false; intro F; apply in_del in F; tauto).
        rewrite J; constructor; auto.
      - apply Nat.eqb_neq in E; rewrite (lift_member C v x E); constructor; auto. }
    eapply price_sound; [exact T|exact H|]. eapply Nat.le_trans; [apply flags_space; exact nodes_nd|exact B].
Qed.
Lemma along_play C ms M D : gplay pred 7 C ms M D -> length C<=7 ->
  credit C <= length ms + 4*M + credit D.
Proof.
  intro G; induction G; intro B; [simpl; lia|].
  pose proof (one_move _ _ _ _ H B) as A.
  assert (length C1<=7) as K by (inversion H; subst; simpl; try lia; pose proof (del_length_le v C); lia).
  specialize (IHG K); simpl; lia.
Qed.
Theorem triangle_five_weighted_clock ms M D : gplay pred 7 [] ms M D ->
  In (BoardFolding.cell 0 0) D -> 45 <= length ms + 4*M.
Proof.
  intros G I. pose proof (along_play _ _ _ _ G ltac:(simpl; lia)) as P.
  rewrite (goal_value D I) in P. unfold credit in P. rewrite initial_value in P; lia.
Qed.
End TriangleClock.
Print Assumptions TriangleClock.triangle_five_weighted_clock.

From Coq Require Import List Bool Arith Lia NArith FSets.FMapPositive.
Import ListNotations TriangleFive.
Module TriangleSix.
Definition nodes := flat_map (fun d => map (BoardFolding.cell d) (seq 0 (S d))) (seq 0 7).
Definition pred := BoardFolding.triangle 6.
Lemma nodes_nd : NoDup nodes.
Proof.
  assert (E : nodup Nat.eq_dec nodes = nodes) by (vm_compute; reflexivity).
  rewrite <- E; apply NoDup_nodup.
Qed.
Lemma stored : forall x, In x nodes -> pred x <> [].
Proof.
  assert (H : forallb (fun x=>negb (Nat.eqb (length (pred x)) 0)) nodes=true) by reflexivity.
  rewrite forallb_forall in H. intros x I Z; specialize (H x I); rewrite Z in H; discriminate.
Qed.

Definition decode_group (acc : positive * PositiveMap.t diagram) (g : nat * list N) :=
  let get (acc : positive * PositiveMap.t diagram) i := match PositiveMap.find (N.succ_pos i) (snd acc) with
      | Some d => d | None => Leaf false end in
  let fix word n i (w : N) (a : positive * PositiveMap.t diagram) := match n with
    | 0 => a | S n => if N.eqb w 1 then a else
      let l := get a (N.land w 65535) in let r := get a (N.land (N.shiftr w 16) 65535) in
      word n i (N.shiftr w 32) (Pos.succ (fst a), PositiveMap.add (fst a) (Branch i l r) (snd a)) end in
  fold_left (fun a w => word 16 (fst g) w a) (snd g) acc.
(* Empty-board component at height six. Regenerate the shared nodes with
   scripts/generate_ch22_triangle_certificate.py --six. *)
Definition groups : list (nat * list N) := [
  (27, []);
  (26, []);
  (25, []);
  (24, []);
  (23, []);
  (22, []);
  (21, []);
  (20, [0x10001000000000001%N]);
  (19, [0x1000200000001000000030000000000020002000100010002%N]);
  (18, [0x100060000000100000009000700060005000200010004000000080007000400050001000600000006000200050006000100050001000400060001000500040001%N;
    0x1000800000000000700090000%N]);
  (17, [0x1000c000f0006000e0005000d0010000a000f0001000e0001000d00010011000a001100100001000a000b000f0001000e0001000d000c000a000b0001000a0001%N;
    0x100180013001400170001001600060016001000150016000d000b000d00010015000b0016000a0015000c00150015000100010010001100000014001300010012%N;
    0x1001200010012000f0019001a00190017001000000000001700100016000000100006001500110012001900130006000f0010000e0006000a0005000100010000%N;
    0x10000001a0018001b0000001b0010000f00000013000e0015001000120018001c001900000014001a0019001b000e000a0016000f00110016001200150011000e%N;
    0x10000001c001600010012000d00180000%N]);
  (16, [0x10021002b0020002a002300290001002800010027000100260025001f0024001f002300010022001e0021000100200001000a001d001f0001001e0001001d0001%N;
    0x1001d00310030002500240032003500010034002a0023001d00330031000d00260025000100320001002a0001003100010026000100300000002f002e002d002c%N;
    0x10022003e000e0027003f0001003e00010027000100010000003d003c002f003b003a003900010029002300380020003700010025002500320036002a0001001d%N;
    0x100100038001600370045001f0041003e00440026003800310037002600010043002f0042002d0041002100400001001e0025003f001e003e002d001e0024003f%N;
    0x1000e0001000d00010029001d00280001002f004a002f004900480047003a0046004500000000002e004300410025004400290038002400410024004400350026%N;
    0x10001004f004800490048003b003a003600100044004e000100100032003300010016002a0001004d000100360048002e004c00280010001f000a0001004b001e%N;
    0x10010004100450025004500440045003800460037002f00530048005200480042000000420024002c0010002b0010003f005100010050003e0045003f00400027%N;
    0x100400038004500320039002a0001004c0043002c004d002b002c001e002b0001003d0055004800540048004a0000003c00000049000000470030004300100039%N;
    0x100590028003d005800010046003a0037004500410001004000210027004b003e004f00410043001e0001003700200026004e003100570031004f003900560038%N;
    0x1000000520000005c003d005b0048005a00450040002f005400460039002f00520048005800560059004b00280056002c0040002b0037002a0010002c00450029%N;
    0x1000100450000003b00300046003a005e00240039003000290046005e005e0001002d0059000000450024002b00100029003d005d00480000000000540048005c%N;
    0x100010056002d004c0045002c0045002b0000004a0000005a0030004f0045004600480053000000580030004d003a005f001000400046005f005f0001003d0000%N;
    0x100000053001000590040001d00100046004d0027004f003700360026003000450000005d003d00600000005b0000006000450059003d005a0045004300450039%N;
    0x10045004d004d0001003600010045004f004f0036004c0001004500560043004c003000560056004c0030004000000055%N]);
  (15, [0x1006f0065006e0064006d0001006c0001006b0001006a0063001e0062001d00610069006800670001006600010065000100640001006300010062000100610001%N;
    0x10080007500260074007f0068007e007d007c0065007b0001007a0001007900010078000100770001007600010075000100740001007300720071006700700066%N;
    0x10091006800900001008f0001008e0001008d0001008c0001008b008a007300890088007c0087007b0086007a0085007900840078008300770082007600810061%N;
    0x100a0007a009f0079009e0063009d008d009c0074009b0075009a00740099009200730098009700900096008f009500620094008e0093008d0027008c00920001%N;
    0x100b0000100af000100ae006100ad0001007300ac007300ab007300aa00a9009f00a800a700a6009d00a5009c00a4009b0037009a0000007200a3009000a200a1%N;
    0x1008700ae00bd006500bc00b900ba00bb00ba00b900b800af00b7006600b60065007300b5007100b1007000b0006f00af002900ae00b400ad00b300b200b10001%N;
    0x1007300cb007300ca007300c9009700c300a800c8004000c100c7006700c600b000c500c400c3007400c2008e00c1008c00c000bd007300bf007300be008800b8%N;
    0x1007300d6008b00d500a800d400a800d3004600cc00d200920000008a00000089000000bf00d100b8000000b500d000c300cf007800ce009c00cd009b00cc009a%N;
    0x10037007900df007700de007600dd000100a8007200dc006700db0066008200650029006400b40001002700010026000100da006200d90001008b00d8007300d7%N;
    0x100ec009d00eb00ea00a800c900a600e900e8009000a8009800a600900040008f00e7006200e600e500a400e400a400e300a8008900e2007c00e1007a00e0007a%N;
    0x100f700f600a800b500f500b100f400b000f300af00f200b100f100ae00f000ad008b00ef00ee00ed00a800bf00a800ac00a800ab00a800aa0046009f000000a7%N;
    0x100000100000000ff008b00fe00a800d600a800fd00a800cb00a800ca000000c9000000c800fc00c1007300fb00a800be00fa00b8000000be007300f900a800f8%N;
    0x1010b007b010a0109007300f8010800f60045009e00dc00da00db00d901070069010600660105006400f60001008b01040000010300a8010200000101000000d5%N;
    0x100ed00e5007300fd009900e700ee011300000098010e01150114008f01130112008b0111011000cf00ee010a00a8010f00e200de0107007f010e010d010c007c%N;
    0x100a8011c00a8011b00000111000000cb000000ca01190113008b0000008b0117011a00bd0119010a0073011800a8011700f700f001160066010700b300e6009a%N;
    0x100a801180000011800000117012400f0008b0123012200e700a800fb010700cf0000010f012100de0120011f00a800f90107009e011e00da011d00d900ee00cc%N;
    0x1012d009f011000d2008b011b00ee012b00fc012c012b012a0107007e012900c7008b0128000001270000012600000125000000d8000001020000011b00a80101%N;
    0x10073010100a8013000a8010000000107010700c7000000f9000000f8012f00f600a80000004500c700eb00c100fc012e007301030119012b000000ab000000aa%N;
    0x100000131008b012700000130000001040107011900a800ff000000fe010700fc010e00ed008b0131010700d2000000ac000000fd0107010e000000fb000000ef%N;
    0x1010700a301070136011001190136013301330137013601350110011a010e00cc0110011601340133013200c100ed009a012900a30129010c0129010600000128%N;
    0x10138013a010700df0107011a008b01250000012301390138010700f1010700f200450119010700d1010700d0010700ce010700cd011900cc010700c2010700ba%N;
    0x10110010e010701220045010c0045012d004500d1010700ec004500a3012900d1008b012600c00138012001330134011f013200ea013c013b%N]);
  (14, [0x1015601550154015301530152013d015101510150014f014e014d014c014b014a014901480147014601450001014401430142014101400001013f013e013d0001%N;
    0x1016c016b016a01550154013e0169016801670150016601650165016401630162016201610160015f015f015e015d015c015c015b015a01590159015801570156%N;
    0x1018101800001015a017f017e015a017d017c017b00010154017a01790154017801770176016601750174017301720161016001710170016f016e015b015a016d%N;
    0x101980197018a01770196019501940193019201910190018f018e018d018c018b018a018900000166000001880166018701860185000101600184018301600182%N;
    0x101a8018301a70180017f01a601a5019701a401a301a2017901a10176016601a0019f019d0166019e019e019d019c0181015a019b015a0198019a0197015a0199%N;
    0x101bf0152000001be000001bd000001bc01bb01ba01b901b801b601b701b601b501b401b301b201b101b001af01ae01ad00000001000001ac01ab019d01aa01a9%N;
    0x100010163016301d3016301d201d101cc016601d001d001cf016301ce01cd01cc01b001cb01cb01ca016301c901c801c701c601c501c401c301c201c1017a01c0%N;
    0x101e901e801b201e701e601e501e401e3016601e2000001e1016601e001df01de000101b001dd01dc01db01d301da01d901d701d801d701d601d501cc01b001d4%N;
    0x101f801de000001f701f601f001f501b101f401dc01f301ad000001f201e401df016601f101e201f001b601ef01ef01b301e601ae01ee016401ed01ec01eb01ea%N;
    0x101b0020b020a0209020802070206015e020501a602040158020302020000020100000200000001ff000001b6000001fe01fd01fc01fb000001fa01a0000001f9%N;
    0x102140188021b01850213021a02190183020f01b70218017e0217017e0216017b021501790000021401e401860213021202110210020f020e01b5020d020c017c%N;
    0x1022b01b8022a0229022801b3022701dc00000226022501b901b60224020f02230000022202210220021f019b021e01e701bb021a019c021d020c021c018a0176%N;
    0x1022601f9022a01e102350237000001e40000022a00000236023502230234023301e40232023101cf0230022f022e01ca000001bb0225022d01e601ad0226022c%N;
    0x1020f0246000002450184020700000244000002430000024202410000000002400000023f023a023e0000023d0000023c0000023b023a023901fd0237023801e3%N;
    0x10000025301dd022f0252021d00010223024a02120251020b000002500000022c0001020f023e024f01b6024e024d024c0000024b024a02490248024701bb0211%N;
    0x1022a02610260024c0259025f0000025e025d024d0000025c0000025b025a0210025902580257020d02560255023e022300000254000001fd000001fb01fd0234%N;
    0x10000026d000002410000026c0000026b0000026a01fc0233024a022d000102370000026900010268000002670266022402650223025d02640000026302590262%N;
    0x1000002580000023e023a0279000101e601e60278023a02770000022900000276023e0275027401a0023a02730272027100000261000002700000026f026e0164%N;
    0x10000025f000002840000028300000282023502810280027f027e01dc020f027d0000020f0000027c01b60246000002680000027b0000027a0000026200000259%N;
    0x10292029102250290025d028f028e021c028d028c023502790235028b0000028a000102350286027f000002890288026402420287028602790259026802590285%N;
    0x10000029a00000299000002980000029700000296000002950265027f000002850000029400000293000002250000025d01fd0287%N]);
  (13, [0x102b502b402b302b202b102b002af02ae02ad02ac02ab02aa02a902a802a702a602a502a402a302a202a1000102a00001029f029e029d0001029c0001029b0001%N;
    0x102d102d002cf02ce02cd02cc02cb02ca02c902c802c702c602c502c402c302c202c102c002c002bf02be02bd02bd02bc02bb02ba02ba02b902b802b702b702b6%N;
    0x102bb02e602e502e402d102e302e102e202e102e002df02ca02c902de02dd02dc02db02da02d902c202c102d802d702d602d502bc02bb029e02d402d302d202b6%N;
    0x102fd02fc02fb02fa000002f9000002f802d102f702f602f5000102f402f302f202c902f102f002ef02ee02c102ed02ec02c102eb02ea02e9000102bb02e802e7%N;
    0x102d10315031403130312031102c1031002c1030d030f030c02c1030e030d030c030b02e5030a030903080307030603050304030303020301030002a202ff02fe%N;
    0x102f4032703260325000002ee0000032403230313032203210320031f031e02ef02ee000102ed031d031c030c031b031a031902e7031802e402d1031703160313%N;
    0x1033d033c033b02c6033a0301033902bf0338033703360335033402b90000033300000332000003310330032f032e032d02f9032c02f902d0032b032a03290328%N;
    0x103460350034f02e70001034e02cd034d02c9034c0001030b02c5034b034a0349034802ea034702e90346034503440343034202e403410324034002ce033f033e%N;
    0x1035e035d000102ee033003540312035c02f902f7035b035a035903580346032703570325035602f8035502f500010354032002f20353031f035202ec035102e9%N;
    0x1036f0328036e0358036d03250001036c02f9036b036a032a02f903150369032a036803260367031703560365036603650364036303620310032903610360035f%N;
    0x102d00349034e02ea0346037c03450343037b033e037a033c0379031d03780337000003660000037700000376037503740373032f037200000371032d0370032a%N;
    0x1038a03610389035f034e038802f40350030b02e4038203540387031f037e032c038602ec038502e70000035600000384035e0383038203810380037f037e037d%N;
    0x10395034903940393039203910390034302ee02f4036c032503560324038f0358000003410000038e038d038c037e03810315032a036c032600000365038b0363%N;
    0x10373039f03a30325000103a20000037203a1033203a0035a039b039f039e03580000039c0330039d039c0383039b0381039a039903560331039803970396037f%N;
    0x103a903b2037e03b103b003af033003ae037e03ad02f40345000003ac02f3033c037903ab02e8033503aa0000000003a903a8038c03a7036b03a603a5039c03a4%N;
    0x103b80325000003aa000003a2037303ae0366039703b4039103b7035c03b602e402ee038103a9038103b5037c0000037302ee037e0383035a03b40358000003b3%N;
    0x103c2035403c3031f03c203c103c0033c02ee039f02ee03bf03be038103bb03b303bc039f03bb03bd03bc038103ae03990000039703bb03ac03ba039103b90374%N;
    0x103d203d103d003a4037603cf039b03ce03cd032502ee03a203cc033203cb035803bc03c103ca0397000003c902ee03bc000003c8038203c703c603c503c40325%N;
    0x103dc039d000103db039c03da03d9038803d803d7036803d60368032503bb03a203bb03d303d203ce03d5032503bb039703d40363000003bd000003d3000103bc%N;
    0x103bb03e5000003e4000003e303bc03c703e203e103e00358037e03df0000037e000003de02f903ad03a803ce00010000000103660001039f037303cf03dd035d%N;
    0x102ee036c038d03db036c03d603bc03ce000003bb000003e703e603e103e603ce03bb03bf%N]);
  (12, [0x10407040604050404040304020401040003ff03fe03fd03fc03fb03fa03f903f803f703f603f503f403f303f203f103f003ef03ee03ed03ec03eb03ea03e903e8%N;
    0x1042504240423042204210420041f041e041d041c041b041a0419041804170416041504140413041204110410040f040e040d040c040c040b040a040904090408%N;
    0x1043b043a0425043904370438043704360435041e041d04340433043204310430042f04160415042e042c042d042c042b042a040e040d04290428042704260408%N;
    0x104520451000004500000044f0425044e044d044c02ee044b044a0449041d04480447044604450415044404430415044204410440043f040d043e043d040d043c%N;
    0x1046904680467043b0466043a046504640421046304620461044a0460045f045e045d045c042f045b045a045904580412045704560455040e043e04540453040b%N;
    0x1047c0443047b0440044b047a0479043d0478043a04250477047604750421047404730472042104710470046f04500424046e046d046c046b046a0440044b0469%N;
    0x1048d048c048b048a0450044e044f04890445044b04440488044b0487048604850000044504840474042504830481048204810480047f046f0450047e047d0443%N;
    0x104a00469049f0468049e043a049d049c049b0422049a0499049804970496041a04950494044404590493041204920456049104540490040b0000048f0000048e%N;
    0x1000004ae04ad044c02ee04830481044904ac04ab04aa044604a9044304a8044004a0047a04a7043d04a6043a041d04a5000104a4041904a304a2046b04a10440%N;
    0x104bf0477047604be04bd047204bc04bb0000049c04ba046d04b904b8044404b704b6046804b504b40476044504b304b204b1048804a0048704b00485000004af%N;
    0x10000049d04cc048c04cb048a00000489045004ca04a9048804c9048504760001042504c8047604c7042104c604c504c404c30489046e04c204c1048604c00485%N;
    0x1047304da04b304d904d804d70424046d0475046b04d604d504a4043b04d4049904d3049704d2049404d1045904d0045604cf045404ce0451048d04cd044f0000%N;
    0x104c7048604dc04be04e404bb04e304b804d104b704e204b4047504e104a404e004db048304df04ab04d8047e04de044304d6047a04dd043d04dc04c404db04d7%N;
    0x104f004d704ef048604ee049c04bd04da04ed04ec044e046d04eb04b804ea04b704e904b4048f04e804c704e704d804ca04de0488000004e604e504c4042404c2%N;
    0x104fa04f9047004f804f7046b04f6044004f50499044a049704f40456048f00000001044502ee043f04f304e7047604af04f204ae04f004ca04f1048802ee04c7%N;
    0x1050b04400000050a0476050905080507048e050604fc050505040503050204c4050104890500048504fc04be04ff04bb04fe04b8048104ab000004fd04fc04fb%N;
    0x1051a04e704bf04c804760519048404c6048e051804c50517051604e10515051404c10513051204e004210511051004c4050f0505050e050d047f04f8050c04b8%N;
    0x1044504d80000052604db0525052405230522048505200483052104ab0520051f051e049704e404ec04cc04cd000004e8051d04e7051c04e6051b04e804500506%N;
    0x104ef04e7052c04af052c052b052d04e7052c049c04ff04ec0000052b047604d804fc052a04f00505052904e7044504af052804ae0527048804d8051f050a049c%N;
    0x10476043f000100000476049d02ee04ca02ee0519053004b204e50517052f04e104ef0513052e04e0%N]);
  (11, [0x10550054f054e054d054c054b054a0549054805470546054505440543054205410540053f053e053d053c053b053a053905380537053605350534053305320531%N;
    0x1056f056e056d056c056b056a0569056805670566056505640563056205610560055f055e055d055c055b055a0559055805570556055505540553055205520551%N;
    0x1056f058b058a05890550058805870586058505840583058205810580057f057e055f057d057c057b057a05790578057705760575057405730572057105700551%N;
    0x105a5055405a405a3000005a205a105a0056d059f059e059d059c059b059a05990598055f055f05970596059505940593059205910590058f058e058d058d058c%N;
    0x105be05bd05bc05bb059205ba05ba05b905b8058d05b705b6056b05b505b405b305b205b105b005af057f05ae05ad05ac05ab055c05aa05a905a8055805a705a6%N;
    0x1058505d305d205d105c105d005cf059705ad05ce05cd059305cc05cb05ca058f05c905c805c7058c05c60596056b05c5056b05c405c305c205c1056e05c005bf%N;
    0x105e605a605e5055405e405a305e3055105a105e2059e05e105e005df05c005de05c005dd05dc05db05db05da0000059805c605d9056f05d805d705d605d505d4%N;
    0x105f705bb05f605ba05f505b905f4058d05f305b605f2056c05f105f005ef056805ee05ed05ec056405eb058005ea056005cc05ac05e9055c05e805a905e70558%N;
    0x1060305a005f2059f0602059d05ee06010600059905ff059705cc05ce05fe059305fd058f05fc05c805fb058c04450592056705fa043f058e056305f905f805bd%N;
    0x105c605d8061105c5061005d3060f05c2000005bf060e060d060c05bb05cc060b060a05b9060905c8060805b605a10607044505dc059c0606060505db060405da%N;
    0x105ea057e061c055c061b05a9061a0554057205a305a10619060305e2000005df0618059805c6061705c605dc056b06160615056e061405de061305db061205da%N;
    0x10629062805850601060f062706260597062505930624058f0608058c059605bd062305bb058d05b60000062206210620055005f005ef061f058505ed061e061d%N;
    0x1063e063d05c1063c063b063a05dc06390638063706110636063505d4060f05d10634063305ad060d060c0632063106300000062f062e062d05c1062c062b062a%N;
    0x1064b05bd064a05bb064905f0064805a905cc060d064705bb05fb05b605e0064605e00645059805dc05dc0644061805d906430642056f064105d7064005c1063f%N;
    0x1060f064c065c060d065b05bb0618065a065906580650062c065706560655056e065405de065305da065005d8065205d30651060d0650064f064e064d05c3064c%N;
    0x10618066a066905a206680646066706440603060705c60641061106160615063f06660665066406630613063906620661056b0660065f056e065e062c062b065d%N;
    0x100010598%N]);
  (10, [0x1068a0689068806870686068506840683068206810680067f067e067d067c067b067a0679067806770676067506740673067206710670066f066e066d066c066b%N;
    0x106a806a7068a06a6068a06a506a406a306a206a106a0069f069e069d069c069b069a0699069806970696069506940693069206910690068f068e068d068c068b%N;
    0x106c606c506c406c306c206c106c006bf06be06bd06bc06bb06ba06b906b806b706b606b506b406b3069606b206b106b006af06ae06ad06ac06ab06aa06a9068b%N;
    0x106e006df06de06dd06dc06db06da06d906d806d706a806d6068a06d506a806d406bc06d306bc06d206d106d006cf06ce06cd06cc000006cb06ca06c906c806c7%N;
    0x1000006fa000006f9000006f806f706f606c806f506f406f306c406f206f106f006ef06ee06ed06ec06eb06ea06e906e806e706e6000006e506e406e306e206e1%N;
    0x106a807150000071400000713071207110710070f070e070d070c070b070a0709070807070000070607050704070307020701070006a806ff06fe06fd06fc06fb%N;
    0x10000072a0729072806c8072706f4072606c4072506c2072407230722069c07210720071f071e071d071c071b0694071a06de0719071806db06ab0717071606d7%N;
    0x106a807420741074006cf073f0000073e073d073c073b073a073907380737073606cd07350000073406ca0733072c0732073107300703072f072e072d072c072b%N;
    0x1074e070406f10700072906f606c206f0074d074c06a4074b074a0749069c06b5074806e3071c06e1069406df074706db06ab06d90746074506f1074406a80743%N;
    0x10765076407630762073907610760075f06fe075e075d070d06fc070b075c075b06f7075a0759075807570756075507540753075206fc075107500709074f0707%N;
    0x1076b076a076907680710076700000766%N]);
  (9, [0x1078b078a0789078807870786078507840783078207810780077f077e077d077c077b077a0779077807770776077507740773077207710770076f076e076d076c%N;
    0x1000007a6000007a507a407a307a207a107a0079f079e079d079c079b079a0799078b07980789079707960795079407930783079207910790078f078e078d078c%N;
    0x107b907c307c207c107c007bf07be07bd07a207bc07bb07ba07b907b807b707b607b507b407b307b2079607b107b007af07ae07ad07ac07ab07aa07a907a807a7%N;
    0x107d707d60000078a079607d5079407d407d307d207d107d007cf07ce07cd07cc000007cb000007ca07c90000000007c807be07c7000007c607a207c507bb07c4%N;
    0x107c207ee07c007ed000007ec07eb07ea07e907a007e807e707a007e607e507e4000007a307dd07e307e207e107e007df07de07d607dd07dc07db07da07d907d8%N;
    0x107a207fe07bb07fd07b907fc07c207fb07c007fa07b907f907b507f8000007f7078907f6079607f5079407f407ae07f307f207f107aa07f007ef07cc000007ba%N;
    0x10000080f0000080e07eb080d080c080b07c9080a0809080807be08070000080607a208050000080407b9080307c208020000080100000800000007ff%N]);
  (8, [0x1082f082e082d082c082b082a0829082808270826082508240823082208210820081f081e081d081c081b081a0819081808170816081508140813081208110810%N;
    0x10849084800000847084600000845000008440843084208410840083f083e083d082f083c082d083b083a08390838083708270836083508340833083208310830%N;
    0x1086208610857083b08600839085f085e085d085c085b085a085908580857082c08560855085408530000082e085208510850084f084e081e084d084c084b084a%N;
    0x1087d087c0844087b087a08790872087808770876087508740873086b087208710870086f086e086d086c086b083a086a08380869086808670866086508640863%N;
    0x1087e0844%N]);
  (7, [0x1089d0000089c089b089a0899089808970896089508940893089208910890088f088e088d088c088b088a0889088808870886088508840883088208810880087f%N;
    0x108b508b408b308b208b108b008af08ae089c00000000089b089608ad08ac08ab089d08aa08a908a8088e08a708a608a508a4088d08a308a208a108a0089f089e%N;
    0x108bf08be08bd08bc08bb08ba08b908b808b708b6%N]);
  (6, [0x108dd08dc08cf08db08cf08da08d908d808d708d608d508d408d308d208d108d008cf08ce08cd08cc08cb08ca08c908c808c708c608c508c408c308c208c108c0%N;
    0x108e408e308e208e1000008ce08e008df08d308de%N]);
  (5, [0x1000008f908f208f808f708f608f508f4000008f308f208f108f008ef08ee08ed08ec08eb08ea08e908e808e708e608e5%N]);
  (4, [0x109050904090309020901090008ff08fe08fd08fc08fb08fa%N]);
  (3, [0x1090b090a0909090809070906%N]);
  (2, [0x10000090e090d090c%N]);
  (1, [0x10910090f%N]);
  (0, [0x100000911%N])].
Definition invariant := let init := PositiveMap.add 2%positive (Leaf true) (PositiveMap.add 1%positive (Leaf false) (PositiveMap.empty diagram)) in
  let acc := fold_left decode_group groups (3%positive,init) in
  match PositiveMap.find 2323%positive (snd acc) with Some d=>d | None=>Leaf false end.
Lemma handles_moves :
  forallb (fun v => preserves (rules_for nodes pred v true) 0 7 invariant invariant &&
                    preserves (rules_for nodes pred v false) 0 8 invariant invariant) nodes = true.
Proof. vm_compute; reflexivity. Qed.
Definition safe C := reads 0 (flags C nodes) invariant=true.
Lemma empty_safe : safe [].
Proof. vm_compute; reflexivity. Qed.
Lemma root_branch : follow 0 true invariant=Leaf false.
Proof. vm_compute; reflexivity. Qed.
Lemma head_node : nodes = BoardFolding.cell 0 0 :: tl nodes.
Proof. reflexivity. Qed.
Local Opaque invariant nodes.
Lemma omits_root C : safe C -> ~In (BoardFolding.cell 0 0) C.
Proof. unfold safe; rewrite head_node. apply excludes_head; exact root_branch. Qed.
Theorem triangle_six_needs_a_mark ms D :
  gplay (BoardFolding.triangle 6) 8 [] ms 0 D -> ~In (BoardFolding.cell 0 0) D.
Proof. intro G; apply omits_root. exact (zero_preserves nodes pred 7 invariant nodes_nd stored handles_moves [] ms 0 D G eq_refl (Nat.le_0_l _) empty_safe). Qed.
Theorem tree_six_needs_a_mark ms C : gplay (tpreds 6) 8 [] ms 0 C -> ~In 1 C.
Proof.
  intros G root. destruct (BoardFolding.a_tree_play_folds_onto_the_triangle _ _ _ _ _ G) as (ns & W & D & P & L & M & E).
  assert (W=0) by lia; subst W. apply (triangle_six_needs_a_mark _ _ P).
  apply E. exists 1; split; [exact root|reflexivity].
Qed.

End TriangleSix.
Print Assumptions TriangleSix.tree_six_needs_a_mark.

Module ConfinedPlay.
Section Branch.
Variable pred : nat -> list nat.
Variable on_branch : nat -> bool.
Hypothesis contains_inputs : forall v u, on_branch v = true -> In u (pred v) ->
  pred u = [] \/ on_branch u = true.
Definition branch_board := filter on_branch.
Definition branch_trace := filter (fun m => on_branch (sq m)).
Fixpoint branch_marks (ms : list move) : nat :=
  match ms with [] => 0 | Merge v :: rest => (if on_branch v then 1 else 0) + branch_marks rest
                       | _ :: rest => branch_marks rest end.
Lemma filtered_del v C :
  branch_board (del v C) =
  if on_branch v then del v (branch_board C) else branch_board C.
Proof.
  unfold branch_board,del. induction C as [|x C IH].
  - destruct (on_branch v); reflexivity.
  - cbn [filter]. destruct (x =? v) eqn:E; cbn [negb].
    + apply Nat.eqb_eq in E. subst x. rewrite IH. destruct (on_branch v); cbn [filter]; now rewrite ?Nat.eqb_refl.
    + cbn [filter]. rewrite IH. destruct (on_branch x),(on_branch v); cbn [filter]; rewrite ?E; reflexivity.
Qed.
Lemma retained_input v C u :
  on_branch v = true -> In u (pred v) ->
  (covered pred C u <-> covered pred (branch_board C) u).
Proof.
  intros V U. destruct (contains_inputs v u V U) as [S0|P].
  - unfold covered. tauto.
  - unfold covered,branch_board. rewrite filter_In. tauto.
Qed.
Theorem restrict_play cap C ms M D : gplay pred cap C ms M D ->
  gplay pred cap (branch_board C) (branch_trace ms) (branch_marks ms) (branch_board D).
Proof.
  intro G. induction G as [C|C m B w ms M D move rest IH]; [constructor|].
  destruct move as [C v N F ready room|C v V ready|C v V missing].
  - cbn [branch_trace filter sq branch_marks] in *.
    destruct (on_branch v) eqn:V.
    + eapply gplay_cons with (w:=0); [|exact IH].
      unfold branch_board; simpl; rewrite V. constructor; auto.
      * intro H. apply filter_In in H; tauto.
      * intros u U. apply (retained_input v C u V U), ready; assumption.
      * pose proof (filter_length_le on_branch C); lia.
    + unfold branch_board in IH; simpl in IH. rewrite V in IH. exact IH.
  - cbn [branch_trace filter sq branch_marks] in *. rewrite filtered_del in IH.
    destruct (on_branch v) eqn:Bv; [|exact IH].
    eapply gplay_cons with (w:=0); [|exact IH]. constructor.
    + apply filter_In; auto.
    + intros u U. apply (retained_input v C u Bv U), ready; assumption.
  - cbn [branch_trace filter sq branch_marks] in *. rewrite filtered_del in IH.
    destruct (on_branch v) eqn:Bv; [|exact IH].
    eapply gplay_cons with (w:=1); [|exact IH]. constructor.
    + apply filter_In; auto.
    + destruct missing as [u [U H]]. exists u. split; auto.
      intro K. apply H. now apply (retained_input v C u Bv U).
Qed.
Definition next_board (C : list nat) (m : move) :=
  match m with Place v => v::C | Unplace v | Merge v => del v C end.
Fixpoint fits (budget : nat) (C : list nat) (ms : list move) : Prop :=
  match ms with
  | [] => True
  | m :: rest =>
      (match m with Place _ => length C < budget | _ => True end) /\
      fits budget (next_board C m) rest
  end.
Lemma replay_at_smaller_budget cap C ms M D : gplay pred cap C ms M D ->
  forall budget, fits budget C ms -> gplay pred budget C ms M D.
Proof.
  intro G. induction G as [C|C m B w ms M D step rest IH]; intros budget F; [constructor|].
  destruct step; destruct F as [space tail]; econstructor;
    [apply gmstep_place | apply IH | apply gmstep_unplace | apply IH | apply gmstep_merge | apply IH]; auto.
Qed.
Corollary restrict_room cap C ms M D budget :
  gplay pred cap C ms M D -> fits budget (branch_board C) (branch_trace ms) ->
  gplay pred budget (branch_board C) (branch_trace ms) (branch_marks ms) (branch_board D).
Proof. intros G F. exact (replay_at_smaller_budget _ _ _ _ _ (restrict_play _ _ _ _ _ G) _ F). Qed.
End Branch.
Lemma disjoint_spending (left right : nat -> bool)
    (disjoint : forall u, left u = true -> right u = false) ms :
  branch_marks left ms + branch_marks right ms <= branch_marks (fun _ => true) ms.
Proof.
  induction ms as [|[v|v|v] ms IH]; cbn; auto.
  destruct (left v) eqn:L; [rewrite (disjoint v L)|destruct (right v)]; lia.
Qed.
End ConfinedPlay.
Print Assumptions ConfinedPlay.restrict_play.

Print Assumptions ConfinedPlay.restrict_room.
Print Assumptions ConfinedPlay.disjoint_spending.

Module TreeBranch.
Lemma feeders_inside h r (R : 0 < r) v u :
  descb h r v = true -> In u (tpreds h v) ->
  tpreds h u = [] \/ descb h r u = true.
Proof.
  unfold tpreds at 1. destruct ((v =? 0) || (2 ^ S h <=? v)); [contradiction|].
  destruct (v <? 2^h) eqn:V.
  - intros D U. right. apply descb_spec in D as [j [J E]]. apply Nat.ltb_lt in V.
    assert (J' : j < h).
    { destruct (Nat.eq_dec j h) as [->|N]; [rewrite Nat.div_small in E by lia|]; lia. }
    apply descb_spec. exists (S j). split; [lia|].
    assert (Half : u / 2 = v) by (apply half_is; destruct U as [E1|[E1|E1]]; [left; symmetry|right; symmetry|contradiction]; assumption).
    rewrite Nat.pow_succ_r' by lia. rewrite <- Nat.Div0.div_div, Half. exact E.
  - intros _ [<-|H]; [left; reflexivity|contradiction].
Qed.
Theorem play_in_subtree h r cap C ms M D : 0 < r -> gplay (tpreds h) cap C ms M D ->
  gplay (tpreds h) cap (filter (descb h r) C) (ConfinedPlay.branch_trace (descb h r) ms)
    (ConfinedPlay.branch_marks (descb h r) ms) (filter (descb h r) D).
Proof. intros R G. apply ConfinedPlay.restrict_play with (M:=M); [exact (feeders_inside h r R)|exact G]. Qed.
End TreeBranch.
Print Assumptions TreeBranch.play_in_subtree.

Module ReservedBranch.
Section Branch.
Variable pred : nat -> list nat.
Variable branch : nat -> bool.
Hypothesis inputs : forall v u, branch v=true -> In u (pred v) ->
  pred u=[] \/ branch u=true.
Definition outside_count (C:list nat) := length (filter (fun v=>negb (branch v)) C).
Lemma count_split C : length (filter branch C)+outside_count C=length C.
Proof. unfold outside_count. induction C as [|v C IH]; simpl; auto.
  destruct (branch v); simpl; lia.
Qed.

(** Count the places held elsewhere just before each retained placement. *)
Fixpoint reserved k (C:list nat) (ms:list move) : Prop :=
  match ms with
  | [] => True
  | m::rest =>
      (match m with Place v => branch v=true -> k<=outside_count C | _ => True end) /\
      reserved k (ConfinedPlay.next_board C m) rest
  end.

Lemma fits_after_filter cap C ms M D (G:gplay pred cap C ms M D) k :
  reserved k C ms ->
  ConfinedPlay.fits (cap-k) (filter branch C) (ConfinedPlay.branch_trace branch ms).
Proof.
  induction G as [C|C m B w ms M D step rest IH]; [simpl; auto|].
  intros [H T]. destruct step as [C v nonfree fresh ready room|C v held ready|C v held missing].
  - cbn [ConfinedPlay.next_board] in T. specialize (IH T).
    cbn [ConfinedPlay.branch_trace filter sq] in *. destruct (branch v) eqn:V.
    + cbn [ConfinedPlay.fits ConfinedPlay.next_board]. split; auto.
      specialize (H eq_refl). pose proof (count_split C). lia.
    + exact IH.
  - cbn [ConfinedPlay.next_board] in T. specialize (IH T).
    change (ConfinedPlay.fits (cap-k) (ConfinedPlay.branch_board branch (del v C)) (ConfinedPlay.branch_trace branch ms)) in IH.
    rewrite ConfinedPlay.filtered_del in IH.
    cbn [ConfinedPlay.branch_trace filter sq]. destruct (branch v); simpl; auto.
  - cbn [ConfinedPlay.next_board] in T. specialize (IH T).
    change (ConfinedPlay.fits (cap-k) (ConfinedPlay.branch_board branch (del v C)) (ConfinedPlay.branch_trace branch ms)) in IH.
    rewrite ConfinedPlay.filtered_del in IH.
    cbn [ConfinedPlay.branch_trace filter sq]. destruct (branch v); simpl; auto.
Qed.

Theorem held_outside_reduces_room cap C ms M D k :
  gplay pred cap C ms M D -> reserved k C ms ->
  gplay pred (cap-k) (filter branch C) (ConfinedPlay.branch_trace branch ms)
    (ConfinedPlay.branch_marks branch ms) (filter branch D).
Proof. intros G R. eapply ConfinedPlay.restrict_room; [exact inputs|exact G|].
  exact (fits_after_filter _ _ _ _ _ G k R).
Qed.
End Branch.

(** Split a play at the last board failing a decidable test. Includes the
    crossing move, its actual cost, and all boards of the surviving suffix. *)
Fixpoint throughout (good:list nat->bool) (C:list nat) (ms:list move) : Prop :=
  good C=true /\
  match ms with []=>True | m::rest=>throughout good (ConfinedPlay.next_board C m) rest end.

Lemma step_board pred cap C m B w : gmstep pred cap C m B w ->
  ConfinedPlay.next_board C m=B.
Proof. destruct 1; reflexivity. Qed.

Theorem last_bad_board pred cap C ms M D (G:gplay pred cap C ms M D) good :
  good D=true ->
  throughout good C ms \/
  exists before B spent m after_move w tail left_cost,
    ms=before++m::tail /\ M=spent+w+left_cost /\
    gplay pred cap C before spent B /\ good B=false /\
    gmstep pred cap B m after_move w /\
    gplay pred cap after_move tail left_cost D /\ throughout good after_move tail.
Proof.
  intro finish. induction G as [C|C m B w ms M D S0 rest IH].
  - left; simpl; auto.
  - destruct (IH finish) as [all|cut].
    + destruct (good C) eqn:H.
      * left. cbn [throughout]. rewrite (step_board _ _ _ _ _ _ S0). auto.
      * right. exists [],C,0,m,B,w,ms,M. repeat split; auto using gplay_nil.
    + destruct cut as (pre & V & cost & cross & next & toll & tail & rem & E & K & reach &
        bad & move & play & safe).
      right. exists (m::pre),V,(w+cost),cross,next,toll,tail,rem.
      split; [now rewrite E|]. split; [lia|].
      split; [econstructor; eauto|]. auto.
Qed.

Definition both_occupied (left right:nat->bool) (C:list nat) :=
  existsb left C && existsb right C.
Corollary last_empty_cut pred cap ms M D left right :
  gplay pred cap [] ms M D -> both_occupied left right D=true ->
  exists before B spent m next w tail rem,
    ms=before++m::tail /\ M=spent+w+rem /\
    gplay pred cap [] before spent B /\ both_occupied left right B=false /\
    gmstep pred cap B m next w /\ gplay pred cap next tail rem D /\
    throughout (both_occupied left right) next tail.
Proof.
  intros G End. destruct (last_bad_board _ _ _ _ _ _ G _ End) as [H|H]; auto.
  destruct ms; simpl in H; destruct H; discriminate.
Qed.
End ReservedBranch.
Print Assumptions ReservedBranch.held_outside_reduces_room.
Print Assumptions ReservedBranch.last_empty_cut.

From Coq Require Import PArith.
Module TreeSymmetry.
Section Relabel.
Variable pred:nat->list nat.
Variable f:nat->nat.
Hypothesis undo : forall v,f (f v)=v.
Hypothesis edge : forall v u, In u (pred v) -> In (f u) (pred (f v)).
Lemma inj x y : f x=f y -> x=y.
Proof. intro H. rewrite <- (undo x), <- (undo y),H. reflexivity. Qed.
Lemma image_in C v : In (f v) (map f C) <-> In v C.
Proof. rewrite in_map_iff. split; [intros [w [E I]]; apply inj in E; congruence|intro I; exists v; auto]. Qed.
Lemma free v : pred v=[] <-> pred (f v)=[].
Proof.
  assert (one : forall x, pred x=[] -> pred (f x)=[]).
  { intros x X. destruct (pred (f x)) as [|u us] eqn:U; auto.
    assert (I:In u (pred (f x))) by (rewrite U; left; reflexivity).
    apply edge in I. rewrite undo,X in I. contradiction. }
  split; auto. intro H; apply one in H. now rewrite undo in H.
Qed.
Lemma covering C v : covered pred (map f C) (f v) <-> covered pred C v.
Proof. unfold covered. rewrite image_in, <- free. tauto. Qed.
Lemma map_del C v : map f (del v C)=del (f v) (map f C).
Proof.
  unfold del. induction C as [|u us IH]; simpl; auto.
  destruct (Nat.eq_dec u v) as [->|D]; [rewrite !Nat.eqb_refl; auto|].
  rewrite (proj2 (Nat.eqb_neq u v) D),
    (proj2 (Nat.eqb_neq (f u) (f v)) ltac:(intro E; apply D,inj,E)). simpl. now rewrite IH.
Qed.
Definition rename_move m :=
  match m with Place v=>Place (f v) | Unplace v=>Unplace (f v) | Merge v=>Merge (f v) end.
Lemma ready C v : (forall u,In u (pred v)->covered pred C u) ->
  forall j,In j (pred (f v))->covered pred (map f C) j.
Proof.
  intros R j J. apply edge in J. rewrite undo in J.
  specialize (R _ J). apply covering in R. now rewrite undo in R.
Qed.
Lemma rename_step cap C m D w : gmstep pred cap C m D w ->
  gmstep pred cap (map f C) (rename_move m) (map f D) w.
Proof.
  intro G. destruct G as [C v N V R L|C v V R|C v V [u [U X]]]; cbn [rename_move map]; rewrite ?map_del.
  - constructor; [now rewrite <-free|now rewrite image_in|apply ready; assumption|now rewrite map_length].
  - constructor; [now rewrite image_in|apply ready; assumption].
  - constructor; [now rewrite image_in|]. exists (f u). split; [auto|now rewrite covering].
Qed.
Theorem rename_play cap C ms M D : gplay pred cap C ms M D ->
  gplay pred cap (map f C) (map rename_move ms) M (map f D).
Proof. induction 1; simpl; [constructor|econstructor; [apply rename_step; eassumption|eassumption]]. Qed.
End Relabel.

(** Binary addresses start with 1 at the root. Flip the first left/right
    choice below r, leaving the rest of the address unchanged. *)
Fixpoint flip (r v:positive) :=
  match v with
  | xH=>xH
  | xO parent=>if Pos.eqb parent r then xI parent else xO (flip r parent)
  | xI parent=>if Pos.eqb parent r then xO parent else xI (flip r parent)
  end.
Definition bound h := 2^(S h).
Definition swap h r v :=
  if (v=?0) || (bound h<=?v) then v else Pos.to_nat (flip (Pos.of_nat r) (Pos.of_nat v)).
Definition valid h r :=
  forallb (fun v=>
    (swap h r (swap h r v)=?v) &&
    forallb (fun u=>memb (swap h r u) (tpreds h (swap h r v))) (tpreds h v))
    (seq 0 (bound h)).
Lemma valid_swap h r : valid h r=true ->
  (forall v,swap h r (swap h r v)=v) /\
  forall v u, In u (tpreds h v) -> In (swap h r u) (tpreds h (swap h r v)).
Proof.
  intro H. unfold valid in H. rewrite forallb_forall in H.
  assert (outside : forall v, bound h<=v -> swap h r v=v).
  { intros v V. unfold swap. rewrite (proj2 (Nat.leb_le _ _) V),orb_true_r. reflexivity. }
  split.
  - intro v. destruct (Nat.lt_ge_cases v (bound h)) as [V|V].
    + specialize (H v ltac:(apply in_seq; lia)). apply andb_true_iff in H as [E _].
      now apply Nat.eqb_eq.
    + now rewrite !(outside v V).
  - intros v u U. destruct (Nat.lt_ge_cases v (bound h)) as [V|V].
    + specialize (H v ltac:(apply in_seq; lia)). apply andb_true_iff in H as [_ H].
      apply forallb_forall with (x:=u) in H; auto. now apply memb_spec.
    + unfold tpreds in U. change (2^S h) with (bound h) in U.
      rewrite (proj2 (Nat.leb_le _ _) V),orb_true_r in U. contradiction.
Qed.
Definition all_swaps h := forallb (valid h) (seq 1 (2^h-1)).
Lemma swaps_at_five : all_swaps 5=true. Proof. vm_compute; reflexivity. Qed.
Lemma swaps_at_six : all_swaps 6=true. Proof. vm_compute; reflexivity. Qed.
Theorem tree_swap_preserves_play h r cap C ms M D :
  (h=5 \/ h=6) -> 1<=r<2^h -> gplay (tpreds h) cap C ms M D ->
  gplay (tpreds h) cap (map (swap h r) C) (map (rename_move (swap h r)) ms) M (map (swap h r) D) /\
  length (map (rename_move (swap h r)) ms)=length ms /\
  length (map (swap h r) D)=length D /\ (In 1 (map (swap h r) D) <-> In 1 D).
Proof.
  intros heights R G. assert (all:all_swaps h=true) by (destruct heights as [->| ->]; [exact swaps_at_five|exact swaps_at_six]).
  unfold all_swaps in all. apply forallb_forall with (x:=r) in all; [|apply in_seq; lia].
  destruct (valid_swap _ _ all) as [undo edges]. split.
  - exact (rename_play _ _ undo edges _ _ _ _ _ G).
  - rewrite !map_length. split; [reflexivity|]. split; [reflexivity|].
    assert (root : swap h r 1=1) by (destruct heights as [->| ->]; reflexivity).
    rewrite <- root at 1. apply image_in,undo.
Qed.
End TreeSymmetry.
Print Assumptions TreeSymmetry.tree_swap_preserves_play.

Import ListNotations TriangleFive TriangleClock.
Module CleanClockCertificate.
Section Graph.
Variable nodes : list nat.
Variable pred : nat->list nat.
Variable cap : nat.
Variable pot : value_tree.
Hypothesis distinct : NoDup nodes.
Hypothesis stored : forall x,In x nodes->pred x<>[].
Definition valid := forallb (fun v =>
  check_price (rules_for nodes pred v true) 0 cap 1 pot pot &&
  check_price (rules_for nodes pred v false) 0 (S cap) 1 pot pot) nodes.
Definition cost C := value 0 (flags C nodes) pot.
Lemma free_move C m D : valid=true -> gmstep pred (S cap) C m D 0 -> length C<=S cap ->
  cost C<=1+cost D.
Proof.
  intros H G space. unfold valid in H; rewrite forallb_forall in H. unfold cost.
  inversion G as [C0 v N V R L|C0 v V R|]; subst.
  - destruct (in_dec Nat.eq_dec v nodes) as [X|X].
    + specialize (H v X). apply andb_true_iff in H as [H _].
      eapply price_sound; [eapply (set_flags nodes pred C (v::C) v true);
        [exact stored|exact R|now apply memb_false|apply memb_spec; left; reflexivity|apply add_member]|exact H|].
      pose proof (flags_space nodes distinct C); lia.
    + rewrite (outside_on _ _ _ _ X (add_member C v)); lia.
  - destruct (in_dec Nat.eq_dec v nodes) as [X|X].
    + specialize (H v X); apply andb_true_iff in H as [_ H].
      eapply price_sound; [eapply (set_flags nodes pred C (del v C) v false);
        [exact stored|exact R|now apply memb_spec|apply memb_false; intro I; apply in_del in I; tauto|apply lift_member]|exact H|].
      pose proof (flags_space nodes distinct C); lia.
    + rewrite (outside_on _ _ _ _ X (lift_member C v)); lia.
Qed.
Theorem along C ms M D : valid=true -> gplay pred (S cap) C ms M D -> M=0 ->
  length C<=S cap -> cost C<=length ms+cost D.
Proof.
  intros V G. induction G; intros Z B; simpl; [lia|].
  assert (w=0 /\ M=0) as [-> ->] by lia. pose proof (free_move _ _ _ V H B).
  assert (length C1<=S cap) by (inversion H; subst; simpl; try lia; pose proof (del_length_le v C); lia).
  specialize (IHG eq_refl H1); lia.
Qed.
End Graph.
Theorem from_empty ns g graph cap pot start :
  NoDup (g::ns) -> (forall x, In x (g::ns) -> graph x<>[]) ->
  valid (g::ns) graph cap pot=true -> value 0 (flags [] (g::ns)) pot=start ->
  descend 0 true pot=Value 0 ->
  forall ms D, gplay graph (S cap) [] ms 0 D -> In g D -> start<=length ms.
Proof.
  intros nd stored valid0 init goal ms D G I.
  pose proof (along (g::ns) graph cap pot nd stored [] ms 0 D valid0 G eq_refl (Nat.le_0_l _)) as P.
  unfold cost in P. rewrite init,(read_head_goal ns D g pot goal I) in P. lia.
Qed.
End CleanClockCertificate.
Module TreeThreeClock.
Definition nodes:=seq 1 15.
Definition pred:=tpreds 3.

Definition table : list (nat * list N) := [
  (14, [0x10016001500150016001800190016001700170018001700160018001700190018001a0019001b001a001c001b001d001c0019001a001a001b001b001c001c001d%N;
    0x100140015001100100013001200120011000e000f0012001300110012000f001000100011000a0009000b000a000c000b0010000f000f000e000e000d000d000c%N;
    0x10002000100080009000700080005000600060007000d000e0009000a0004000300030002000c000d000a000b000b000c00060005000700060009000800080007%N]);
  (13, [0x10039003b003a00390018003700340035003700380036003700350036001a0035001c003300330034001c002e00320033002e0032003100300030002f002f002e%N;
    0x1000c004200420043000e003f003e0042004100400040003f003f003e0033002f001d00320032002e0018003b0016003d003a0038003c003a001a0030003b0031%N;
    0x10008004e004e00500044004f004f004e0016003a004d003c0012004a004a004c004b004a001000410010004500490046001200480045004700460045000a0044%N;
    0x1004100460045004c0008005c0059005b005a0059000e004900540058000a00530052005400440057005700530004005600560055000c00540053005200060051%N;
    0x10002005d005d0001%N]);
  (12, [0x1006d006c001a00650018006600660064006b00670067006a0069006800680067001a0066001c0065006500640063006100610062005e00610060005f005f005e%N;
    0x1001d00610061005e0018006b006b006900660067006700680064006a006a0067001800730016006b006b006c0072007100710070001c006f006f006e006e006d%N;
    0x1000c007d007d007c007b00770077007a007900780078007700160072001d0075001c001d006300760065007500750074001c0063001d00630063005f00650061%N;
    0x1008d008c007e008b008b008a00160089001400720072008800100087000e00840084008600860085001000840012008300830082008100800080007f000a007e%N;
    0x1000e0098000c0090009000970096008f008f0095009400930093008f0004009200920091000c007b000a007d007d0077000e00900090008f0006008e0008008d%N;
    0x1009e0001000e007b0012008100100083008700800084009d0084009c009c007f000a009b009b009a009a00990008007e0006008d008d008b008e008c008c008a%N;
    0x10002009f009f009e%N]);
  (11, [0x1001800b700b600b500b400b3001c00b200b200b100b100b000b000af001a00ae00ad00ac00ab00aa00a900a8001a00a700a600a500a400a300a000a200a100a0%N;
    0x1001d00c8001c00c700ae00c500c300c600c500c4001d00c2001c00c300c200c100a600c000bf00be001800bd00bd00bc00a700bb00bb00ba00a500b900b900b8%N;
    0x100de00dd001600dc00db00da001000d900d800d700d700d6001200d4001000d500d400d300d200d1000a00d000cf00ce00cd00cc00cb00ca001600c9001c00a6%N;
    0x100f300f200f100f0000e00ef00ee00ed00ec00eb00ea00e9000400e800e800e7000c00e600e500e4000e00e300e300e2000600e1000800e000e000df00d000de%N;
    0x10002010101010100010000ff000e00fe000c00cf00fe00cd001200fd001000fc00d900fb00d500fa00f900f8000a00f700f700f600f600f5000800f4%N]);
  (10, [0x101130112001a0111011101100110010f001c010e010e010d010d010c010c010b001c010a010a0109010901080108010701060105010501040104010301030102%N;
    0x1001a012201220121001d0120011b011f010e011e011e011d001d011c001c011b011b011a010a0119011901180018011701170116010601150115011401050113%N;
    0x101230116001c0122001d0121011b011e0120011f011f011d001d011b011b0119011c011a011a01180018010601170115011501130116011401140112001c001d%N;
    0x10130012f0010012e012e012d012a012d012d012c0010012a0010012b012b0129012a012901290128000a01270127012601260125012501240016012300160117%N;
    0x1013b013a0008012700060134013401320135013301330131000e013901390138000e013701370136000601350008013401340133012701320132013100180130%N;
    0x10012014a0010014901490148013f014701470146000a01450145014401440143000a014201420141014101400010013f013f013e013e013d013d013c0004013b%N;
    0x1000201500150014f014f014e00140123000c014c000e014d014d014b0012014901490147014a014801480146000c014d000a014c014c014b%N]);
  (9, [0x101670166016501640163016201610160001a015f015f015e015e015d015c015b015b015a015a0159015801570157015601560155015401530153015201520151%N;
    0x1001c015c017a017d017c017b001c0158017a017901780177017601540175017401730172001c01710170016f001d016e0169016d016c016b001d016a01690168%N;
    0x101910190018f018e018d018c0010018b018a018901880187018601850185018401840183016e017c016a0178001601820181016401800173001c017f001d017e%N;
    0x101a501a401a401a301a301a2000401a101a101a00008019f019e019d019c019b000e019a019a0199000e01980198019700060196019501940193019200180191%N;
    0x1000c01ba01b901b8001001a501b701b601b501b4000c01b301b201b1001201b001af01ae01ad01ac000a01ab01ab01aa01aa01a9000a01a801a801a701a701a6%N;
    0x1000201be01be01bd01bd01bc01bb0180%N]);
  (8, [0x1001d01d501d501d401d301d201d201d101d001cf01cf01ce01cd01cc01cc01cb01ca01c901c901c801c701c601c601c501c401c301c301c201c101c001c001bf%N;
    0x101e801e701e701e6001d01d301d301e5001d01d001d001e401e301e201e201e1001a01e001e001df01de01dd01dd01dc01db01da01da01d901d801d701d701d6%N;
    0x101fb01fa001c001d01f901f801f801f7000e01f601f601f5000e01f401f401f301f201f101f101f0001801ef01ef01ee01eb01ed01ed01ec01eb01ea01ea01e9%N;
    0x101e3020f000a020e020e020d020c020b020b020a000e0209020902080207020602060205020402030203020202010200020001ff01fe01fd01fd01fc000401fb%N;
    0x1000202120212021102110210001401e3%N]);
  (7, [0x1023202310230022f022e022d022c022b022a0229022802270226022502240223022202210220021f021e021d021c021b021a0219021802170216021502140213%N;
    0x1024f024e024d024c024b024a02490248024702460245024402430242001c02410240023f001d0222023e023d023c023b023a0239023802370236023502340233%N;
    0x1000202560256025502550254001d0230001d022e0253025202510250%N]);
  (6, [0x102720271001d0270026f026c026b026e026d026c026b026a0269026802670266001d026502640263026202610260025f025e025d025c025b025a025902580257%N;
    0x1001d027d027d027c027c027b001d027a02790278001d027702770276001d02750275027402700273%N]);
  (5, [0x1001d0297029702960296029502940293029202910290028f028e028d001d028c028b028a0289028802870286028502840283028202810280027f027e%N]);
  (4, [0x102a602a502a502a402a302a202a102a0029f029e029d029c029b029a02990298%N]);
  (3, [0x102ae02ad02ac02ab02aa02a902a802a7%N]);
  (2, [0x102b202b102b002af%N]);
  (1, [0x102b402b3%N]);
  (0, [0x1000002b5%N])].
Definition potential := lookup (fold_left group table leaves) 694%N.
Lemma checks : CleanClockCertificate.valid nodes pred 4 potential=true.
Proof. vm_compute; reflexivity. Qed.
Lemma initial : value 0 (flags [] nodes) potential=29.
Proof. vm_compute; reflexivity. Qed.
Lemma goal : descend 0 true potential=Value 0.
Proof. vm_compute; reflexivity. Qed.
Local Opaque potential.
Lemma non_sources v : In v nodes->pred v<>[].
Proof.
  unfold nodes,pred; rewrite in_seq; intro V; unfold tpreds.
  assert (v<>0) by lia. rewrite (proj2 (Nat.eqb_neq _ _) H).
  change (2^S 3) with 16. rewrite (proj2 (Nat.leb_gt 16 v) ltac:(lia)).
  simpl. destruct (v<?8); discriminate.
Qed.
Theorem five_penny_clean_floor ms D : gplay pred 5 [] ms 0 D -> In 1 D -> 29<=length ms.
Proof.
  exact (CleanClockCertificate.from_empty (seq 2 14) 1 pred 4 potential 29
    (seq_NoDup 15 1) non_sources checks initial goal ms D).
Qed.
Theorem height_three_fastest_room sp ms D :
  gplay (tpreds 3) sp [] ms 0 D -> In 1 D -> length ms+sp=30 -> 6<=sp.
Proof.
  intros G R T. assert (V:gvisits (tpreds 3) sp ms 1).
  { exists ms,[],0,D. rewrite app_nil_r; auto. }
  pose proof (the_fastest_pace_with_no_marks_needs_this_much_room 3 sp ms D G V) as floor.
  assert (length ms+sp=2*(2^(3+1)-1)) as E by (change (length ms+sp=30); auto).
  specialize (floor E). cbn in floor. destruct (Nat.eq_dec sp 5) as [->|N]; [|nia].
  pose proof (five_penny_clean_floor _ _ G R); lia.
Qed.
Theorem height_three_fastest_needs_mark ms M D :
  gplay (tpreds 3) 5 [] ms M D -> In 1 D -> length ms=25 -> 1<=M.
Proof. intros G R T. destruct M; [pose proof (five_penny_clean_floor _ _ G R); lia|lia]. Qed.
End TreeThreeClock.
Print Assumptions TreeThreeClock.five_penny_clean_floor.
Print Assumptions TreeThreeClock.height_three_fastest_room.
Print Assumptions TreeThreeClock.height_three_fastest_needs_mark.

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Module LastPenny.
Section Ambient.
Variable h:nat.
Local Arguments Nat.mul : simpl never.
Lemma treach_refl room B : treach h room B B 0.
Proof. intros C _ E. exists [],C; split; [constructor|simpl;auto]. Qed.
(** Allow a marked lift and retain the freedom to reorder a board. *)
Definition play room C D budget := forall C0, NoDup C0 -> sameb C0 C ->
  exists ms D0 w, gplay (tpreds h) room C0 ms w D0 /\ w<=budget /\ sameb D0 D.
Lemma free room C D t : treach h room C D t -> play room C D 0.
Proof. intros H C0 N E. destruct (H C0 N E) as (ms & D0 & G & _ & U).
  exists ms,D0,0; auto. Qed.
Lemma join room C D E m n : play room C D m -> play room D E n -> play room C E (m+n).
Proof. intros P Q C0 N V. destruct (P C0 N V) as (p&B&w&G&W&I).
  destruct (Q B (gplay_nodup _ _ _ _ _ _ G N) I) as (q&Y&z&H&Z&End).
  exists (p++q),Y,(w+z). split; [eapply gplay_join; eauto|]. split; [lia|auto].
Qed.
Lemma relax room C D m n : play room C D m -> m<=n -> play room C D n.
Proof. intros P L C0 N V. destruct (P C0 N V) as (p&B&w&G&W&I); exists p,B,w; intuition lia. Qed.
Lemma target room C D E m : sameb D E -> play room C D m -> play room C E m.
Proof. intros EQ P C0 N V. destruct (P C0 N V) as (p&B&w&G&W&I); exists p,B,w.
  split; auto. split; auto. eapply sameb_trans; eauto. Qed.
Lemma discard room C v : In v C -> play room C (del v C) 1.
Proof.
  intros V C0 N EQ. assert (I:In v C0) by (apply EQ; auto).
  assert (D:sameb (del v C0) (del v C)) by (intro x; rewrite !in_del,(EQ x); tauto).
  destruct (forallb (fun u=>match tpreds h u with []=>true | _=>memb u C0 end) (tpreds h v)) eqn:ready.
  - exists [Unplace v],(del v C0),0. split; [apply gplay_single; constructor; auto|auto].
    intros u U. apply forallb_forall with (x:=u) in ready; auto.
    unfold covered. destruct (tpreds h u); [auto|right; now apply memb_spec].
  - apply Bool.not_true_iff_false in ready. rewrite forallb_forall in ready.
    assert (missing:exists u, In u (tpreds h v) /\ ~covered (tpreds h) C0 u).
    { clear -ready. induction (tpreds h v) as [|x xs IH]; [exfalso; apply ready; intros ? []|].
      destruct (tpreds h x) eqn:F.
      - destruct IH as (u&U&H); [intro all; apply ready; intros y [<-|Y]; [now rewrite F|auto]|exists u; simpl; auto].
      - destruct (memb x C0) eqn:M.
        + destruct IH as (u&U&H); [intro all; apply ready; intros y [<-|Y]; [now rewrite F,M|auto]|exists u; simpl; auto].
        + exists x. split; [left;reflexivity|]. unfold covered. rewrite F. apply memb_false in M. intuition discriminate. }
    exists [Merge v],(del v C0),1. split; [|auto].
    change 1 with (1+0). econstructor; [constructor; eauto|constructor].
Qed.

(** A deterministic list of checkpoints for a free climb with p available
    pennies. The list depends only on the spine, not on its surrounding board. *)
Fixpoint stops p n c : list nat :=
 match p with
 | 0=>[]
 | S q=> if n=?0 then [] else if n<=?2^q then [c] else
     stops q (n-2^q) c ++ [rspine (n-2^q) c]
 end.
Lemma stops_ge p n c x : In x (stops p n c) -> c<=x.
Proof.
  revert n; induction p; simpl; [contradiction|]. intros n.
  destruct (n=?0); [contradiction|]. destruct (n<=?2^p); [simpl; intuition lia|].
  rewrite in_app_iff. intros [I|[<-|[]]]; [eapply IHp; eauto|apply rspine_le].
Qed.
Lemma stops_root p n c : 0<n<2^p -> In c (stops p n c).
Proof.
  revert n; induction p; intros n H; [simpl in H; lia|].
  cbn [stops]. rewrite (proj2 (Nat.eqb_neq n 0) ltac:(lia)).
  destruct (n<=?2^p) eqn:L; [simpl;auto|apply in_or_app; left; apply IHp].
  apply Nat.leb_gt in L. rewrite Nat.pow_succ_r' in H; lia.
Qed.
Lemma stops_size p n c : length(stops p n c)<=p /\
  (n+1<2^p -> length(stops p n c)<p \/ p=0).
Proof.
  revert n; induction p; intro n; cbn [stops]; [simpl;lia|].
  destruct (n=?0) eqn:Z; [simpl;lia|]. apply Nat.eqb_neq in Z.
  destruct (n<=?2^p) eqn:L.
  - simpl. split; [lia|]. intros H. destruct p; [simpl in H;lia|lia].
  - apply Nat.leb_gt in L. rewrite app_length. simpl length. destruct (IHp (n-2^p)) as [B T].
    split; [lia|]. rewrite Nat.pow_succ_r'. intro H. destruct (T ltac:(lia)) as [X| ->]; [lia|simpl in *;lia].
Qed.
Theorem climb_free p n c B room : n<2^p -> chain_ok h n c B -> tidy h B ->
  length B+p<=room -> exists t, treach h room B (stops p n c++B) t.
Proof.
  revert n c B room. induction p; intros n c B room bound chain good space.
  - change (n<1) in bound. cbn [stops app]. exists 0. apply treach_refl.
  - cbn [stops]. destruct (n=?0) eqn:Z; [simpl;exists 0; apply treach_refl|].
    apply Nat.eqb_neq in Z. destruct (n<=?2^p) eqn:L.
    + apply Nat.leb_le in L. exists (3^p). apply (bennett_chain h p n); auto; lia.
    + apply Nat.leb_gt in L. set (a:=n-2^p). assert (E:a+2^p=n) by (unfold a;lia).
      assert (K:chain_ok h (a+2^p) c B) by (rewrite E; auto).
      pose proof (chain_ok_lower h (2^p) a c B K) as Base.
      set (b:=rspine a c) in *. pose proof (chain_ok_upper h (2^p) a c B K) as Upper. fold b in Upper.
      assert (positive:1<=2^p) by (pose proof (Nat.pow_nonzero 2 p ltac:(lia));lia).
      destruct (chain_ok_top h (2^p) b B positive Base) as [fresh inner].
      assert (TB:tidy h (b::B)) by (apply tidy_cons; auto; apply (stored_inner h b inner)).
      destruct (IHp a c (b::B) room) as [t P]; auto; try (simpl;lia).
      * unfold a. rewrite Nat.pow_succ_r' in bound; lia.
      * exists (3^p+t). rewrite <-app_assoc. simpl. eapply treach_trans; [|exact P].
        apply (bennett_chain h p (2^p)); auto; lia.
Qed.

Lemma spine_append m v C : spineB m v C=spineB m v []++C.
Proof.
  assert (F:forall w A B, spineB m w (A++B)=spineB m w A++B).
  { induction m; intros; simpl; auto. apply (IHm _ (_::_)). }
  exact (F v [] C).
Qed.
Definition spare_hit j slots := forall v, at_level h j v ->
  exists extras, In v extras /\ (forall x,In x extras -> v<=x) /\ length extras<slots /\
    forall room C, tidy h C -> clear_of j v C -> length C+slots<=room ->
      exists t, treach h room C (extras++C) t.
Lemma prepared_hit k d m p T Tk :
  k+d=S p -> 0<p -> m+1<2^p ->
  level_clean h k (k+d) Tk ->
  (forall i,k<=i<k+m -> level_clean h i (i+d+1) (T i)) ->
  spare_hit (k+m) (k+m+d).
Proof.
  intros slots pos bound base clean v level.
  exists (stops p m v ++ spineB m v []). split.
  - destruct m; [apply in_or_app;right; simpl;auto|].
    apply in_or_app; left; apply stops_root; lia.
  - split.
    + intros x X. apply in_app_iff in X as [X|X]; [eapply stops_ge;eauto|].
      destruct (spineB_new m v [] x X) as [[]|G]; auto.
    + split.
      * assert (empty:tidy h []) by (split; [constructor|intros x []]).
        destruct (spine_board h k m v [] level empty ltac:(intros x [])) as [_ [L _]].
        pose proof (stops_size p m v) as [_ size]. specialize (size bound). rewrite app_length,L; simpl; lia.
      * intros room C good apart space.
        pose proof (spine_down h k d T Tk base m clean v room C level good apart space) as prep.
        destruct (spine_board h k m v C level good apart) as [tid [L chain]].
        destruct (climb_free p m v (spineB m v C) room ltac:(lia) chain tid ltac:(lia)) as [t H].
        exists (tsum T k m+Tk+t). rewrite <-app_assoc, <-spine_append.
        eapply treach_trans; eauto.
Qed.
Lemma small_right : spare_hit 3 5.
Proof.
  apply (prepared_hit 1 2 2 2 small_T 5); try (simpl;lia); [apply height_one|].
  intros i I. destruct (Nat.eq_dec i 1) as [->|N].
  - eapply clean_more; [apply height_one|lia|simpl;lia].
  - replace (i+2+1) with (i+3) by lia; apply small_levels; lia.
Qed.
Lemma tall_right j : 5<=j<=131 -> spare_hit j (j+3).
Proof.
  intros bounds. set (m:=j-5). assert (E:j=5+m) by (unfold m;lia).
  rewrite E. apply (prepared_hit 5 3 m 7 big_T 595); try (unfold m; simpl;lia).
  - apply (small_levels h 5);lia.
  - intros i I. replace (i+3+1) with (i+4) by lia. apply (tall_levels h 128); unfold m in *; lia.
Qed.
Definition clean_with j slots budget := forall v, at_level h j v ->
  forall room C, tidy h C -> clear_of j v C -> length C+slots<=room -> play room C (v::C) budget.
Lemma one_mark_clean j slots t :
  level_clean h j (S slots) t -> spare_hit j slots -> clean_with (S j) (S slots) 1.
Proof.
  intros left right v level room C good apart space.
  destruct (frame_step h j v C level good apart) as (A&B&inner&fresh&clr&tid&off).
  destruct (frame_top h j v C level good apart) as (top&_&_&offtop).
  destruct (right _ B) as (extra&root&large&size&reach).
  assert (leftin:~In (2*v) C).
  { intro I. specialize (clr _ I). rewrite descb_self in clr; discriminate. }
  assert (off':clear_of j (2*v+1) (v::C)).
  { intros x X. apply offtop; now right. }
  destruct (reach room (2*v::C) tid off ltac:(simpl;lia)) as [t1 P].
  destruct (reach room (v::C) top off' ltac:(simpl;lia)) as [t2 Q].
  apply treach_back in Q; [|exact top|simpl;lia].
  set (old:=extra++(2*v)::C).
  assert (R:treach h room old (v::old) 1).
  { apply treach_place.
    - apply (stored_inner h v inner).
    - unfold old; rewrite in_app_iff; intros [X|[E|I]]; [specialize (large _ X);lia|lia|auto].
    - intros u U. destruct (stored_inner h v inner) as [_ F]. rewrite F in U.
      right; unfold old; apply in_or_app. destruct U as [<-|[<-|[]]]; simpl;auto.
    - unfold old; rewrite app_length; simpl; lia. }
  assert (E:sameb (del (2*v) (v::old)) (extra++v::C)).
  { intro x. unfold old. rewrite in_del; simpl. rewrite !in_app_iff; simpl.
    assert (In x extra -> x<>2*v) by (intros X; specialize (large _ X);lia).
    assert (In x C -> x<>2*v) by congruence. intuition lia. }
  pose proof (discard room (v::old) (2*v) ltac:(right;unfold old;apply in_or_app;right;left;auto)) as lift.
  pose proof (target _ _ _ _ _ E lift) as marked.
  pose proof (free _ _ _ _ (left _ A _ _ good clr space)) as L.
  eapply relax; [|instantiate (1:=0+0+0+1+0);lia].
  eapply join; [|eapply free;exact Q]. eapply join; [|exact marked].
  eapply join; [|eapply free;exact R]. eapply join; [exact L|eapply free;exact P].
Qed.
Theorem clean_four_one_mark : clean_with 4 6 1.
Proof. apply (one_mark_clean 3 5 (small_T 3)); [apply (small_levels h 3);lia|exact small_right]. Qed.
Theorem clean_through_132 j : 6<=j<=132 -> clean_with j (j+3) 1.
Proof.
  destruct j as [|i]; [lia|]. intro I. apply (one_mark_clean i (i+3) (big_T i)).
  - replace (S (i+3)) with (i+4) by lia. apply (tall_levels h 128);lia.
  - apply tall_right;lia.
Qed.


Lemma spine_marked m c C room :
  4+m<=133 -> at_level h (4+m) c -> tidy h C -> clear_of (4+m) c C ->
  length C+(4+m+2)<=room -> play room C (spineB m c C) (1+(m-2)).
Proof.
  revert c C room. induction m; intros c C room range level good apart space.
  - cbn [spineB]. eapply clean_four_one_mark; eauto.
  - replace (4+S m) with (S (4+m)) in level,apart by lia.
    destruct (frame_step h (4+m) c C level good apart) as (A&B&inner&fresh&clr&tid&off).
    assert (head:play room C (2*c::C) (if m<?2 then 0 else 1)).
    { destruct (m<?2) eqn:small.
      - apply Nat.ltb_lt in small. eapply free. apply (small_levels h (4+m) ltac:(lia) _ A); auto;lia.
      - apply Nat.ltb_ge in small. eapply clean_through_132; eauto;lia. }
    cbn [spineB]. eapply relax.
    + eapply join; [exact head|apply IHm; auto; simpl;lia].
    + destruct (m<?2) eqn:small; [apply Nat.ltb_lt in small|apply Nat.ltb_ge in small];lia.
Qed.
Lemma reach_39 m c B room :
  31<m<=39 -> chain_ok h m c B -> tidy h B -> length B+5<=room ->
  exists D, In c D /\ play room B D 1.
Proof.
  intros M K good space. set (a:=m-24). set (z:=rspine (a+8) c). set (y:=rspine a c).
  assert (K1:chain_ok h ((a+8)+16) c B) by (replace (a+8+16) with m by (unfold a;lia);auto).
  pose proof (chain_ok_lower h 16 (a+8) c B K1) as bottom. fold z in bottom.
  pose proof (chain_ok_upper h 16 (a+8) c B K1) as middle. fold z in middle.
  pose proof (chain_ok_lower h 8 a c (z::B) middle) as eight. fold y in eight.
  assert (K2:chain_ok h (a+24) c B) by (replace (a+24) with m by (unfold a;lia);auto).
  pose proof (chain_ok_upper h 24 a c B K2) as top. fold y in top.
  destruct (chain_ok_top h 16 z B ltac:(lia) bottom) as [bareZ innerZ].
  destruct (chain_ok_top h 8 y (z::B) ltac:(lia) eight) as [bareY innerY].
  assert (gz:tidy h (z::B)) by (apply tidy_cons;auto;apply (stored_inner h z innerZ)).
  assert (gy:tidy h (y::B)).
  { apply tidy_cons; [auto|intro I;apply bareY;right;auto|apply (stored_inner h y innerY)]. }
  pose proof (bennett_chain h 4 16 ltac:(simpl;lia) room z B bottom good space) as P.
  pose proof (bennett_chain h 3 8 ltac:(simpl;lia) room y (z::B) eight gz ltac:(simpl;lia)) as Q.
  assert (E:sameb (del z (y::z::B)) (y::B)).
  { intro x. rewrite in_del. cbn [In].
    assert (z<>y) by (intro H;apply bareY;left;auto).
    assert (In x B -> x<>z) by congruence. intuition congruence. }
  pose proof (discard room (y::z::B) z ltac:(simpl;auto)) as mark.
  pose proof (target _ _ _ _ _ E mark) as drop.
  destruct (climb_free 4 a c (y::B) room ltac:(unfold a;simpl;lia) top gy ltac:(simpl;lia)) as [t R].
  exists (stops 4 a c++y::B). split.
  - apply in_or_app;left;apply stops_root;unfold a;simpl;lia.
  - change 1 with (0+0+1+0). eapply join; [|eapply free;exact R].
    eapply join; [|exact drop]. eapply join; eapply free; eassumption.
Qed.
Theorem last_penny_constructions :
  6<=h<=43 ->
  exists ms D w, gplay (tpreds h) (h+2) [] ms w D /\ In 1 D /\
    w <= (if h<=?35 then h-5 else h-4).
Proof.
  intro range. set (m:=h-4). assert (E:4+m=h) by (unfold m;lia).
  assert (level:at_level h (4+m) 1) by (rewrite E; apply root_level).
  assert (good:tidy h []) by (split;[constructor|intros x []]).
  assert (apart:clear_of (4+m) 1 []) by (intros x []).
  pose proof (spine_marked m 1 [] (h+2) ltac:(lia) level good apart ltac:(simpl;lia)) as prepare.
  destruct (spine_board h 4 m 1 [] level good apart) as [tid [size chain]].
  destruct (h<=?35) eqn:SM.
  - apply Nat.leb_le in SM. destruct (climb_free 5 m 1 (spineB m 1 []) (h+2)
       ltac:(change (m<32);lia) chain tid ltac:(simpl in size;lia)) as [t climb].
    destruct (join _ _ _ _ _ _ prepare (free _ _ _ _ climb) [] (NoDup_nil _) (sameb_refl _))
      as (ms & D & w & G & W & final).
    exists ms,D,w. split; auto. split; [apply final,in_or_app;left;apply stops_root; change (0<m<32);lia|lia].
  - apply Nat.leb_gt in SM. destruct (reach_39 m 1 (spineB m 1 []) (h+2) ltac:(lia) chain tid ltac:(simpl in size;lia))
      as [F [root climb]].
    destruct (join _ _ _ _ _ _ prepare climb [] (NoDup_nil _) (sameb_refl _)) as (ms&D&w&G&W&final).
    exists ms,D,w. split; auto. split; [apply final;exact root|lia].
Qed.

End Ambient.
End LastPenny.

Print Assumptions LastPenny.clean_through_132.
Print Assumptions LastPenny.last_penny_constructions.

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Module TreeLayers.
Local Open Scope nat_scope.
Local Arguments Nat.mul : simpl never.
Definition bit (b:bool) := if b then 1 else 0.
Fixpoint base h := match h with 0=>2 | S j=>if j=?0 then 6 else 2*base j*base j end.
Lemma base_pos h : 0<base h.
Proof. induction h;cbn [base];[lia|destruct (h=?0);nia]. Qed.
Definition pairnum j a b := if j=?0 then a+b else Nat.min a b + base j*Nat.max a b.
Definition node j held a b := bit held+2*pairnum j a b.
Definition kids j x := let n:=x/2 in if j=?0 then (n/2,Nat.min n 1)
  else (n mod base j,n/base j).
Definition on := Nat.odd.
Lemma node_swap j f a b : node j f a b=node j f b a.
Proof. unfold node,pairnum. rewrite Nat.min_comm,Nat.max_comm. destruct (j=?0); f_equal;lia. Qed.
Lemma half_node j b a c : node j b a c/2=pairnum j a c.
Proof. symmetry;eapply Nat.div_unique with (r:=bit b);unfold node;destruct b;cbn [bit];lia. Qed.
Lemma on_node j f a b : on (node j f a b)=f.
Proof. unfold on,node. rewrite Nat.odd_add_mul_2;destruct f;reflexivity. Qed.
Lemma kids_node j f a b : a<base j -> b<base j ->
  kids j (node j f a b)=(Nat.min a b,Nat.max a b).
Proof.
  intros A B. unfold kids;rewrite half_node. unfold pairnum.
  destruct j as [|j].
  - change (a<2) in A; change (b<2) in B. destruct a as [|[|a]],b as [|[|b]];try lia; reflexivity.
  - cbn [Nat.eqb]. f_equal; symmetry.
    + apply Nat.mod_unique with (q:=Nat.max a b); [lia|lia].
    + apply Nat.div_unique with (r:=Nat.min a b); [lia|lia].
Qed.
Lemma node_bound j f a b : a<base j -> b<base j -> node j f a b < base (S j).
Proof.
  unfold node,pairnum. cbn [base]. destruct (j=?0) eqn:J.
  - apply Nat.eqb_eq in J. subst j. change (a<2 -> b<2 -> bit f+2*(a+b)<6).
    destruct f;cbn [bit];lia.
  - intros A B. assert (Nat.max a b<base j) by lia. assert (Nat.min a b<base j) by lia.
    destruct f;cbn [bit];nia.
Qed.
Fixpoint code j v C := match j with 0=>bit (memb v C) | S k=>
  node k (memb v C) (code k (2*v) C) (code k (2*v+1) C) end.
Lemma code_bound j v C : code j v C < base j.
Proof. revert v;induction j;intro v;[cbn [base code];destruct (memb v C);reflexivity || simpl;lia|].
  cbn [code]; apply node_bound;auto.
Qed.
Lemma on_code j v C : on (code j v C)=memb v C.
Proof. destruct j;cbn [code];[destruct (memb v C);reflexivity|apply on_node]. Qed.

(* Numeric IDs identify trees up to independent exchanges of the two children. *)
Lemma kids_cases j f a b : a<base j -> b<base j ->
  kids j (node j f a b)=(a,b) \/ kids j (node j f a b)=(b,a).
Proof.
  intros A B. rewrite kids_node;auto. destruct (le_dec a b);[left|right];f_equal;lia.
Qed.
Fixpoint pop j x := match j with 0=>bit(on x) | S k=>let '(l,r):=kids k x in
  bit(on x)+pop k l+pop k r end.
Lemma pop_code j v C : pop j (code j v C)=length (filter (fun u=>memb u C) (FastConstruction.postorder j v)).
Proof.
  revert v; induction j;intro v.
  - cbn [pop FastConstruction.postorder filter]. rewrite on_code. destruct (memb v C);reflexivity.
  - cbn [pop FastConstruction.postorder]. rewrite on_code,!filter_app,!app_length.
    cbn [code]. destruct (kids_cases j (memb v C) _ _ (code_bound j (2*v) C) (code_bound j (2*v+1) C)) as [H|H];
    rewrite H,!IHj;cbn [filter];destruct (memb v C);cbn [length bit];lia.
Qed.
Lemma pop_room j v C : 1<=v -> pop j (code j v C)<=length C.
Proof. intro V. rewrite pop_code. apply NoDup_incl_length.
  - apply NoDup_filter,FastConstruction.post_nodup,V.
  - intros x H. apply filter_In in H as [_ E]. now apply memb_spec.
Qed.
Definition root_ready j v C := match j with 0=>true|S k=>memb (2*v) C && memb (2*v+1) C end.
Lemma ready_at h j v C : at_level h j v ->
 (root_ready j v C=true <-> forall u, In u (tpreds h v) -> covered (tpreds h) C u).
Proof.
  intro level. pose proof (at_level_stored h j v level) as stored.
  destruct (tpreds_cases h v stored) as [_ parts].
  destruct j.
  - pose proof (at_level_leaf h v level) as bound. destruct parts as [[L _]|[_ E]]; [lia|].
    rewrite E. split; auto. intros _ u [<-|[]]. left;reflexivity.
  - destruct (at_level_children h j v level) as (leftlevel&rightlevel&V&bound).
    destruct parts as [[_ E]|[L _]]; [|lia]. rewrite E. cbn [root_ready].
    rewrite andb_true_iff,!memb_spec. split.
    + intros [A B] u [<-|[<-|[]]]; right;auto.
    + intro F. assert (A:=F (2*v) ltac:(left;reflexivity)).
      assert (B:=F (2*v+1) ltac:(right;left;reflexivity)).
      destruct A as [A|A],B as [B|B]; auto; exfalso;
      first [exact (at_level_stored h j _ leftlevel A)|exact (at_level_stored h j _ rightlevel B)].
Qed.
Record edge := Edge { outcome:nat; price:nat; adding:bool }.
Definition lift_edge j f other e := Edge (node j f (outcome e) other) (price e) (adding e).
Definition root_edge ready f after :=
  if f || ready then [Edge after (if ready then 0 else 1) (negb f)] else [].
Fixpoint edges j x := match j with
| 0=>root_edge true (on x) (bit (negb (on x)))
| S k=>let '(a,b):=kids k x in let f:=on x in
  root_edge (on a && on b) f (node k (negb f) a b) ++
  map (lift_edge k f b) (edges k a) ++ map (lift_edge k f a) (edges k b)
end.
Lemma edges_node j f a b : a<base j -> b<base j ->
 forall e, In e (root_edge (on a && on b) f (node j (negb f) a b)) \/
 In e (map (lift_edge j f b) (edges j a)) \/ In e (map (lift_edge j f a) (edges j b)) ->
 In e (edges (S j) (node j f a b)).
Proof.
  intros A B e I. cbn [edges]. rewrite on_node.
  destruct (kids_cases _ f _ _ A B) as [H|H]; rewrite H,!in_app_iff; auto.
  rewrite andb_comm,(node_swap j (negb f) b a). tauto.
Qed.
Lemma same_off j : forall v x C D, (forall u,u<>x -> memb u C=memb u D) ->
 descb j v x=false -> code j v C=code j v D.
Proof.
  induction j;intros v x C D F off.
  all: assert (v<>x) by (intros ->;rewrite descb_self in off;discriminate).
  - cbn [code]. rewrite F;auto.
  - assert (children:descb j (2*v) x=false /\ descb j (2*v+1) x=false).
    { split; apply not_true_is_false;intro child;assert (descb (S j) v x=true) by (apply descb_step;tauto);congruence. }
    cbn [code]. rewrite (F v), (IHj (2*v) x C D), (IHj (2*v+1) x C D);tauto.
Qed.
Lemma leaf_desc v x : descb 0 v x=true -> x=v.
Proof. intro H;apply descb_spec in H as [n [L E]]. replace n with 0 in E by lia.
  now rewrite Nat.pow_0_r,Nat.div_1_r in E.
Qed.
Lemma physical_change h cap C m D w : gmstep (tpreds h) cap C m D w ->
  exists x put, (forall u,u<>x -> memb u C=memb u D) /\
    memb x D=negb (memb x C) /\ put=negb (memb x C) /\
    (put=true -> length C<cap) /\
    (forall j, at_level h j x -> memb x C || root_ready j x C=true /\
                      w=(if root_ready j x C then 0 else 1)).
Proof.
  intro T. destruct T as [C x valid fresh enabled space|C x I enabled|C x I [u [U miss]]].
  - exists x,true. apply memb_false in fresh.
    assert (on':memb x (x::C)=true) by (apply memb_spec;left;auto).
    split.
    + intros v diff. unfold memb at 2;cbn [existsb]. rewrite (proj2 (Nat.eqb_neq _ _) diff);reflexivity.
    + rewrite fresh,on'. split;[auto|]. split;[auto|]. split;[auto|].
      intros j lev. pose proof (proj2 (ready_at h j x C lev) enabled) as E. rewrite E;auto.
  - exists x,false. assert (H:memb x C=true) by (apply memb_spec;auto).
    assert (off:memb x (del x C)=false) by (apply memb_false;rewrite in_del;tauto).
    split.
    + intros v diff. apply eq_true_iff_eq. rewrite !memb_spec,in_del;tauto.
    + rewrite off,H. split;[auto|]. split;[auto|]. split;[discriminate|].
      intros j lev. pose proof (proj2 (ready_at h j x C lev) enabled) as E. rewrite E;auto.
  - exists x,false. assert (H:memb x C=true) by (apply memb_spec;auto).
    assert (off:memb x (del x C)=false) by (apply memb_false;rewrite in_del;tauto).
    split.
    + intros v diff. apply eq_true_iff_eq. rewrite !memb_spec,in_del;tauto.
    + rewrite off,H. split;[auto|]. split;[auto|]. split;[discriminate|].
      intros j lev. split;[auto|]. destruct (root_ready j x C) eqn:R;auto.
      exfalso. exact (miss (proj1 (ready_at h j x C lev) R u U)).
Qed.

Lemma change_inside h C D x w put :
  (forall u,u<>x -> memb u C=memb u D) ->
  memb x D=negb(memb x C) -> put=negb(memb x C) ->
  (forall i, at_level h i x -> memb x C || root_ready i x C=true /\
                      w=(if root_ready i x C then 0 else 1)) ->
  forall j v, at_level h j v -> descb j v x=true ->
    In (Edge (code j v D) w put) (edges j (code j v C)).
Proof.
  intros off toggle put_eq rule j. induction j;intros v lev inside.
  - apply leaf_desc in inside;subst x. destruct (rule 0 lev) as [_ ->].
    cbn [edges]. rewrite on_code. cbn [root_ready code]. rewrite toggle,put_eq.
    unfold root_edge. destruct (memb v C);left;reflexivity.
  - destruct (at_level_children h j v lev) as (LA&LB&pos&bound).
    apply descb_step in inside. cbn [code]. apply edges_node;[apply code_bound|apply code_bound|].
    destruct inside as [E|[A|B]].
    + subst x. assert (leftoff:descb j (2*v) v=false)
        by (apply not_true_is_false;intro H;apply descb_ge in H;lia).
      assert (rightoff:descb j (2*v+1) v=false)
        by (apply not_true_is_false;intro H;apply descb_ge in H;lia).
      rewrite <- (same_off _ _ _ _ _ off leftoff), <- (same_off _ _ _ _ _ off rightoff).
      left. rewrite !on_code,toggle,put_eq. destruct (rule (S j) lev) as [G W].
      cbn [root_ready] in G,W. unfold root_edge. rewrite G,W. left;reflexivity.
    + assert (rightoff:descb j (2*v+1) x=false)
        by (apply not_true_is_false;intro H;exact (descb_apart j v x pos A H)).
      assert (V:v<>x) by (apply descb_ge in A;lia).
      rewrite <- (same_off _ _ _ _ _ off rightoff), <- (off v V).
      right;left. apply in_map_iff. exists (Edge (code j (2*v) D) w put).
      split;[reflexivity|now apply IHj].
    + assert (leftoff:descb j (2*v) x=false)
        by (apply not_true_is_false;intro H;exact (descb_apart j v x pos H B)).
      assert (V:v<>x) by (apply descb_ge in B;lia).
      rewrite <- (same_off _ _ _ _ _ off leftoff), <- (off v V).
      right;right. apply in_map_iff. exists (Edge (code j (2*v+1) D) w put).
      split;[cbn [lift_edge outcome price adding];rewrite node_swap;reflexivity|now apply IHj].
Qed.

Lemma code_empty j v : code j v []=0.
Proof.
  revert v;induction j;intro v;[reflexivity|]. cbn [code]; rewrite !IHj.
  unfold node,pairnum;cbn [bit memb existsb Nat.min Nat.max].
  destruct (j=?0);rewrite ?Nat.mul_0_r;reflexivity.
Qed.
Section Certificate.
Variable h room horizon max_marks size:nat.
Variable key:nat->nat.
Variable distance:nat->nat->nat.
Variable find:nat->nat.
Variable goal:nat->nat.
Definition budgets := seq 0 (S max_marks).
Lemma in_budgets n : n<=max_marks -> In n budgets.
Proof. intro H;apply in_seq;lia. Qed.
Definition rows_match i x := (i<?size) && (key i=?x).
Definition edge_ok i e :=
 let x:=outcome e in let k:=find x in
 forallb (fun b=> let next:=b+price e in let time:=S(distance i b) in
   if (next<=?max_marks) && (time<?horizon) then rows_match k x && (distance k next<=?time) else true) budgets.
Definition check_row i :=
 let x:=key i in let free:=pop h x <?room in
 (if on x then forallb (fun b=>goal b<=?distance i b) budgets else true) &&
 forallb (fun e=>if adding e && negb free then true else edge_ok i e) (edges h x).
Fixpoint all_rows n := match n with 0=>true | S k=>check_row k && all_rows k end.
Definition check := rows_match (find 0) 0 && (distance (find 0) 0=?0) && all_rows size.
Lemma checked_row n i : all_rows n=true -> i<n -> check_row i=true.
Proof. induction n;[lia|]. cbn [all_rows]. rewrite andb_true_iff.
  intros [A B] I. destruct (Nat.eq_dec i n); [congruence|apply IHn;auto;lia].
Qed.
Lemma match_ok i x : rows_match i x=true <-> i<size /\ key i=x.
Proof. unfold rows_match. now rewrite andb_true_iff,Nat.ltb_lt,Nat.eqb_eq. Qed.
Lemma advance C m D w i b t :
  gmstep (tpreds h) room C m D w -> check_row i=true ->
  key i=code h 1 C -> i<size -> distance i b<=t -> b+w<=max_marks -> S t<horizon ->
  exists k n, k<size /\ key k=code h 1 D /\ n<=b+w /\ distance k n<=S t.
Proof.
  intros step H E I time budget short.
  destruct (physical_change _ _ _ _ _ _ step) as (x&put&off&toggle&add&space&rule).
  destruct (descb h 1 x) eqn:inside.
  - pose proof (change_inside _ _ _ _ _ _ off toggle add rule h 1 (root_level h) inside) as edge.
    unfold check_row in H;rewrite E in H. apply andb_true_iff in H as [_ H].
    apply forallb_forall with (x:=Edge (code h 1 D) w put) in H;auto.
    cbn [adding] in H. assert (ok:put && negb (pop h (code h 1 C) <?room)=false).
    { destruct put;[|reflexivity]. assert (sp:pop h (code h 1 C)<room) by
        (pose proof (pop_room h 1 C ltac:(lia));specialize (space eq_refl);lia).
      rewrite (proj2 (Nat.ltb_lt _ _) sp);reflexivity. }
    rewrite ok in H. unfold edge_ok in H. cbn [price outcome] in H.
    apply forallb_forall with (x:=b) in H;[|apply in_budgets;lia].
    rewrite (proj2 (Nat.leb_le _ _) budget), (proj2 (Nat.ltb_lt (S (distance i b)) horizon) ltac:(lia)) in H.
    apply andb_true_iff in H as [M B]. apply match_ok in M as [J K]. apply Nat.leb_le in B.
    exists (find (code h 1 D)),(b+w);repeat split;auto;lia.
  - exists i,b. rewrite <- (same_off _ _ _ _ _ off inside). repeat split;auto;lia.
Qed.
Lemma path_covered C ms m D : gplay (tpreds h) room C ms m D ->
 all_rows size=true -> forall i b t, i<size -> key i=code h 1 C -> distance i b<=t ->
 b+m<=max_marks -> t+length ms<horizon ->
 exists k n, k<size /\ key k=code h 1 D /\ n<=b+m /\ distance k n<=t+length ms.
Proof.
  intro path. induction path as [C|C move C1 w ms m D edge path IH]; intros all i b t I E B M T.
  - exists i,b. cbn [length] in *; repeat split;auto;lia.
  - cbn [length] in T |- *.
    destruct (advance _ _ _ _ _ _ _ edge (checked_row _ _ all I) E I B ltac:(lia) ltac:(lia))
      as (k&n&K&F&N&U).
    destruct (IH all k n (S t) K F U ltac:(lia) ltac:(lia)) as (l&z&L&G&Z&W).
    exists l,z;repeat split;auto;lia.
Qed.
Theorem excludes : check=true -> forall ms m D, gplay (tpreds h) room [] ms m D ->
 In 1 D -> forall b, m<=b<=max_marks -> (forall n,n<=b -> goal b<=goal n) ->
 goal b<=horizon -> goal b<=length ms.
Proof.
  unfold check;rewrite !andb_true_iff,match_ok,Nat.eqb_eq. intros [[[I E] Z] all] ms m D path root b B mono G.
  destruct (le_lt_dec horizon (length ms));[lia|].
  destruct (path_covered _ _ _ _ path all (find 0) 0 0 I ltac:(now rewrite code_empty) ltac:(lia) ltac:(lia) ltac:(lia)) as (k&n&K&F&N&U).
  pose proof (checked_row _ _ all K) as H. unfold check_row in H. rewrite F,on_code,(proj2 (memb_spec 1 D) root) in H.
  apply andb_true_iff in H as [H _]. apply forallb_forall with (x:=n) in H;[|apply in_budgets;lia].
  apply Nat.leb_le in H;specialize (mono n ltac:(lia));lia.
Qed.
End Certificate.

Definition times room := match room with 7=>[241;241;183;167] | 8=>[190;168;156;144]
 | 9=>[161;147;135;123] | _=>[] end.
Definition goal5 room b := nth b (times room) 0.
Definition check_five room := check 5 room (goal5 room 0) 3.
Definition check_height_five room size key distance find :=
  check_five room size key distance find (goal5 room).
Theorem height_five_lower room size key distance find :
  check_height_five room size key distance find=true ->
  7<=room<=9 -> forall ms m D, gplay (tpreds 5) room [] ms m D ->
  In 1 D -> forall b, m<=b<=3 -> goal5 room b<=length ms.
Proof.
  intros checked range ms m D path root b B.
  eapply (excludes _ _ _ _ _ _ _ _ _ checked); eauto.
  all: assert (options: room=7 \/ room=8 \/ room=9) by lia.
  - intros n N. destruct options as [->|[->| ->]];
    destruct b as [|[|[|[|b]]]],n as [|[|[|[|n]]]]; cbn [goal5 times nth] in *;lia.
  - destruct options as [->|[->| ->]];destruct b as [|[|[|[|b]]]];cbn [goal5 times nth] in *;lia.
Qed.
Definition check_small_pace h size key distance find :=
  match h with
  | 4=>check 4 6 57 4 size key distance find (fun _=>57)
  | 5=>check 5 7 120 12 size key distance find (fun _=>120)
  | _=>false end.
Theorem pace_four_needs_five size key distance find : check_small_pace 4 size key distance find=true ->
 forall ms m D, gplay (tpreds 4) 6 [] ms m D -> In 1 D -> length ms=56 -> 5<=m.
Proof. intros C ms m D P R T. destruct (le_lt_dec 5 m);auto.
  pose proof (excludes 4 6 57 4 _ _ _ _ (fun _=>57) C _ _ _ P R m ltac:(lia) ltac:(intros;apply Nat.le_refl) (Nat.le_refl _)) as impossible;cbn beta in impossible;lia.
Qed.
Theorem pace_five_needs_thirteen size key distance find : check_small_pace 5 size key distance find=true ->
 forall ms m D, gplay (tpreds 5) 7 [] ms m D -> In 1 D -> length ms=119 -> 13<=m.
Proof. intros C ms m D P R T. destruct (le_lt_dec 13 m);auto.
  pose proof (excludes 5 7 120 12 _ _ _ _ (fun _=>120) C _ _ _ P R m ltac:(lia) ltac:(intros;apply Nat.le_refl) (Nat.le_refl _)) as impossible;cbn beta in impossible;lia.
Qed.

End TreeLayers.
Print Assumptions TreeLayers.height_five_lower.
Print Assumptions TreeLayers.pace_four_needs_five.
Print Assumptions TreeLayers.pace_five_needs_thirteen.



Module PaceWitness.
Import CountedPlays.
Definition height_4 := [Witness 6 5 56
    [30; 31; 15; 31; 30; 28; 29; 14; 7; 14; 29; 28; 15; 26; 27; 13;
     27; 26; 24; 25; 12; 25; 24; 6; 3; 6; 12; 13; 7; 22; 23; 11;
     23; 22; 20; 21; 10; 5; 10; 21; 20; 11; 18; 19; 9; 19; 18; 16;
     17; 8; 17; 16; 4; 2; 4; 1]].
Theorem attained_at_4 : Forall (achievable (tpreds 4) 1) height_4.
Proof. apply Forall_forall;intros w I;apply checked_play.
  assert (H:forallb (checked (tpreds 4) 1) height_4=true) by (vm_compute;reflexivity).
  now apply forallb_forall with (x:=w) in H. Qed.
Definition height_5 := [Witness 7 13 119
    [60; 61; 30; 62; 63; 31; 15; 31; 63; 62; 30; 61; 60; 58; 59; 29;
     59; 58; 56; 57; 28; 14; 7; 14; 28; 57; 56; 29; 15; 54; 55; 27;
     55; 54; 52; 53; 26; 13; 26; 53; 52; 27; 50; 51; 25; 51; 50; 48;
     49; 24; 49; 48; 12; 6; 3; 6; 12; 24; 25; 13; 7; 46; 47; 23;
     47; 46; 44; 45; 22; 11; 22; 45; 44; 23; 42; 43; 21; 43; 42; 40;
     41; 20; 41; 40; 10; 5; 10; 20; 21; 11; 38; 39; 19; 39; 38; 36;
     37; 18; 9; 18; 37; 36; 19; 34; 35; 17; 35; 34; 32; 33; 16; 33;
     32; 8; 4; 8; 16; 2; 1];
  Witness 13 0 113
    [60; 61; 30; 62; 63; 31; 15; 31; 63; 62; 30; 61; 60; 56; 57; 28;
     58; 59; 29; 14; 29; 59; 58; 28; 57; 56; 52; 53; 26; 54; 55; 27;
     13; 27; 55; 54; 26; 53; 52; 48; 49; 24; 50; 51; 25; 12; 6; 7;
     3; 7; 6; 12; 25; 51; 50; 24; 49; 48; 44; 45; 22; 46; 47; 23;
     11; 23; 47; 46; 22; 45; 44; 40; 41; 20; 42; 43; 21; 10; 5; 10;
     21; 43; 42; 20; 41; 40; 36; 37; 18; 38; 39; 19; 9; 19; 39; 38;
     18; 37; 36; 34; 35; 17; 35; 34; 32; 33; 16; 33; 32; 8; 4; 2;
     1]].
Theorem attained_at_5 : Forall (achievable (tpreds 5) 1) height_5.
Proof. apply Forall_forall;intros w I;apply checked_play.
  assert (H:forallb (checked (tpreds 5) 1) height_5=true) by (vm_compute;reflexivity).
  now apply forallb_forall with (x:=w) in H. Qed.
Definition height_6 := [Witness 8 27 246
    [124; 125; 62; 126; 127; 63; 31; 63; 127; 126; 62; 125; 124; 122; 123; 61;
     123; 122; 120; 121; 60; 30; 15; 30; 60; 121; 120; 61; 31; 116; 117; 58;
     118; 119; 59; 29; 59; 119; 118; 58; 117; 116; 114; 115; 57; 115; 114; 112;
     113; 56; 113; 112; 28; 14; 7; 14; 28; 56; 57; 29; 15; 108; 109; 54;
     110; 111; 55; 27; 55; 111; 110; 54; 109; 108; 106; 107; 53; 107; 106; 104;
     105; 52; 26; 13; 26; 52; 105; 104; 53; 27; 102; 103; 51; 103; 102; 100;
     101; 50; 25; 50; 101; 100; 51; 98; 99; 49; 99; 98; 96; 97; 48; 24;
     48; 97; 96; 49; 12; 6; 3; 6; 12; 24; 25; 13; 7; 92; 93; 46;
     94; 95; 47; 23; 47; 95; 94; 46; 93; 92; 90; 91; 45; 91; 90; 88;
     89; 44; 22; 11; 22; 44; 89; 88; 45; 23; 86; 87; 43; 87; 86; 84;
     85; 42; 21; 42; 85; 84; 43; 82; 83; 41; 83; 82; 80; 81; 40; 81;
     80; 20; 10; 5; 10; 20; 40; 41; 21; 11; 78; 79; 39; 79; 78; 76;
     77; 38; 19; 38; 77; 76; 39; 74; 75; 37; 75; 74; 72; 73; 36; 73;
     72; 18; 9; 18; 36; 37; 19; 70; 71; 35; 71; 70; 68; 69; 34; 17;
     34; 69; 68; 35; 66; 67; 33; 67; 66; 64; 65; 32; 65; 64; 16; 8;
     16; 32; 4; 2; 4; 1];
  Witness 18 0 236
    [120; 121; 60; 122; 123; 61; 30; 124; 125; 62; 126; 127; 63; 31; 15; 31;
     63; 127; 126; 62; 125; 124; 30; 61; 123; 122; 60; 121; 120; 112; 113; 56;
     114; 115; 57; 28; 116; 117; 58; 118; 119; 59; 29; 14; 29; 59; 119; 118;
     58; 117; 116; 28; 57; 115; 114; 56; 113; 112; 104; 105; 52; 106; 107; 53;
     26; 108; 109; 54; 110; 111; 55; 27; 13; 27; 55; 111; 110; 54; 109; 108;
     26; 53; 107; 106; 52; 105; 104; 88; 89; 44; 90; 91; 45; 22; 92; 93;
     46; 94; 95; 47; 23; 11; 23; 47; 95; 94; 46; 93; 92; 22; 45; 91;
     90; 44; 89; 88; 100; 101; 50; 102; 103; 51; 25; 51; 103; 102; 50; 101;
     100; 96; 97; 48; 98; 99; 49; 24; 12; 6; 7; 3; 7; 6; 12; 24;
     49; 99; 98; 48; 97; 96; 76; 77; 38; 78; 79; 39; 19; 39; 79; 78;
     38; 77; 76; 72; 73; 36; 74; 75; 37; 18; 9; 18; 37; 75; 74; 36;
     73; 72; 84; 85; 42; 86; 87; 43; 21; 43; 87; 86; 42; 85; 84; 80;
     81; 40; 82; 83; 41; 20; 41; 83; 82; 40; 81; 80; 68; 69; 34; 70;
     71; 35; 17; 35; 71; 70; 34; 69; 68; 64; 65; 32; 66; 67; 33; 16;
     33; 67; 66; 32; 65; 64; 8; 4; 10; 5; 2; 1]].
Theorem attained_at_6 : Forall (achievable (tpreds 6) 1) height_6.
Proof. apply Forall_forall;intros w I;apply checked_play.
  assert (H:forallb (checked (tpreds 6) 1) height_6=true) by (vm_compute;reflexivity).
  now apply forallb_forall with (x:=w) in H. Qed.
End PaceWitness.
Print Assumptions PaceWitness.attained_at_4.
Print Assumptions PaceWitness.attained_at_5.
Print Assumptions PaceWitness.attained_at_6.

From Coq Require Import Lia.
Theorem five_penny_last_three : the_fewest_ticks_are 5 0 29 91 /\
 the_fewest_ticks_are 5 0 30 99 /\ the_fewest_ticks_are 5 0 31 109.
Proof. refine (conj _ (conj _ _));[off_the_list 4 0 29|off_the_list 4 0 30|off_the_list 4 0 31]. Qed.
Print Assumptions five_penny_last_three.
From Coq Require Import List Arith Bool.
Import ListNotations.
Definition five_penny_times := combine (seq 1 31)
 [1;2;3;4;5;7;9;11;13;15;17;19;21;23;25;29;33;37;41;45;49;53;57;61;65;71;77;83;91;99;109].
Theorem five_penny_clock k t : In (k,t) five_penny_times -> the_fewest_ticks_are 5 0 k t.
Proof.
  assert (H:forallb (fun p=> (1<=?fst p) && (fst p<=?length (tprices 5 0))
           && (snd p=?psum (tprices 5 0) (fst p))) five_penny_times=true) by (vm_compute;reflexivity).
  intro I;apply forallb_forall with (x:=(k,t)) in H;auto. cbn [fst snd] in H.
  rewrite !andb_true_iff,!Nat.leb_le,Nat.eqb_eq in H. destruct H as [[A B] ->].
  apply (read_off_the_list 4 0 k);lia.
Qed.
Print Assumptions five_penny_clock.

Module RelativeBranch.
(** Remove the first direction of a non-root binary address. *)
Fixpoint view p : option (bool*positive) :=
 match p with
 | xH=>None
 | xO a=>match view a with None=>Some(false,xH) | Some(b,q)=>Some(b,xO q) end
 | xI a=>match view a with None=>Some(true,xH) | Some(b,q)=>Some(b,xI q) end
 end.
Lemma view_root p : view p=None -> p=xH.
Proof. destruct p;simpl;auto;destruct (view p) as [[b q]|];discriminate. Qed.
Lemma view_levels p : forall b q,view p=Some(b,q) -> forall j,
 Pos.to_nat p<2^(S j) <-> Pos.to_nat q<2^j.
Proof.
 induction p as [p IH|p IH|];intros b q V j;cbn [view] in V;try discriminate.
 all:destruct (view p) as [[c r]|] eqn:E;inversion V;subst.
 all:try (apply view_root in E;subst;destruct j;[simpl;lia|rewrite !Nat.pow_succ_r';pose proof (Nat.pow_nonzero 2 j ltac:(lia));simpl;lia]).
 all:destruct j;[rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;pose proof (Pos2Nat.is_pos p);pose proof (Pos2Nat.is_pos r);cbn [Nat.pow];lia|].
 all:specialize (IH _ _ eq_refl j);rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO,!Nat.pow_succ_r' in *;lia.
Qed.
Definition rename b v := match N.of_nat v with
 | N0=>0 | Npos p=>match view p with
  | None=>0 | Some(c,q)=>if Bool.eqb b c then Pos.to_nat q else 0 end end.
Definition inside b v := negb (rename b v=?0).
Definition local_preds h b v := if inside b v then tpreds (S h) v else [].
Lemma rename_bound b v : 0<rename b v -> forall j,
 v<2^(S j) <-> rename b v<2^j.
Proof.
 unfold rename;destruct (N.of_nat v) as [|p] eqn:E;[lia|].
 assert (V:v=Pos.to_nat p) by (apply (f_equal N.to_nat) in E;rewrite Nat2N.id in E;exact E).
 destruct (view p) as [[c q]|] eqn:F;[|lia];destruct (Bool.eqb b c);[|lia].
 intros _ j;rewrite V;exact (view_levels p c q F j).
Qed.
Lemma rename_children b v : 0<rename b v ->
 rename b (2*v)=2*rename b v /\ rename b (2*v+1)=2*rename b v+1.
Proof.
 unfold rename;destruct (N.of_nat v) as [|p] eqn:E;[lia|].
 destruct (view p) as [[c q]|] eqn:F;[|lia];destruct (Bool.eqb b c) eqn:C;[|lia].
 assert (P:v=Pos.to_nat p) by (apply (f_equal N.to_nat) in E;rewrite Nat2N.id in E;exact E).
 rewrite P. replace (2*Pos.to_nat p+1) with (Pos.to_nat (xI p)) by (rewrite Pos2Nat.inj_xI;lia). rewrite <-Pos2Nat.inj_xO.
 rewrite !BoardFolding.pos_nat_N;cbn [view];rewrite F,C,Pos2Nat.inj_xI,Pos2Nat.inj_xO;lia.
Qed.
Lemma rename_inputs h b v :
 tpreds h (rename b v)=map (rename b) (local_preds h b v).
Proof.
 unfold local_preds,inside;destruct (Nat.eqb_spec (rename b v) 0) as [Z|Z];[rewrite Z;reflexivity|].
 cbn [negb];assert (positive:0<rename b v) by lia.
 assert (v<>0) by (intro E;subst;unfold rename in positive;simpl in positive;lia).
 unfold tpreds. rewrite (proj2 (Nat.eqb_neq _ _) H),(proj2 (Nat.eqb_neq _ _) Z);cbn [orb].
 pose proof (rename_bound b v positive h) as L;pose proof (rename_bound b v positive (S h)) as U.
 destruct (Nat.leb_spec (2^S h) (rename b v)),(Nat.leb_spec (2^S(S h)) v);try lia;auto.
 destruct (Nat.ltb_spec (rename b v) (2^h)),(Nat.ltb_spec v (2^S h));try lia;[|reflexivity].
 destruct (rename_children b v positive) as [left right];cbn [map];rewrite left,right;auto.
Qed.
Lemma local_agrees h b v : inside b v=true -> local_preds h b v=tpreds (S h) v.
Proof. unfold local_preds;intros ->;reflexivity. Qed.
Lemma local_feeder h b v u : inside b v=true -> In u (tpreds (S h) v) ->
 tpreds (S h) u=[] \/ inside b u=true.
Proof.
 intros V I;unfold inside in V;apply negb_true_iff,Nat.eqb_neq in V.
 destruct (rename_children b v ltac:(lia)) as [L R].
 destruct (tpreds (S h) v) eqn:src;[contradiction|].
 destruct (tpreds_cases (S h) v ltac:(rewrite src;discriminate)) as [_ [[A eq]|[A eq]]].
 - rewrite <-src,eq in I;destruct I as [<-|[<-|[]]];right;unfold inside;rewrite ?L,?R;apply negb_true_iff,Nat.eqb_neq;lia.
 - rewrite <-src,eq in I;destruct I as [<-|[]];left;reflexivity.
Qed.
Lemma cover_same h b v C u : inside b v=true -> In u (tpreds (S h) v) ->
 (covered (tpreds (S h)) C u <-> covered (local_preds h b) C u).
Proof.
 intros V U;unfold covered;destruct (local_feeder _ _ _ _ V U) as [free|I].
 - rewrite free;unfold local_preds;rewrite free;destruct (inside b u);tauto.
 - rewrite local_agrees by auto;tauto.
Qed.
Lemma in_local_graph h b cap C ms w D : gplay (tpreds (S h)) cap C ms w D ->
 Forall (fun m=>inside b (sq m)=true) ms -> gplay (local_preds h b) cap C ms w D.
Proof.
 induction 1 as [C|C m B w tail spent D step run IH];intro F;[constructor|].
 inversion F as [|m' ms' V T];subst. econstructor;[|apply IH;assumption].
 destruct step as [C v N X guard room|C v X guard|C v X [u [U lack]]];cbn [sq] in V.
 - constructor;auto;rewrite local_agrees by auto;auto. intros u U;apply (cover_same _ _ _ _ _ V U),guard,U.
 - constructor;auto;rewrite local_agrees by auto;intros u U;apply (cover_same _ _ _ _ _ V U),guard,U.
 - constructor;auto;exists u;rewrite local_agrees by auto;split;auto;rewrite <-cover_same by eassumption;auto.
Qed.
Lemma reindex h b cap C ms w D : gplay (tpreds (S h)) cap C ms w D ->
 Forall (fun m=>inside b (sq m)=true) ms -> forall F, NoDup F ->
 BoardFolding.image (rename b) C F -> exists ns z Q,
 gplay (tpreds h) cap F ns z Q /\ length ns<=length ms /\ z<=w /\ BoardFolding.image (rename b) D Q.
Proof.
 intros run held F nd initial. eapply BoardFolding.image_play;[| |eapply in_local_graph;eassumption|exact nd|exact initial].
 - intros v I;rewrite rename_inputs;destruct (local_preds h b v);simpl;congruence.
 - intros v u U;rewrite rename_inputs in U;apply in_map_iff in U as [x [<- X]].
   destruct (local_preds h b x) eqn:X0;[left;rewrite rename_inputs,X0;auto|right;exists x;split;[exact X|split;[rewrite X0;discriminate|reflexivity]]].
Qed.
End RelativeBranch.


Module LastPennyFloor.
Import RelativeBranch ReservedBranch ConfinedPlay.

Definition root (b:bool) := if b then 3 else 2.
Lemma is_root b : inside b (root b)=true /\ rename b (root b)=1.
Proof. destruct b;split;reflexivity. Qed.
Lemma root_off b : inside b 1=false.
Proof. destruct b;reflexivity. Qed.
Lemma apart b u : inside b u=true -> inside (negb b) u=false.
Proof.
 unfold inside,rename. destruct (N.of_nat u) as [|p];[discriminate|].
 destruct (view p) as [[d q]|];[|discriminate];destruct d,b;simpl;auto;discriminate.
Qed.
Definition occ b C := existsb (inside b) C.
Lemma occ_root b C : In (root b) C -> occ b C=true.
Proof. intro I;apply existsb_exists;exists (root b);split;[auto|apply is_root]. Qed.
Lemma has_roots h C : (forall u,In u (tpreds (S h) 1) -> covered (tpreds (S h)) C u) ->
  forall b,In (root b) C.
Proof.
 intro ready;pose proof (at_level_children (S h) h 1 (root_level (S h))) as [LL [RR [V bound]]].
 destruct (tpreds_cases (S h) 1 (at_level_stored _ _ _ (root_level _))) as [_ [[_ E]|[B0 _]]];[|lia].
 intro b;destruct b;cbn [root].
 - destruct (ready 3 ltac:(rewrite E;cbn;auto)) as [free|I];auto;exfalso;exact (at_level_stored _ _ _ RR free).
 - destruct (ready 2 ltac:(rewrite E;cbn;auto)) as [free|I];auto;exfalso;exact (at_level_stored _ _ _ LL free).

Qed.
Lemma initial_image b C : BoardFolding.image (rename b) (filter (inside b) C)
 (nodup Nat.eq_dec (map (rename b) (filter (inside b) C))).
Proof. intro x;rewrite nodup_In,in_map_iff;split;intros [z [A B]];exists z;auto. Qed.
Lemma count_all pred cap C ms w D : gplay pred cap C ms w D ->
 branch_marks (fun _=>true) ms=w.
Proof. induction 1;[reflexivity|destruct H;cbn;simpl in *;lia]. Qed.
Lemma add_marks b m n : branch_marks b (m++n)=branch_marks b m+branch_marks b n.
Proof. induction m as [|[v|v|v] m IH];cbn;auto;rewrite IH;lia. Qed.
Lemma single_budget b ms : branch_marks (inside b) ms<=branch_marks (fun _=>true) ms.
Proof. pose proof (disjoint_spending _ _ (apart b) ms);lia. Qed.
Lemma filtered_empty b C : occ b C=false -> filter (inside b) C=[].
Proof. unfold occ;induction C as [|x C IH];cbn;auto;destruct (inside b x);[discriminate|auto]. Qed.
Lemma opposite_reserves b C : occ (negb b) C=true -> 1<=outside_count (inside b) C.
Proof.
 intro O;apply existsb_exists in O as [x [I T]];unfold outside_count.
 assert (X:In x (filter (fun v=>negb (inside b v)) C)).
 { apply filter_In;split;auto;pose proof (apart _ _ T) as Z;rewrite negb_involutive in Z;rewrite Z;auto. }
 destruct (filter _ C);cbn in *;[contradiction|lia].
Qed.
Lemma reserve_if b C ms k test :
 throughout test C ms -> (forall D, test D=true -> k<=outside_count (inside b) D) ->
 reserved (inside b) k C ms.
Proof.
 revert C;induction ms as [|m ms IH];intros C T bound;[exact I|].
 destruct T as [G R];split;[destruct m;auto|eapply IH;eauto].
Qed.
Lemma trace_inside b ms : Forall (fun m=>inside b (sq m)=true) (branch_trace (inside b) ms).
Proof. apply Forall_forall;intros m I;apply filter_In in I;tauto. Qed.
Lemma extract h cap C ms w D b k :
 gplay (tpreds (S h)) cap C ms w D -> reserved (inside b) k C ms ->
 exists ns z Q, gplay (tpreds h) (cap-k)
   (nodup Nat.eq_dec (map (rename b) (filter (inside b) C))) ns z Q /\
 z<=branch_marks (inside b) ms /\ BoardFolding.image (rename b) (filter (inside b) D) Q.
Proof.
 intros G R. pose proof (held_outside_reduces_room _ _ (local_feeder h b) _ _ _ _ _ _ G R) as local.
 destruct (reindex _ _ _ _ _ _ _ local (trace_inside _ _) _ (NoDup_nodup _ _) (initial_image b C)) as (ns&z&Q&P&L&T&E).
 exists ns,z,Q;auto.
Qed.
Lemma reserve_zero b C ms : reserved (inside b) 0 C ms.
Proof. revert C;induction ms;intro C;cbn;auto;split;[destruct a;auto;lia|apply IHms]. Qed.
Definition both C := occ false C && occ true C.
Lemma both_side C b : both C=true -> occ b C=true.
Proof. unfold both;rewrite andb_true_iff;destruct b;tauto. Qed.
Lemma prefix_to_root h cap C ms w D :
 gplay (tpreds (S h)) cap C ms w D -> ~In 1 C -> In 1 D ->
 exists pre rest cost B, ms=pre++Place 1::rest /\ gplay (tpreds (S h)) cap C pre cost B /\
 cost<=w /\ length B<cap /\ forall b,In (root b) B.
Proof.
 intros G absent hit. assert (some: In (Place 1) ms).
 { clear -G absent hit;induction G as [C|C m B a tail z D move run IH];[contradiction|].
   destruct move as [C v V N guard room|C v I guard|C v I paid];cbn [In];
   [destruct (Nat.eq_dec v 1) as [->|d];auto;right;apply IH;auto;cbn;intuition congruence|
    right;apply IH;auto;rewrite in_del;tauto|right;apply IH;auto;rewrite in_del;tauto]. }
 apply in_split in some as [pre [rest E]];subst.
 destruct (gplay_at_place _ _ _ _ _ _ _ _ G) as (cost&B&P&L&room&ready).
 exists pre,rest,cost,B;repeat (split;[auto;fail|]);apply has_roots with (h:=h);auto.
Qed.
Lemma throughout_start good C ms : throughout good C ms -> good C=true.
Proof. destruct ms;intros [G _];auto. Qed.
Lemma throughout_weaken good better ms C : (forall B,good B=true -> better B=true) ->
 throughout good C ms -> throughout better C ms.
Proof. revert C;induction ms;intros C W [H T];split;auto. Qed.
Lemma throughout_split pred cap C a z B : gplay pred cap C a z B ->
 forall good x,throughout good C (a++x) -> throughout good B x.
Proof. induction 1 as [C|C m V q a w B move play IH];intros good x T;auto.
 destruct T as [_ R];apply IH;rewrite (step_board _ _ _ _ _ _ move) in R;exact R.
Qed.
Lemma cross_occ pred cap C m B w b : gmstep pred cap C m B w ->
 occ b C=false -> both B=true -> occ (negb b) C=true.
Proof.
 intros M F G;pose proof (both_side _ b G) as X;pose proof (both_side _ (negb b) G) as Y.
 destruct M as [C v V N ready size|C v I ready|C v I paid].
 - unfold occ in *;cbn [existsb] in *;rewrite F,orb_false_r in X;rewrite (apart _ _ X) in Y;exact Y.
 - apply existsb_exists in X as [z [Z T]];apply in_del in Z as [Z _].
   assert (occ b C=true) by (apply existsb_exists;exists z;auto);congruence.
 - apply existsb_exists in X as [z [Z T]];apply in_del in Z as [Z _].
   assert (occ b C=true) by (apply existsb_exists;exists z;auto);congruence.
Qed.
Lemma split_at_empty pred cap C ms w D : gplay pred cap C ms w D ->
 both C=false -> both D=true ->
 exists b pre s B m next a tail t,
 ms=pre++m::tail /\ w=s+a+t /\ gplay pred cap C pre s B /\ occ b B=false /\
 gmstep pred cap B m next a /\ gplay pred cap next tail t D /\
 throughout (occ (negb b)) B (m::tail) /\ throughout both next tail.
Proof.
 intros G first last;destruct (last_bad_board _ _ _ _ _ _ G both last) as [T|cut].
 - pose proof (throughout_start _ _ _ T);congruence.
 - destruct cut as (pre&B&s&m&next&a&tail&t&E&cost&P&empty&M&rest&kept).
   assert (branch:exists b,occ b B=false) by (unfold both in empty;apply andb_false_iff in empty;destruct empty;[exists false|exists true];auto).
   destruct branch as [b F];exists b,pre,s,B,m,next,a,tail,t;repeat (split;[assumption|]).
   split;auto;cbn [throughout];rewrite (step_board _ _ _ _ _ _ M);split.
   + eapply cross_occ;[exact M|exact F|eapply throughout_start;exact kept].
   + eapply throughout_weaken;[|exact kept];intros C' X;eapply both_side;exact X.
Qed.
Lemma image_root b B Q : BoardFolding.image (rename b) (filter (inside b) B) Q ->
 In (root b) B -> In 1 Q.
Proof. intros E I;apply E;exists (root b);split;[apply filter_In;split;[auto|apply is_root]|apply is_root]. Qed.
Lemma last_branch_play h cap C ms w D : gplay (tpreds (S h)) cap C ms w D ->
 both C=false -> (forall b,In (root b) D) ->
 exists b pre s B tail t ns z Q,
 ms=pre++tail /\ w=s+t /\ gplay (tpreds (S h)) cap C pre s B /\
 gplay (tpreds (S h)) cap B tail t D /\ occ b B=false /\ throughout (occ (negb b)) B tail /\
 gplay (tpreds h) (cap-1) [] ns z Q /\ z<=branch_marks (inside b) tail /\ In 1 Q.
Proof.
 intros G first roots;assert (last:both D=true) by (apply andb_true_iff;split;apply occ_root,roots).
 destruct (split_at_empty _ _ _ _ _ _ G first last) as (b&pre&s&B&m&next&a&tail&t&E&cost&P&F&M&rest&cover&both0).
 assert (seg:gplay (tpreds (S h)) cap B (m::tail) (a+t) D) by (econstructor;eassumption).
 destruct (extract _ _ _ _ _ _ b 1 seg (reserve_if _ _ _ _ _ cover (opposite_reserves b))) as (ns&z&Q&play&H&img).
 rewrite (filtered_empty _ _ F) in play;cbn [map nodup] in play.
 exists b,pre,s,B,(m::tail),(a+t),ns,z,Q;repeat (split;[assumption || lia|]);eapply image_root;[exact img|apply roots].
Qed.
Lemma marks_tail b a ms : branch_marks b ms<=branch_marks b (a++ms).
Proof. rewrite add_marks;lia. Qed.
Lemma monotone_floor h floor :
 (forall ms w D,gplay (tpreds h) (h+2) [] ms w D -> In 1 D -> floor<=w) ->
 forall ms w D,gplay (tpreds (S h)) (S h+2) [] ms w D -> In 1 D -> floor<=w.
Proof.
 intros IH ms w D G hit;destruct (prefix_to_root _ _ _ _ _ _ G ltac:(simpl;tauto) hit)
   as (pre&rest&cost&B&E&P&bound&space&roots).
 destruct (last_branch_play _ _ _ _ _ _ P eq_refl roots) as (b&a&s&C&tail&t&ns&z&Q&part&total&A&T&off&cover&sub&Z&rootQ).
 replace (S h+2-1) with (h+2) in sub by lia;specialize (IH _ _ _ sub rootQ).
 pose proof (single_budget b tail);rewrite (count_all _ _ _ _ _ _ T) in H;lia.
Qed.
Theorem no_free_root_above_five h : 5<=h -> forall ms w D,
 gplay (tpreds h) (h+2) [] ms w D -> In 1 D -> 1<=w.
Proof.
 intro H;replace h with (5+(h-5)) by lia;induction (h-5) as [|n IH].
 - intros ms w D G I;destruct w;[exfalso;eapply TriangleFive.tree_five_needs_a_mark;eassumption|lia].
 - rewrite Nat.add_succ_r;apply monotone_floor;exact IH.
Qed.
Lemma one_and_other b C : In 1 C -> occ (negb b) C=true ->
 2<=outside_count (inside b) C.
Proof.
 intros R O;apply existsb_exists in O as [x [I T]]. unfold outside_count.
 set (l:=filter (fun v=>negb (inside b v)) C).
 assert (a:In 1 l) by (apply filter_In;split;[exact R|rewrite root_off;auto]).
 assert (z:In x l) by (apply filter_In;split;auto;pose proof (apart _ _ T);rewrite negb_involutive in H;rewrite H;auto).
 assert (x<>1) by (intro E;subst;rewrite root_off in T;discriminate).
 destruct l as [|v [|u l]];cbn in *;intuition lia.
Qed.
Lemma two_through b C ms : throughout (memb 1) C ms -> throughout (occ (negb b)) C ms ->
 reserved (inside b) 2 C ms.
Proof. revert C;induction ms;intros C rootHeld other;[exact I|].
 destruct rootHeld as [R R'],other as [O O'];split;[destruct a;auto;intro;apply one_and_other;auto;apply memb_spec;auto|auto].
Qed.
Lemma before_lost_root h cap C ms w D : gplay (tpreds (S h)) cap C ms w D ->
 w=0 -> In 1 C -> ~In 1 D -> exists a M B, gplay (tpreds (S h)) cap C a M B /\ M=0 /\
 throughout (memb 1) C a /\ forall b,In (root b) B.
Proof.
 intro G;induction G as [C|C m B w ms z D move run IH];intros Z held lost;[contradiction|].
 destruct (in_dec Nat.eq_dec 1 B) as [R|N].
 - destruct (IH ltac:(lia) R lost) as (a&M&V&P&zero&all&roots).
   exists (m::a),(w+M),V;split;[econstructor;eassumption|];split;[lia|];split;auto.
   cbn [throughout];rewrite (step_board _ _ _ _ _ _ move);split;auto;apply memb_spec;auto.
 - exists [],0,C;split;[constructor|];split;auto;split;[cbn [throughout];split;auto;apply memb_spec;auto|].
   destruct move as [C v valid fresh guard space|C v I guard|C v I missing];try lia.
   + exfalso;apply N;right;auto.
   + assert (v=1) by (destruct (Nat.eq_dec v 1);auto;exfalso;apply N,in_del;auto).
     subst;apply (has_roots h);auto.
Qed.
Theorem no_free_clean_above_six j : 6<=j -> forall ms D,
 gplay (tpreds j) (j+3) [] ms 0 D -> sameb D [1] -> False.
Proof.
 destruct j as [|h];[lia|];intros height ms D run tidyD.
 destruct (gplay_back _ _ _ _ _ _ run eq_refl ltac:(split;[constructor|intros x I;contradiction])
   ltac:(cbn;lia) [1] ltac:(constructor;[simpl;tauto|constructor]) ltac:(intro x;symmetry;apply tidyD)) as (rev&C&back&length0&empty).
 assert (last:~In 1 C) by (intro I;apply (proj1 (empty 1)) in I;contradiction).
 destruct (before_lost_root _ _ _ _ _ _ back eq_refl ltac:(left;auto) last) as (pre&z&B&prefix&zero&all&roots);subst z.
 assert (bothEnd:both B=true) by (apply andb_true_iff;split;apply occ_root,roots).
 destruct (split_at_empty _ _ _ _ _ _ prefix eq_refl bothEnd) as (b&a&s&V&m&U&q&tail&t&E&total&A&off&step&rest&other&both0).
 assert (seg:gplay (tpreds (S h)) (S h+3) V (m::tail) (q+t) B) by (econstructor;eassumption).
 rewrite E in all;apply (throughout_split _ _ _ _ _ _ A) in all.
 destruct (extract _ _ _ _ _ _ b 2 seg (two_through _ _ _ all other)) as (ns&cost&Q&play&bound&img).
 rewrite (filtered_empty _ _ off) in play;cbn [map nodup] in play.
 replace (S h+3-2) with (h+2) in play by lia.
 pose proof (no_free_root_above_five h ltac:(lia) _ _ _ play (image_root _ _ _ img (roots b))) as pos.
 pose proof (single_budget b (m::tail));rewrite (count_all _ _ _ _ _ _ seg) in H;lia.
Qed.
Lemma segment_end_space pred cap C ms w D : gplay pred cap C ms w D ->
 length C<=cap -> length D<=cap.
Proof. induction 1;auto;intro space;apply IHgplay;destruct H;cbn;auto;try lia;
 unfold del;pose proof (filter_length_le (fun x=>negb (x=?v)) C);lia.
Qed.
Lemma find_failure pred cap C ms w D : gplay pred cap C ms w D -> forall good,
 throughout good C ms \/ exists a tail z t B, ms=a++tail /\ w=z+t /\
 gplay pred cap C a z B /\ good B=false /\ gplay pred cap B tail t D.
Proof.
 intro G;induction G as [C|C m B q ms t D mov rest IH];intro good.
 - destruct (good C) eqn:Z;[left;cbn;auto|right;exists [],[],0,0,C;repeat split;auto;constructor].
 - destruct (good C) eqn:Z.
   + destruct (IH good) as [T|(a&tail&x&y&V&E&H&P&F&R)].
     * left;cbn [throughout];rewrite (step_board _ _ _ _ _ _ mov);auto.
     * right;exists (m::a),tail,(q+x),y,V;rewrite E,H;split;[reflexivity|];split;[lia|];split;[econstructor;eassumption|auto].
   + right;exists [],(m::ms),0,(q+t),C;repeat split;auto using gplay_nil;econstructor;eassumption.
Qed.
Lemma always_fits b cap C ms :
 throughout (fun D=>length (filter (inside b) D)<=?cap) C ms ->
 fits cap (filter (inside b) C) (branch_trace (inside b) ms).
Proof.
 revert C;induction ms as [|m ms IH];intros C [_ T];[exact I|].
 specialize (IH _ T);destruct m as [v|v|v].
 - cbn [next_board filter] in IH;cbn [branch_trace filter sq].
   pose proof (throughout_start _ _ _ T) as room;cbn [next_board filter] in room.
   destruct (inside b v);auto;cbn [fits next_board];split;auto;apply Nat.leb_le in room;cbn [length] in room;lia.
 - cbn [branch_trace filter sq];cbn [next_board] in IH;
   change (fits cap (branch_board (inside b) (del v C)) (branch_trace (inside b) ms)) in IH.
   rewrite filtered_del in IH;destruct (inside b v);auto;cbn [fits next_board];auto.
 - cbn [branch_trace filter sq];cbn [next_board] in IH;
   change (fits cap (branch_board (inside b) (del v C)) (branch_trace (inside b) ms)) in IH.
   rewrite filtered_del in IH;destruct (inside b v);auto;cbn [fits next_board];auto.
Qed.
Lemma peak h cap C ms w D b : 1<=h -> gplay (tpreds (S h)) cap C ms w D ->
 occ b C=false -> In (root b) D -> exists a tail z t B, ms=a++tail /\ w=z+t /\
 gplay (tpreds (S h)) cap C a z B /\ h+2<=length (filter (inside b) B) /\ gplay (tpreds (S h)) cap B tail t D.
Proof.
 intros ht G init hit;destruct (find_failure _ _ _ _ _ _ G (fun B=>length (filter (inside b) B)<=?h+1)) as [always|found].
 - exfalso;pose proof (restrict_room _ _ (local_feeder h b) _ _ _ _ _ _ G (always_fits _ _ _ _ always)) as local.
   destruct (reindex _ _ _ _ _ _ _ local (trace_inside _ _) _ (NoDup_nodup _ _) (initial_image b C)) as (ns&z&Q&sub&L&T&img).
   unfold branch_board in sub;rewrite (filtered_empty _ _ init) in sub;cbn [map nodup] in sub.
   pose proof (a_tree_takes_two_more_than_its_height _ _ _ _ _ ht sub (image_root _ _ _ img hit));lia.
 - destruct found as (a&tail&z&t&B&E&K&P&Z&R);apply Nat.leb_gt in Z.
   exists a,tail,z,t,B;repeat split;auto;lia.
Qed.

Lemma small_start C : length C<=1 -> both C=false.
Proof. destruct C as [|x [|v rest]];simpl;auto;try lia. intros _.
 unfold both,occ;cbn [existsb];rewrite !orb_false_r;destruct (inside false x) eqn:E;auto.
 exact (apart false x E).
Qed.
Lemma lone_start_needs_mark h C ms w D : 6<=h -> length C<=1 -> ~In 1 C ->
 gplay (tpreds h) (h+2) C ms w D -> In 1 D -> 1<=w.
Proof.
 destruct h as [|h];[lia|];intros large small empty G hit.
 destruct (prefix_to_root _ _ _ _ _ _ G empty hit) as (pre&rest&cost&B&Eq&P&within&space&roots).
 destruct (last_branch_play _ _ _ _ _ _ P (small_start _ small) roots) as
  (b&a&s&V&tail&t&ns&z&Q&E&sum&pref&seg&off&cover&sub&less&r).
 replace (S h+2-1) with (h+2) in sub by lia.
 pose proof (no_free_root_above_five h ltac:(lia) _ _ _ sub r).
 pose proof (single_budget b tail);rewrite (count_all _ _ _ _ _ _ seg) in H0;lia.
Qed.
Lemma two_counts b C : length (filter (inside b) C)+length (filter (inside (negb b)) C)<=length C.
Proof. induction C as [|x C IH];cbn [filter length];auto. destruct (inside b x) eqn:V;
 [rewrite (apart _ _ V)|destruct (inside (negb b) x)];cbn [length];lia. Qed.
Lemma suffix_after_cross pred cap B m next w rest pre t P suffix good :
 gmstep pred cap B m next w -> throughout good next rest ->
 m::rest=pre++suffix -> gplay pred cap B pre t P -> pre<>[] -> throughout good P suffix.
Proof.
 destruct pre as [|u pre];[congruence|];intros move keep E G _;inversion E;subst.
 inversion G;subst.
 eapply throughout_split;[eassumption|].
 match goal with X:gmstep _ _ B _ ?Q _,Y:gmstep _ _ B _ ?V _ |- _ =>
   pose proof (step_board _ _ _ _ _ _ X) as EQ;pose proof (step_board _ _ _ _ _ _ Y) as EV;
   replace Q with V in * by congruence;assumption end.
Qed.
Lemma single_root D : length D<=1 -> In 1 D -> sameb D [1].
Proof. destruct D as [|x [|y D]];cbn;try lia;try contradiction.
 intros _ [->|[]];intro v;reflexivity.
Qed.
Lemma image_singleton b C Q : BoardFolding.image (rename b) (filter (inside b) C) Q ->
 forall v,In v Q <-> In v (nodup Nat.eq_dec (map (rename b) (filter (inside b) C))).
Proof. intros E v;rewrite (E v),nodup_In,in_map_iff;split;intros [x [I V]];exists x;auto. Qed.
Theorem cheaper_child h : 6<=h -> forall ms w D,
 gplay (tpreds (S h)) (S h+2) [] ms w D -> In 1 D ->
 exists ns n Q,gplay (tpreds h) (h+2) [] ns n Q /\ In 1 Q /\ length Q<h+2 /\ n<w.
Proof.
 intros tall ms cost D G hit.
 destruct (prefix_to_root _ _ _ _ _ _ G ltac:(simpl;tauto) hit) as (prefix&rest&t&B&whole&P&bound&slot&roots).
 assert (bothEnd:both B=true) by (apply andb_true_iff;split;apply occ_root,roots).
 destruct (split_at_empty _ _ _ _ _ _ P eq_refl bothEnd) as
  (b&pre&s&C&m&next&a&tail&z&E&sum&start&empty&move&suffix&other&kept).
 assert (run:gplay (tpreds (S h)) (S h+2) C (m::tail) (a+z) B) by (econstructor;eassumption).
 destruct (extract _ _ _ _ _ _ b 1 run (reserve_if _ _ _ _ _ other (opposite_reserves b)))
   as (ns&marks&Q&sub&low&img).
 rewrite (filtered_empty _ _ empty) in sub;cbn [map nodup] in sub.
 replace (S h+2-1) with (h+2) in sub by lia.
 assert (sizeQ:length Q <= length (filter (inside b) B)).
 { rewrite <- (map_length (rename b) (filter (inside b) B)).
   apply NoDup_incl_length;[apply (gplay_nodup _ _ _ _ _ _ sub);constructor|].
   intros x X;apply img in X as [v [V R]]. apply in_map_iff;exists v;auto. }
 assert (leftDown:In (root (negb b)) (filter (inside (negb b)) B)).
 { apply filter_In;split;[apply roots|apply is_root]. }
 assert (otherSize:0<length (filter (inside (negb b)) B)).
 { destruct (filter (inside (negb b)) B);cbn in *;[contradiction|lia]. }
 pose proof (two_counts b B) as partsFit.
 exists ns,marks,Q;split;[exact sub|];split;[exact (image_root _ _ _ img (roots b))|].
 split;[lia|]. assert (floorR:marks<=branch_marks (inside b) prefix) by (rewrite E,add_marks;lia).
 destruct (le_dec (S marks) cost) as [big|little];[lia|exfalso].
 assert (noL:branch_marks (inside (negb b)) prefix=0).
 { pose proof (disjoint_spending _ _ (apart b) prefix) as disjoint.
   rewrite (count_all _ _ _ _ _ _ P) in disjoint;lia. }
 destruct (peak h _ _ _ _ _ b ltac:(lia) run empty (roots b)) as
   (climb&after&u&v&high&parts&charge&up&height&down).
 assert (nonempty:climb<>[]).
 { intro eq;subst;inversion up;subst;rewrite (filtered_empty _ _ empty) in height;cbn [length] in height;lia. }
 assert (bothLater:throughout both high after) by (eapply suffix_after_cross;eassumption).
 assert (L:throughout (occ b) high after) by (eapply throughout_weaken;[|exact bothLater];intros X A;apply both_side,A).
 pose proof (gplay_join _ _ _ _ _ _ _ _ _ start up) as before.
 assert (size:length high<=S h+2) by (apply (segment_end_space _ _ _ _ _ _ before);cbn;lia).
 assert (tiny:length (filter (inside (negb b)) high)<=1) by (pose proof (two_counts b high);lia).
 set (small:=nodup Nat.eq_dec (map (rename (negb b)) (filter (inside (negb b)) high))).
 assert (smallsize:length small<=1).
 { unfold small;transitivity (length (map (rename (negb b)) (filter (inside (negb b)) high)));
   [apply NoDup_incl_length;[apply NoDup_nodup|intros x X;rewrite nodup_In in X;exact X]|rewrite map_length;auto]. }
 assert (all_cost:branch_marks (inside (negb b)) (pre++climb)=0 /\ branch_marks (inside (negb b)) after=0).
 { rewrite E,parts,!add_marks in noL;rewrite add_marks;lia. }
 destruct all_cost as [early late]. destruct (in_dec Nat.eq_dec 1 small) as [r|r].
 - destruct (extract _ _ _ _ _ _ (negb b) 0 before (reserve_zero _ _ _)) as (p&n&X&back&e&im).
   rewrite Nat.sub_0_r in back;cbn [filter map nodup] in back. assert (n=0) by lia;subst n.
   apply (no_free_clean_above_six h tall p X);[replace (h+3) with (S h+2) by lia;exact back|].
   intro x;rewrite (image_singleton _ _ _ im x);apply (single_root small smallsize r x).
 - assert (keepL:reserved (inside (negb b)) 1 high after).
   { eapply reserve_if;[exact L|intros X I;apply opposite_reserves;now rewrite negb_involutive]. }
   destruct (extract _ _ _ _ _ _ (negb b) 1 down keepL) as (p&n&X&back&e&im).
   change (gplay (tpreds h) (S h+2-1) small p n X) in back;replace (S h+2-1) with (h+2) in back by lia.
   pose proof (lone_start_needs_mark _ _ _ _ _ tall smallsize r back (image_root _ _ _ im (roots (negb b))));lia.
Qed.
Theorem one_more_level_with_spare h floor : 6<=h ->
 (forall ms w D,gplay (tpreds h) (h+2) [] ms w D -> In 1 D -> length D<h+2 -> floor<=w) ->
 forall ms w D,gplay (tpreds (S h)) (S h+2) [] ms w D -> In 1 D -> S floor<=w.
Proof.
 intros tall IH ms w D play root. destruct (cheaper_child h tall ms w D play root) as (ns&n&Q&right&hit&slot&less).
 specialize (IH _ _ _ right hit slot);lia.
Qed.

Theorem one_more_level h floor : 6<=h ->
 (forall ms w D,gplay (tpreds h) (h+2) [] ms w D -> In 1 D -> floor<=w) ->
 forall ms w D,gplay (tpreds (S h)) (S h+2) [] ms w D -> In 1 D -> S floor<=w.
Proof.
 intros high floorH;apply one_more_level_with_spare;[exact high|].
 intros ms w D run held spare;exact (floorH ms w D run held).
Qed.
Theorem all_height_last_penny_floor h : 6<=h -> forall ms w D,
 gplay (tpreds h) (h+2) [] ms w D -> In 1 D -> h-5<=w.
Proof.
 intro large;replace h with (6+(h-6)) by lia;induction (h-6) as [|n IH].
 - change (forall ms w D,gplay (tpreds 6) 8 [] ms w D -> In 1 D -> 1<=w).
   apply no_free_root_above_five;lia.
 - rewrite Nat.add_succ_r;replace (S (6+n)-5) with (S (6+n-5)) by lia.
   apply one_more_level;[lia|exact IH].
Qed.
End LastPennyFloor.
Print Assumptions LastPennyFloor.all_height_last_penny_floor.
Print Assumptions LastPennyFloor.no_free_clean_above_six.


Module GroupFloor.
(** Sizes and exposed subtree heights when a group is placed. A leaf belongs
    to its parent's group; a nonleaf child can instead be an earlier head. *)
Inductive pattern : nat->list nat->nat->Prop :=
| leaf : pattern 0 [] 1
| fork j left right c d :
  (pattern j left c \/ (0<j /\ left=[j] /\ c=0)) ->
  (pattern j right d \/ (0<j /\ right=[j] /\ d=0)) ->
  pattern (S j) (left++right) (1+c+d).
Section Physical.
Variables h sp M:nat.
Variable ms:list move.
Variable D:list nat.
Hypothesis play:gplay (tpreds h) sp [] ms M D.
Hypothesis once:NoDup (placed ms).
Hypothesis all:forall x,1<=x<2^S h -> In x (placed ms).
Notation head := (headb h ms).
Notation topof := (top h ms).
Notation time := (put_at ms).
Notation off := (off_at ms).
Definition marked t v := head v && (time v <? t).
Definition entry := (nat*nat)%type.
Fixpoint forest j v t : list entry := if marked t v then [(j,v)] else
 match j with 0=>[]|S i=>forest i (2*v) t++forest i (2*v+1) t end.
Fixpoint loose j v t : list nat := if marked t v then [] else
 match j with 0=>[v]|S i=>v::(loose i (2*v) t++loose i (2*v+1) t) end.
Definition heights (f:list entry) := map (@fst nat nat) f.
Definition roots (f:list entry) := map (@snd nat nat) f.
Lemma range j v : at_level h j v -> 1<=v<2^S h.
Proof. intro L;apply (proj1 (tpreds_cases _ _ (at_level_stored _ _ _ L))). Qed.
Lemma time_in j v : at_level h j v -> nth_error ms (time v)=Some(Place v).
Proof. intro L;destruct (placed_split _ _ (all _ (range _ _ L))) as [a [b E]].
 rewrite (put_at_place _ once _ _ _ E),E,nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity.
Qed.
Lemma pos_time j v i x : at_level h j v -> at_level h i x -> time v=time x -> v=x.
Proof. intros L K E;pose proof (time_in _ _ L);rewrite E,(time_in _ _ K) in H;congruence. Qed.
Lemma child_time i u v : at_level h i u -> (u=2*v \/ u=2*v+1) -> 1<=v ->
 time u<time v /\ time v<=off u.
Proof. intros L U pos;pose proof (range _ _ L) as R.
 pose proof (below_goes_first h sp M _ _ play once all u ltac:(destruct U;lia)) as H.
 rewrite (proj2 (half_is u v) U) in H;exact H.
Qed.
Lemma child_lasts i u v : at_level h i u -> (u=2*v \/ u=2*v+1) -> 1<=v ->
 time (topof v)<=off u.
Proof.
 intros L U vpos;destruct (head v) eqn:H.
 - rewrite top_head by auto;apply (proj2 (child_time _ _ _ L U vpos)).
 - assert (inner:v<2^h).
   { pose proof (range _ _ L);rewrite Nat.pow_succ_r' in H0;destruct U;lia. }
   pose proof (proj2 (not_a_head _ _ _ H) inner) as lift.
   assert (Z:In (Unplace (u/2)) ms) by (rewrite (proj2 (half_is u v) U);auto).
   pose proof (lifted_free_goes_first h sp M _ _ play once u ltac:(pose proof (range _ _ L);destruct U;lia) Z) as after.
   rewrite (proj2 (half_is u v) U) in after.
   pose proof (top_is_head h ms v vpos) as [Y bound].
   assert (v<>topof v) by congruence.
   pose proof (a_clump_is_down h sp M _ _ play once all _ v ltac:(rewrite Nat.pow_succ_r';lia) eq_refl H0);lia.
Qed.
Lemma enclosing j v : at_level h j v -> time v<=time (topof v).
Proof. intro L;destruct (Nat.eq_dec v (topof v)) as [E|N];[rewrite <-E;lia|].
 pose proof (a_clump_is_down h sp M _ _ play once all _ v (range _ _ L) eq_refl N);lia.
Qed.
Lemma top_root : topof 1=1.
Proof. apply top_head;reflexivity. Qed.

(** Exposed heads are already down and will still be down when the next
    enclosing head is placed. This remains true when branches interleave. *)
Lemma frontier_down j : forall v t,at_level h j v -> (marked t v=true -> t<=off v) -> t<=time(topof v) \/ marked t v=true ->
 forall y, In y (roots (forest j v t)) -> time y<t /\ t<=off y.
Proof.
 induction j;intros v t L V limit y I;cbn [forest] in I;destruct (marked t v) eqn:H.
 all:try (change (v=y \/ False) in I;destruct I as [<-|[]];specialize (V eq_refl);unfold marked in H;apply andb_true_iff in H as [_ E];apply Nat.ltb_lt in E;auto;fail).
 - contradiction.
 - unfold roots in I;rewrite map_app,in_app_iff in I.
   destruct (at_level_children _ _ _ L) as (LL&RR&pos&inner).
   assert (T:t<=time(topof v)) by (destruct limit;congruence).
   assert (child:forall u,at_level h j u -> (u=2*v \/ u=2*v+1) -> In y (roots (forest j u t)) -> time y<t /\ t<=off y).
   { intros u lev dir Iu;apply (IHj u t lev);auto.
     - intro;pose proof (child_lasts _ _ _ lev dir pos);lia.
     - destruct (head u) eqn:hu.
       + rewrite (top_head _ _ _ hu). destruct (Nat.lt_ge_cases (time u) t) as [Z|Z];[right|left;lia].
         unfold marked;rewrite hu;(apply Nat.ltb_lt;exact Z).
       + left;rewrite (top_step _ _ _ (proj1 (range _ _ lev)) hu),(proj2 (half_is u v) dir);auto. }
   destruct I;[apply (child (2*v) LL)|apply (child (2*v+1) RR)];auto.
Qed.
Lemma root_frontier t y : t<=time 1 -> In y (roots (forest h 1 t)) -> time y<t /\ t<=off y.
Proof.
 intros T I;eapply frontier_down;[apply root_level| |left;rewrite top_root;exact T|exact I].
 unfold marked;rewrite (proj2 (Nat.ltb_ge _ _) T),andb_false_r;discriminate.
Qed.
Lemma cut_in_tree j : forall v t,1<=v ->
 NoDup (roots (forest j v t)++loose j v t) /\ incl (roots (forest j v t)++loose j v t) (FastConstruction.postorder j v).
Proof.
 induction j;intros v t pos;cbn [forest loose];destruct (marked t v) eqn:K.
 all:try solve [split;[repeat constructor;cbn;tauto|intros x [<-|[]];cbn [FastConstruction.postorder];
   rewrite ?in_app_iff;cbn;tauto]].
 destruct (IHj (2*v) t ltac:(lia)) as [dL iL];destruct (IHj (2*v+1) t ltac:(lia)) as [dR iR].
 set (l:=roots (forest j (2*v) t)++loose j (2*v) t) in *.
 set (r:=roots (forest j (2*v+1) t)++loose j (2*v+1) t) in *.
 assert (distinct:NoDup ((v::l)++r)).
 { apply nodup_app_join;[constructor;auto;intro X;apply iL,FastConstruction.in_post,descb_ge in X;lia|auto|].
   intros x [<-|X] Y;apply iR,FastConstruction.in_post in Y;
   [apply descb_ge in Y;lia|apply iL,FastConstruction.in_post in X;eapply descb_apart;eassumption]. }
 unfold roots at 1 2;rewrite !map_app;fold (roots (forest j (2*v) t)) (roots (forest j (2*v+1) t)).
 assert (perm:Permutation ((v::l)++r)
  ((roots (forest j (2*v) t)++roots (forest j (2*v+1) t))++v::loose j (2*v) t++loose j (2*v+1) t)).
 { unfold l,r;cbn [app]. etransitivity;[|apply Permutation_middle].
   apply perm_skip;rewrite <-!app_assoc;apply Permutation_app_head,Permutation_app_swap_app. }
 split;[eapply Permutation_NoDup;eassumption|]. intros x X;apply (Permutation_in _ (Permutation_sym perm)) in X.
 cbn [FastConstruction.postorder];rewrite !in_app_iff;apply in_app_iff in X;destruct X as [[<-|X]|Y];auto.
 right;right;left;auto.
Qed.
Lemma descendant_time j : forall v t y,at_level h j v -> In y (loose j v t) -> time y<=time v.
Proof.
 induction j;intros v t y L Y;cbn [loose] in Y;destruct (marked t v);try contradiction.
 - destruct Y as [<-|[]];lia.
 - destruct Y as [<-|Y];[lia|];apply in_app_iff in Y;destruct (at_level_children _ _ _ L) as [LL [RR [pos B]]].
   destruct Y;[pose proof (IHj _ _ _ LL H);pose proof (child_time _ _ _ LL (or_introl eq_refl) pos)|
     pose proof (IHj _ _ _ RR H);pose proof (child_time _ _ _ RR (or_intror eq_refl) pos)];lia.
Qed.
Lemma loose_top j : forall v t y,at_level h j v -> time v<=t -> In y (loose j v t) -> topof y=topof v.
Proof.
 induction j;intros v t y L early Y;cbn [loose] in Y;destruct (marked t v);try contradiction.
 - destruct Y as [<-|[]];auto.
 - destruct Y as [<-|Y];auto. apply in_app_iff in Y;destruct (at_level_children _ _ _ L) as [LL [RR [pos B]]].
   assert (child:forall u,at_level h j u -> (u=2*v \/ u=2*v+1) -> In y (loose j u t) -> topof y=topof v).
   { intros u U dir I;pose proof (child_time _ _ _ U dir pos) as [timeU _].
     rewrite (IHj u t y U ltac:(lia) I). assert (K:head u=false).
     { destruct (head u) eqn:H;auto;exfalso;assert (V:marked t u=true) by
         (unfold marked;rewrite H;apply Nat.ltb_lt;lia).
       destruct j;cbn [loose] in I;rewrite V in I;contradiction. }
     rewrite (top_step _ _ _ (proj1 (range _ _ U)) K),(proj2 (half_is u v) dir);auto. }
   destruct Y;[apply (child _ LL)|apply (child _ RR)];auto.
Qed.
Lemma loose_not_yet j : forall v t p,In p (loose j v t) -> marked t p=false.
Proof. induction j;intros v t p I;cbn [loose] in I;destruct (marked t v) eqn:E;try contradiction;
 destruct I as [<-|I];auto;try contradiction;apply in_app_iff in I;destruct I;eauto. Qed.
Lemma frontier_is_marked j : forall v t p,In p (roots (forest j v t)) -> marked t p=true.
Proof. induction j;intros v t p I;cbn [forest] in I;destruct (marked t v) eqn:E;
 try (destruct I as [<-|[]];auto;fail);try contradiction.
 unfold roots in I;rewrite map_app,in_app_iff in I;destruct I;eauto. Qed.
Lemma forest_pattern j : forall v t,at_level h j v -> 1<v ->
 pattern j (heights (forest j v t)) (length (loose j v t)) \/
  (0<j /\ heights (forest j v t)=[j] /\ length (loose j v t)=0).
Proof.
 induction j;intros v t L pos;cbn [forest loose];destruct (marked t v) eqn:K.
 - unfold marked in K;apply andb_true_iff in K as [H _];unfold headb in H.
   rewrite (proj2 (Nat.eqb_neq v 1) ltac:(lia)), (proj2 (Nat.ltb_ge _ _) (at_level_leaf _ _ L)) in H;discriminate.
 - left;constructor.
 - right;repeat split;auto;lia.
 - left;destruct (at_level_children _ _ _ L) as [LL [RR B]];unfold heights;rewrite map_app;cbn [length];rewrite app_length.
   replace (S (length (loose j (2*v) t)+length (loose j (2*v+1) t))) with
    (1+length (loose j (2*v) t)+length (loose j (2*v+1) t)) by lia.
   apply fork;[apply (IHj _ _ LL)|apply (IHj _ _ RR)];lia.
Qed.
Lemma group_pattern j v : at_level h j v ->
 pattern j (heights (forest j v (time v))) (length (loose j v (time v))).
Proof.
 intro L;assert (O:marked (time v) v=false) by (unfold marked;rewrite Nat.ltb_irrefl,andb_false_r;auto).
 destruct j;cbn [forest loose];rewrite O;[constructor|].
 destruct (at_level_children _ _ _ L) as [LL [RR [V B]]];unfold heights;rewrite map_app;cbn [length];rewrite app_length.
 replace (S (length (loose j (2*v) (time v))+length (loose j (2*v+1) (time v)))) with
  (1+length (loose j (2*v) (time v))+length (loose j (2*v+1) (time v))) by lia.
 apply fork;apply forest_pattern;auto;lia.
Qed.
Lemma post_level j : forall v y,at_level h j v -> In y (FastConstruction.postorder j v) ->
 exists i,at_level h i y.
Proof.
 induction j;intros v y L I;cbn [FastConstruction.postorder] in I;[destruct I as [<-|[]];eauto|].
 rewrite !in_app_iff in I;destruct (at_level_children _ _ _ L) as [LL [RR _]].
 destruct I as [I|[I|[<-|[]]]];eauto.
Qed.
Definition transition j v t := exists i x other, at_level h i x /\ In x (FastConstruction.postorder j v) /\
 head x=true /\ time x=t /\ Permutation (forest j v t) (forest i x t++other) /\
 Permutation (forest j v (S t)) ((i,x)::other).
Lemma new_head j v t : at_level h j v -> marked t v=false -> marked (S t) v=true -> transition j v t.
Proof. intros L E F;pose proof F as gate;unfold marked in gate;apply andb_true_iff in gate as [K V];apply Nat.ltb_lt in V.
 assert (T:time v=t) by (unfold marked in E;rewrite K in E;apply Nat.ltb_ge in E;lia).
 exists j,v,[];split;auto;split;[destruct j;cbn [FastConstruction.postorder];rewrite ?in_app_iff;cbn;tauto|].
 split;auto;split;auto;rewrite app_nil_r;split;[reflexivity|destruct j;cbn [forest];rewrite F;reflexivity].
Qed.
Lemma old_head t v : marked t v=true -> marked (S t) v=true.
Proof. unfold marked;rewrite !andb_true_iff,!Nat.ltb_lt;intuition lia. Qed.
Lemma advance_forest j : forall v t,at_level h j v ->
 forest j v t=forest j v (S t) \/ transition j v t.
Proof.
 induction j;intros v t L;[|pose proof (at_level_children _ _ _ L) as [LL [RR pos]]].
 all:destruct (marked t v) eqn:E,(marked (S t) v) eqn:F.
 all:try solve [left;cbn [forest];rewrite E,F;auto].
 all:try solve [pose proof (old_head _ _ E);congruence].
 all:try solve [right;apply new_head;assumption].
 specialize (IHj (2*v) t LL) as left_event;destruct left_event as [left_same|left_changes].
 - destruct (IHj (2*v+1) t RR) as [right_same|change].
   + left;cbn [forest];rewrite E,F,left_same,right_same;auto.
   + destruct change as (i&x&other&lev&I&K&T&P&Q).
     right;exists i,x,(other++forest j (2*v) t);split;auto;split.
     * cbn [FastConstruction.postorder];rewrite !in_app_iff;auto.
     * split;auto;split;auto;cbn [forest];rewrite E,F,<-left_same;split.
       -- transitivity (forest j (2*v+1) t++forest j (2*v) t);[apply Permutation_app_comm|].
          rewrite app_assoc;apply Permutation_app_tail;auto.
       -- transitivity (forest j (2*v+1) (S t)++forest j (2*v) t);[apply Permutation_app_comm|].
          exact (Permutation_app_tail (forest j (2*v) t) Q).
 - destruct left_changes as (i&x&other&lev&I&K&T&P&Q).
   destruct (IHj (2*v+1) t RR) as [right_same|(z&y&other0&lev0&I0&K0&T0&P0&Q0)].
   + right;exists i,x,(other++forest j (2*v+1) t);split;auto;split.
     * cbn [FastConstruction.postorder];rewrite !in_app_iff;auto.
     * split;auto;split;auto;cbn [forest];rewrite E,F,<-right_same;split.
       -- rewrite app_assoc;apply Permutation_app_tail;auto.
       -- exact (Permutation_app_tail (forest j (2*v+1) t) Q).
   + exfalso;assert (x=y) by (eapply pos_time;[exact lev|exact lev0|lia]);subst y.
     apply FastConstruction.in_post in I,I0;eapply descb_apart;[apply pos|exact I|exact I0].
Qed.
Lemma group_bounds a x b j : at_level h j x -> ms=a++Place x::b -> head x=true ->
 let t:=length a in let c:=length (loose j x t) in
 c+length (forest h 1 t)<=sp /\ c+length (filter head (placed a))<=sp+M.
Proof.
 intros L E K;cbv zeta. pose proof (put_at_place _ once _ _ _ E) as T.
 pose proof (cut_in_tree j x (length a) (proj1 (range _ _ L))) as [distinct incl0].
 pose proof (cut_in_tree h 1 (length a) ltac:(lia)) as [distinct2 _].
 assert (nodes:forall y,In y (loose j x (length a)) -> exists i,at_level h i y).
 { intros y I;eapply post_level;[exact L|apply incl0,in_or_app;auto]. }
 assert (owns:forall y,In y (loose j x (length a)) -> topof y=x).
 { intros y I;rewrite (loose_top j x (length a) y L ltac:(lia) I),(top_head _ _ _ K);auto. }
 assert (lc:length (loose j x (length a))<=csize h ms x).
 { apply NoDup_incl_length;[eapply NoDup_app_remove_l;exact distinct|].
   intros y I;apply filter_In;split;[destruct (nodes _ I) as [i lev];apply all,(range _ _ lev)|apply Nat.eqb_eq,owns,I]. }
 pose proof (a_head_has_this_much_room _ _ _ _ _ play once all _ _ _ E K) as [_ [_ [bound _]]].
 split;[|lia]. pose proof play as play';rewrite E in play'.
 destruct (gplay_at_place _ _ _ _ _ _ _ _ play') as (z&B&prefix&Z&space&ready).
 assert (held:forall y,time y<length a -> length a<=off y -> In y B).
 { intros y X Y;apply (down_between h sp ms once _ _ _ _ y E prefix);auto. }
 assert (union:incl (loose j x (length a)++roots (forest h 1 (length a))) (x::B)).
 { intros y I;apply in_app_iff in I as [I|I].
   - destruct (Nat.eq_dec x y) as [->|N];[left;auto|right].
     destruct (nodes _ I) as [i lev];pose proof (a_clump_is_down _ _ _ _ _ play once all x y (range _ _ lev) (owns _ I) ltac:(congruence));apply held;lia.
   - right;pose proof (the_root_goes_last _ _ _ _ _ play once all x (range _ _ L)) as last.
     destruct (root_frontier (length a) y ltac:(lia) I);apply held;lia. }
 assert (nd:NoDup (loose j x (length a)++roots (forest h 1 (length a)))).
 { apply nodup_app_join;[eapply NoDup_app_remove_l;exact distinct|eapply NoDup_app_remove_r;exact distinct2|].
   intros y I V;pose proof (loose_not_yet _ _ _ _ I);pose proof (frontier_is_marked _ _ _ _ V);congruence. }
 pose proof (NoDup_incl_length nd union) as total;unfold roots in total;rewrite app_length,map_length in total;cbn [length] in total. exact (Nat.le_trans _ _ _ total space).
Qed.
Variable price:list nat->nat.
Hypothesis empty_price:price []=0.
Hypothesis unordered:forall A B,Permutation A B -> price A=price B.
Hypothesis allowed:forall k other fringe c prior,
 pattern k fringe c -> c+length (fringe++other)<=sp ->
 price (fringe++other)<=prior -> c+prior<=sp+M ->
 price (k::other)<=S prior.
Lemma empty_forest j : forall v,forest j v 0=[].
Proof. induction j;intro v;cbn [forest];unfold marked;
 assert (W:(time v<?0)=false) by (apply Nat.ltb_ge;lia);rewrite W,andb_false_r;auto;rewrite !IHj;auto.
Qed.
Theorem price_at_prefix a : forall rest,ms=a++rest ->
 price (heights (forest h 1 (length a)))<=length (filter head (placed a)).
Proof.
 induction a using rev_ind;intros rest E.
 - cbn [length];rewrite empty_forest;change (price []<=0);rewrite empty_price;auto.
 - assert (E0:ms=a++x::rest) by (rewrite E,<-app_assoc;auto).
   specialize (IHa _ E0). rewrite app_length;cbn [length];rewrite Nat.add_1_r.
   destruct (advance_forest h 1 (length a) (root_level h)) as [unchanged|(j&v&others&level&loc&K&T&P&Q)].
   + rewrite <-unchanged,placed_app,filter_app,app_length;lia.
   + pose proof (time_in _ _ level) as entry0;rewrite T,E0,nth_error_app2,Nat.sub_diag in entry0 by lia.
     inversion entry0;subst x.
     pose proof (group_bounds _ _ _ _ level E0 K) as [room clock].
     assert (P0:Permutation (heights (forest h 1 (length a)))
         (heights (forest j v (length a))++heights others)).
     { unfold heights;rewrite <-map_app;apply Permutation_map,P. }
     assert (Q0:Permutation (heights (forest h 1 (S (length a)))) (j::heights others))
       by (exact (Permutation_map (@fst nat nat) Q)).
     rewrite (unordered _ _ Q0),placed_app,filter_app,app_length;cbn [placed filter length];rewrite K.
     cbn [length];rewrite Nat.add_1_r.
     eapply allowed with (c:=length(loose j v (length a))) (fringe:=heights(forest j v (length a))).
     * rewrite <-T;apply group_pattern;auto.
     * rewrite <-(Permutation_length P0);unfold heights;rewrite map_length;exact room.
     * rewrite <-(unordered _ _ P0);exact IHa.
     * exact clock.
Qed.
Theorem root_price : price [h]<=length (filter head (placed ms)).
Proof.
 pose proof (price_at_prefix ms [] ltac:(rewrite app_nil_r;auto)) as B.
 assert (T:time 1<length ms) by (apply nth_error_Some;rewrite (time_in _ _ (root_level h));discriminate).
 assert (K:marked (length ms) 1=true) by (unfold marked;change ((time 1<?length ms)=true);apply Nat.ltb_lt;auto).
 destruct h;cbn [forest] in B;rewrite K in B;exact B.
Qed.
End Physical.
End GroupFloor.

Module GroupCheck.
Import GroupFloor.
Fixpoint insert (k:nat) (f:list nat) := match f with []=>[k]|x::xs=>
 if k<=?x then k::f else x::insert k xs end.
Definition sort := fold_right insert [].
Lemma insert_perm k f : Permutation (k::f) (insert k f).
Proof. induction f as [|x xs IH];cbn;auto;destruct (k<=?x);auto;transitivity (x::k::xs);auto using perm_swap,perm_skip. Qed.
Lemma sort_perm f : Permutation f (sort f).
Proof. induction f;cbn [sort fold_right];auto;etransitivity;[apply perm_skip;exact IHf|apply insert_perm]. Qed.
Lemma insert_comm a b f : insert a (insert b f)=insert b (insert a f).
Proof.
 induction f as [|x xs IH];cbn.
 - destruct (Nat.leb_spec a b),(Nat.leb_spec b a);auto;try lia;assert (a=b) by lia;subst;auto.
 - destruct (Nat.leb_spec b x),(Nat.leb_spec a x);cbn [insert];
   repeat match goal with |- context [if ?i<=? ?j then _ else _] => destruct (Nat.leb_spec i j) end;
   try lia;auto;try (assert (a=b) by lia;subst;reflexivity);f_equal;auto.
Qed.
Lemma sort_equal a b : Permutation a b -> sort a=sort b.
Proof. induction 1;cbn [sort fold_right];auto using insert_comm;congruence. Qed.
Lemma sort_join a b : sort(sort a++sort b)=sort(a++b).
Proof. apply sort_equal;apply Permutation_app;apply Permutation_sym,sort_perm. Qed.
Definition eq_list:=list_eq_dec Nat.eq_dec.
Definition entry_eq : forall x y:list nat*nat, {x=y}+{x<>y}.
Proof. decide equality;auto using Nat.eq_dec,eq_list. Defined.
Definition children j (items:list (list nat*nat)) := if j=?0 then items else ([j],0)::items.
Fixpoint options room j : list (list nat*nat) :=
 match j with 0=>[([],1)] | S n=>
 let child:=children n (options room n) in
 nodup entry_eq (flat_map (fun a=>flat_map (fun b=>
 let fringe:=sort (fst a++fst b) in let c:=1+snd a+snd b in
 if c+length fringe<=?room then [(fringe,c)] else []) child) child) end.
Lemma options_complete room j fringe c : pattern j fringe c -> c+length fringe<=room ->
 In (sort fringe,c) (options room j).
Proof.
 intro P;induction j as [|j IH] in fringe,c,P|-*;intro size;inversion P;subst.
 - left;auto.
 - cbn [options];apply nodup_In,in_flat_map;rewrite app_length in size.
   assert (part:forall F n,(pattern j F n \/ 0<j /\ F=[j] /\ n=0) -> n+length F<=room ->
     In (sort F,n) (children j (options room j))).
   { intros F n [Q|[J [-> ->]]] bound;unfold children;destruct (Nat.eqb_spec j 0);cbn [In] in *;eauto;lia. }
   exists (sort left,c0);split;[apply part;auto;lia|apply in_flat_map].
   exists (sort right,d);split;[apply part;auto;lia|]. cbn [fst snd];rewrite sort_join.
   rewrite <-(Permutation_length (sort_perm (left++right))),app_length,(proj2 (Nat.leb_le _ _) size);left;auto.
Qed.
Inductive table := tip | branch (left:table) (key:N) (forest:list nat) (bound:nat) (right:table).
Fixpoint key (f:list nat) : N := match f with []=>1%N|x::xs=>
 (N.shiftl (key xs) 3+N.of_nat (S x))%N end.
Fixpoint seek (v:N) db := match db with tip=>None|branch a i f n b=>
 match N.compare v i with Lt=>seek v a|Eq=>Some(f,n)|Gt=>seek v b end end.
Definition value db f := let sorted:=sort f in match seek (key sorted) db with
 Some(row,n)=>if eq_list row sorted then n else 0|None=>0 end.
Lemma same_value db x y : Permutation x y -> value db x=value db y.
Proof. intro P;unfold value;rewrite (sort_equal _ _ P);auto. Qed.
Definition combinations room marks db k other bound :=
 forallb (fun pair=>let prev:=fst pair++other in let c:=snd pair in
   negb ((c+length prev<=?room) && (c+value db prev<=?room+marks)) || (bound<=?S(value db prev))) (options room k).
Fixpoint choices room marks db past f bound :=
 match f with []=>true|k::tail=>combinations room marks db k (past++tail) bound &&
 choices room marks db (k::past) tail bound end.
Fixpoint check room marks db rows :=
 match rows with tip=>true|branch a i f n b=>choices room marks db [] f n &&
 check room marks db a && check room marks db b end.
Lemma checked_lookup room marks db rows v f n : check room marks db rows=true -> seek v rows=Some(f,n) ->
 choices room marks db [] f n=true.
Proof.
 induction rows;cbn;[discriminate|];rewrite !andb_true_iff;intros [[local L] R] got.
 destruct (N.compare v key0);eauto;inversion got;subst;auto.
Qed.
Lemma choose_one room marks db bound a f k : choices room marks db a f bound=true -> In k f ->
 exists rest, Permutation (a++f) (k::rest) /\ combinations room marks db k rest bound=true.
Proof.
 revert a;induction f as [|x xs IH];intros a C I;[contradiction|]. cbn [choices] in C;apply andb_true_iff in C as [H T].
 destruct I as [<-|I].
 - exists (a++xs);split;auto;apply Permutation_sym,Permutation_middle.
 - destruct (IH _ T I) as [rest [P J]];exists rest;split;auto;etransitivity;[apply Permutation_sym,Permutation_middle|exact P].
Qed.
Lemma value_rule room marks db k other fringe c prior : check room marks db db=true ->
 pattern k fringe c -> c+length (fringe++other)<=room ->
 value db (fringe++other)<=prior -> c+prior<=room+marks -> value db (k::other)<=S prior.
Proof.
 intros ok pat fit prev clock. unfold value at 1.
 destruct (seek (key (sort (k::other))) db) as [[row n]|] eqn:L;[|lia].
 destruct (eq_list row (sort (k::other))) as [->|D];[|lia].
 pose proof (checked_lookup _ _ _ _ _ _ _ ok L) as checked.
 assert (I:In k (sort (k::other))) by (eapply Permutation_in;[apply sort_perm|left;auto]).
 destruct (choose_one _ _ _ _ _ _ _ checked I) as [rest [P H]].
 cbn [app] in P; assert (perm:Permutation rest other).
 { apply Permutation_sym,Permutation_cons_inv with (a:=k);etransitivity;[apply sort_perm|exact P]. }
 unfold combinations in H;apply forallb_forall with (x:=(sort fringe,c)) in H.
 - cbn [fst snd] in H. assert (R:Permutation (sort fringe++rest) (fringe++other)) by
    (apply Permutation_app;auto;apply Permutation_sym,sort_perm).
   rewrite (Permutation_length R),(same_value _ _ _ R),(proj2 (Nat.leb_le _ _) fit),
     (proj2 (Nat.leb_le (c+value db (fringe++other)) (room+marks)) ltac:(lia)) in H;cbn [andb negb orb] in H;apply Nat.leb_le in H;lia.
 - apply options_complete;auto;rewrite app_length in fit;lia.
Qed.
Theorem no_fast_play h room marks db sp ms paid D :
 check room marks db db=true -> value db []=0 -> 2^(S h)-1<value db [h] ->
 sp<=room -> paid<=marks -> gplay (tpreds h) sp [] ms paid D -> gvisits (tpreds h) sp ms 1 ->
 length ms+sp=2*(2^(S h)-1) -> False.
Proof.
 intros checked zero impossible size toll play hit pace.
 assert (needs_all:forall w,In w (seq 1 (2^(S h)-1)) -> needs (tpreds h) 1 w).
 { intros w I;apply in_seq in I;apply the_root_needs_every_node;lia. }
 destruct (at_the_fastest_pace_every_node_is_placed_once _ _ _ _ _ 1 _ play hit (seq_NoDup _ _) needs_all
   ltac:(rewrite seq_length;exact pace)) as [once _].
 assert (all:forall v,1<=v<2^(S h) -> In v (placed ms)).
 { intros v range;eapply gvisits_placed,gvisits_needs;[apply the_root_needs_every_node;exact range|exact hit]. }
 assert (bound:value db [h]<=length(filter (headb h ms) (placed ms))).
 { apply (root_price h sp paid ms D play once all);auto using same_value.
   intros k other fringe c prior P R V B;eapply value_rule;[exact checked|exact P| |exact V|];lia. }
 assert (nodes:length (placed ms)<=length (seq 1 (2^(S h)-1))).
 { apply NoDup_incl_length;auto;intros v I;apply in_seq;pose proof (placed_in_tree _ _ _ _ _ play _ I);lia. }
 pose proof (filter_length_le (headb h ms) (placed ms));rewrite seq_length in nodes;lia.
Qed.
End GroupCheck.

Module ReleasedFoot.
Import LastPenny.
Section Ambient.
Variable h:nat.
Lemma bottom_held n c B : chain_ok h n c B -> In (rspine n c) B.
Proof. revert c;induction n;cbn;intros;[assumption|apply IHn;tauto]. Qed.
Lemma above_removed n c B x : rspine n c < x -> chain_ok h n c B ->
  chain_ok h n c (del x B).
Proof.
 revert c;induction n;intros c bigger held;cbn [rspine chain_ok] in *.
 - apply in_del;split;auto;lia.
 - destruct held as (off&left&node&tail). pose proof (rspine_le n (2*c+1)).
   split;[intro V;apply in_del in V;tauto|]. split;[apply in_del;intuition lia|].
   split;auto.
Qed.
Lemma release m c B room : 16<m<=47 -> chain_ok h m c B -> tidy h B ->
 length B+5<=room -> exists D,In c D /\ play h room B D 1.
Proof.
 intros bounds K good space. set (a:=m-16). set (z:=rspine a c).
 set (foot:=rspine 16 z).
 assert (full:chain_ok h (a+16) c B) by (replace (a+16) with m by (unfold a;lia);auto).
 pose proof (chain_ok_lower h 16 a c B full) as base; fold z in base.
 pose proof (chain_ok_upper h 16 a c B full) as upper; fold z in upper.
 destruct (chain_ok_top h 16 z B ltac:(lia) base) as [bare node].
 pose proof (bennett_chain h 4 16 ltac:(change (1<=16<=16);lia) room z B base good space) as build.
 assert (old:tidy h (z::B)) by (apply tidy_cons;auto;apply (stored_inner h z node)).
 assert (held:In foot (z::B)) by (right;apply bottom_held,base).
 pose proof (discard h room (z::B) foot held) as drop.
 set (reduced:=del foot (z::B)).
 assert (tid:tidy h reduced).
 { unfold tidy,reduced,del. split;[apply NoDup_filter;apply old|].
   intros x V;apply filter_In in V;apply old;tauto. }
 assert (below:z<foot) by (apply rspine_lt;lia).
 assert (chain:chain_ok h a c reduced) by (apply above_removed;auto).
 pose proof (del_length_nodup foot (z::B) (proj1 old) held) as freed.
 change (S (length reduced)=S (length B)) in freed.
 destruct (climb_free h 5 a c reduced room ltac:(unfold a;change (m-16<32);lia)
   chain tid ltac:(lia)) as [t rise].
 exists (stops 5 a c++reduced). split.
 - apply in_or_app;left;apply stops_root;unfold a;change (0<m-16<32);lia.
 - change 1 with (0+1+0). eapply join;[|eapply free;exact rise].
   eapply join;[eapply free;exact build|exact drop].
Qed.
Theorem construction : 36<=h<=51 -> exists ms D w,
 gplay (tpreds h) (h+2) [] ms w D /\ In 1 D /\ w<=h-4.
Proof.
 intro range. set (m:=h-4). assert (eqh:4+m=h) by (unfold m;lia).
 assert (level:at_level h (4+m) 1) by (rewrite eqh;apply root_level).
 assert (good:tidy h []) by (split;[constructor|intros x []]).
 assert (apart:clear_of (4+m) 1 []) by (intros x []).
 pose proof (spine_marked h m 1 [] (h+2) ltac:(lia) level good apart ltac:(simpl;lia)) as prep.
 destruct (spine_board h 4 m 1 [] level good apart) as (tid&size&chain).
 destruct (release m 1 (spineB m 1 []) (h+2) ltac:(unfold m;lia) chain tid ltac:(simpl in size;lia))
   as (F&hit&rise).
 destruct (join h _ _ _ _ _ _ prep rise [] (NoDup_nil _) (sameb_refl _)) as (ms&D&w&G&W&same).
 exists ms,D,w;split;auto;split;[apply same,hit|lia].
Qed.
End Ambient.
End ReleasedFoot.
Print Assumptions ReleasedFoot.construction.

Module Graft.
Local Arguments Nat.mul : simpl never.
Local Arguments Nat.pow : simpl never.
Definition addr v x := if x=?0 then 0 else (v-1)*2^(Nat.log2 x)+x.
Lemma addr_pos v x : 0<x -> addr v x=(v-1)*2^(Nat.log2 x)+x.
Proof. intro P;unfold addr;rewrite (proj2 (Nat.eqb_neq x 0) ltac:(lia));auto. Qed.
Lemma addr_root v : 1<=v -> addr v 1=v.
Proof. intro;rewrite addr_pos by lia;cbn [Nat.log2];change ((v-1)*1+1=v);lia. Qed.
Lemma strict v a b : a<b -> addr v a<addr v b.
Proof. intro earlier;destruct a as [|a].
 - change (0<addr v b). rewrite (addr_pos v b earlier). exact (Nat.lt_le_trans _ _ _ earlier (Nat.le_add_l _ _)).
 - rewrite !addr_pos by lia.
   assert (2^Nat.log2 (S a)<=2^Nat.log2 b) by (apply Nat.pow_le_mono_r;[lia|apply Nat.log2_le_mono;lia]).
   nia.
Qed.
Lemma injective v x y : addr v x=addr v y -> x=y.
Proof. intros eq;destruct (Nat.lt_trichotomy x y) as [L|[E|G]];auto;
 [pose proof(strict v x y L)|pose proof(strict v y x G)];lia. Qed.
Lemma addr_bounds v x : 0<v -> 0<x -> v*2^Nat.log2 x<=addr v x<(v+1)*2^Nat.log2 x.
Proof. intros V X;rewrite addr_pos by lia. pose proof (Nat.log2_spec x X).
 rewrite Nat.pow_succ_r' in H. destruct v;[lia|];replace (S v-1) with v by lia;nia. Qed.
Lemma children v x : 0<x -> addr v (2*x)=2*addr v x /\ addr v (2*x+1)=2*addr v x+1.
Proof. intro X;rewrite !addr_pos by lia;rewrite Nat.log2_double,Nat.log2_succ_double by lia.
 rewrite Nat.pow_succ_r';split;ring. Qed.
Section Inside.
Variables h k v:nat.
Hypothesis level:at_level h k v.
Lemma depth x : tpreds k x<>[] -> Nat.log2 x<=k.
Proof. intro st;destruct (tpreds_cases k x st) as [[X upper] _].
 pose proof (Nat.log2_spec x ltac:(lia)).
 pose proof (proj2 (Nat.pow_lt_mono_r_iff 2 (Nat.log2 x) (S k) ltac:(lia)) ltac:(lia));lia.
Qed.
Lemma in_subtree x : tpreds k x<>[] -> descb k v (addr v x)=true.
Proof. intro st;destruct level as (j&sum&lo&hi);pose proof (Nat.pow_nonzero 2 j ltac:(lia)).
 destruct (tpreds_cases k x st) as [[X up] _].
 pose proof(addr_bounds v x ltac:(lia) ltac:(lia)) as B.
 apply descb_spec;exists (Nat.log2 x);split;[apply depth,st|].
 symmetry;eapply Nat.div_unique with (r:=addr v x-v*2^Nat.log2 x);nia.
Qed.
Lemma nested_level x : tpreds k x<>[] -> at_level h (k-Nat.log2 x) (addr v x).
Proof. intro st;destruct level as (j&sum&lo&hi);pose proof (Nat.pow_nonzero 2 j ltac:(lia)).
 destruct (tpreds_cases k x st) as [[X up] _]. pose proof(depth x st).
 pose proof(addr_bounds v x ltac:(lia) ltac:(lia)) as B.
 exists (j+Nat.log2 x);split;[lia|]. rewrite Nat.pow_add_r,Nat.pow_succ_r',Nat.pow_add_r.
 rewrite Nat.pow_succ_r' in hi;nia.
Qed.
Lemma feeder x : tpreds k x<>[] ->
 tpreds h (addr v x)=map (addr v) (tpreds k x).
Proof.
 intro st;pose proof (nested_level x st) as L.
 destruct (tpreds_cases k x st) as [[X up] [[inner K]|[leaf K]]].
 - pose proof (Nat.log2_spec x ltac:(lia)) as logX.
   assert (less:Nat.log2 x<k) by (apply (proj2 (Nat.pow_lt_mono_r_iff 2 _ _ ltac:(lia)));lia).
   replace (k-Nat.log2 x) with (S (k-Nat.log2 x-1)) in L by lia.
   destruct (at_level_children h _ _ L) as [_ [_ [V innerV]]].
   destruct (tpreds_cases h _ (at_level_stored h _ _ L)) as [_ [[_ H]|[H _]]];[|lia].
   rewrite H,K;cbn [map]. destruct (children v x ltac:(lia));congruence.
 - pose proof (Nat.log2_spec x ltac:(lia)).
   assert (k<=Nat.log2 x) by (pose proof (proj2 (Nat.pow_lt_mono_r_iff 2 k (S (Nat.log2 x)) ltac:(lia)) ltac:(lia));lia).
   replace (k-Nat.log2 x) with 0 in L by lia. pose proof (at_level_leaf h _ L).
   destruct (tpreds_cases h _ (at_level_stored h _ _ L)) as [_ [[U _]|[_ U]]];[lia|].
   rewrite U,K;reflexivity.
Qed.
End Inside.
Section Replay.
Variables h k v:nat.
Hypothesis level:at_level h k v.
Variable frame:list nat.
Hypothesis apart:clear_of k v frame.
Definition board C:=map (addr v) C++frame.
Lemma member C x : tpreds k x<>[] -> (In (addr v x) (board C) <-> In x C).
Proof. intro valid;unfold board;rewrite in_app_iff,in_map_iff. split.
 - intros [[y [eq I]]|I];[apply injective in eq;now subst|].
   specialize (apart _ I). rewrite (in_subtree _ _ _ level _ valid) in apart;discriminate.
 - intro I;left;exists x;auto.
Qed.
Lemma local_source x u : tpreds k x<>[] -> In u (tpreds k x) -> tpreds k u=[] -> u=0.
Proof. intros valid I free;destruct (tpreds_cases k x valid) as [[above below] [[inner K]|[_ K]]];
 rewrite K in I;cbn [In] in I;[|intuition congruence].
 destruct I as [<-|[<-|[]]];exfalso;revert free;apply tpreds_stored;rewrite Nat.pow_succ_r';lia.
Qed.
Lemma guarded C X x u : tpreds k x<>[] -> In u (tpreds k x) -> sameb X (board C) ->
 (covered (tpreds h) X (addr v u) <-> covered (tpreds k) C u).
Proof.
 intros valid I eq. unfold covered. destruct (tpreds k u) as [|y us] eqn:K.
 - assert (u=0) by (eapply local_source;eassumption). subst;cbn [addr];intuition.
 - assert (ok:tpreds k u<>[]) by congruence.
   pose proof (at_level_stored _ _ _ (nested_level _ _ _ level _ ok)).
   rewrite (eq (addr v u)),(member C u ok). intuition discriminate.
Qed.
Lemma subtract C X x : tpreds k x<>[] -> sameb X (board C) ->
 sameb (del (addr v x) X) (board (del x C)).
Proof.
 intros valid eq y. unfold board in *. rewrite in_del,(eq y),!in_app_iff,!in_map_iff.
 split.
 - intros [[[z [E I]]|I] neq];[left;exists z;split;auto;apply in_del;intuition congruence|auto].
 - intros [[z [E I]]|I].
   + apply in_del in I as [I N];split;[left;exists z;auto|intro eq';apply N;apply (injective v);congruence].
   + split;[auto|intro E;subst y;specialize (apart _ I);rewrite (in_subtree _ _ _ level _ valid) in apart;discriminate].
Qed.
Theorem replay sp C ms w D : gplay (tpreds k) sp C ms w D ->
 (forall x,In x C -> tpreds k x<>[]) -> forall X,
 NoDup X -> sameb X (board C) ->
 exists ns Q, gplay (tpreds h) (length frame+sp) X ns w Q /\ sameb Q (board D).
Proof.
 intro G;induction G as [C|C m B a ms w D step moves IH];intros stored X nd eq.
 - exists [],X;split;auto;constructor.
 - assert (next:exists n Y,gmstep (tpreds h) (length frame+sp) X n Y a /\ sameb Y (board B)).
   { destruct step as [C x valid fresh ready space|C x I ready|C x I missing].
     - exists (Place (addr v x)),(addr v x::X);split.
       + constructor.
         * apply (at_level_stored _ _ _ (nested_level _ _ _ level _ valid)).
         * rewrite (eq _),(member C x valid);auto.
         * intros u U;rewrite (feeder _ _ _ level _ valid) in U;apply in_map_iff in U as [z [<- Z]].
           apply (guarded C X x z valid Z eq),ready,Z.
         * pose proof (sameb_length _ _ nd eq);unfold board in H;rewrite app_length,map_length in H;lia.
       + intro y;cbn [board map app In];change (addr v x=y \/ In y X <-> addr v x=y \/ In y (board C));rewrite (eq y);tauto.
     - pose proof(stored _ I) as valid. exists (Unplace (addr v x)),(del (addr v x) X);split;[|apply subtract;auto].
       constructor;[apply eq,member;auto|]. intros u U;rewrite (feeder _ _ _ level _ valid) in U;
       apply in_map_iff in U as [z [<- Z]];apply (guarded C X x z valid Z eq),ready,Z.
     - pose proof(stored _ I) as valid. exists (Merge (addr v x)),(del (addr v x) X);split;[|apply subtract;auto].
       constructor;[apply eq,member;auto|]. destruct missing as (z&Z&absent);exists (addr v z);split.
       + rewrite (feeder _ _ _ level _ valid);apply in_map;auto.
       + rewrite (guarded C X x z valid Z eq);auto. }
   destruct next as (n&Y&action&rep).
   assert (storedB:forall x,In x B -> tpreds k x<>[]) by (destruct step;intros y Hm;
     [destruct Hm as [<-|I];auto|apply in_del in Hm;apply stored;tauto|apply in_del in Hm;apply stored;tauto]).
   assert (ndY:NoDup Y) by (destruct action;[constructor;auto|apply NoDup_filter;auto|apply NoDup_filter;auto]).
   destruct (IH storedB _ ndY rep) as (ns&Q&rest&fin).
   exists (n::ns),Q;split;auto;econstructor;eassumption.
Qed.
End Replay.

End Graft.

Module Crown.
Import LastPenny.
Definition clean_word : list nat := [
   64;65;32;65;64;66;67;33;67;66;16;66;67;33;67;66;64;65;32;65;
   64;68;69;34;69;68;70;71;35;71;70;17;8;17;70;71;35;71;70;68;
   69;34;69;68;64;65;32;65;64;66;67;33;67;66;16;66;67;33;67;66;
   64;65;32;65;64;72;73;36;73;72;74;75;37;75;74;18;74;75;37;75;
   74;72;73;36;73;72;76;77;38;77;76;78;79;39;79;78;19;9;19;4;
   19;9;19;78;79;39;79;78;76;77;38;77;76;72;73;36;73;72;74;75;
   37;75;74;18;74;75;37;75;74;72;73;36;73;72;64;65;32;65;64;66;
   67;33;67;66;16;66;67;33;67;66;64;65;32;65;64;68;69;34;69;68;
   70;71;35;71;70;17;8;17;70;71;35;71;70;68;69;34;69;68;64;65;
   32;65;64;66;67;33;67;66;16;66;67;33;67;66;64;65;32;65;64;80;
   81;40;81;80;82;83;41;83;82;20;82;83;41;83;82;80;81;40;81;80;
   84;85;42;85;84;86;87;43;87;86;21;10;21;86;87;43;87;86;84;85;
   42;85;84;80;81;40;81;80;82;83;41;83;82;20;82;83;41;83;82;80;
   81;40;81;80;88;89;44;89;88;90;91;45;91;90;22;90;91;45;91;90;
   88;89;44;89;88;92;93;46;93;92;94;95;47;95;94;23;11;23;5;2;
   5;23;11;23;94;95;47;95;94;92;93;46;93;92;88;89;44;89;88;90;
   91;45;91;90;22;90;91;45;91;90;88;89;44;89;88;80;81;40;81;80;
   82;83;41;83;82;20;82;83;41;83;82;80;81;40;81;80;84;85;42;85;
   84;86;87;43;87;86;21;10;21;86;87;43;87;86;84;85;42;85;84;80;
   81;40;81;80;82;83;41;83;82;20;82;83;41;83;82;80;81;40;81;80;
   64;65;32;65;64;66;67;33;67;66;16;66;67;33;67;66;64;65;32;65;
   64;68;69;34;69;68;70;71;35;71;70;17;8;17;70;71;35;71;70;68;
   69;34;69;68;64;65;32;65;64;66;67;33;67;66;16;66;67;33;67;66;
   64;65;32;65;64;72;73;36;73;72;74;75;37;75;74;18;74;75;37;75;
   74;72;73;36;73;72;76;77;38;77;76;78;79;39;79;78;19;9;19;4;
   19;9;19;78;79;39;79;78;76;77;38;77;76;72;73;36;73;72;74;75;
   37;75;74;18;74;75;37;75;74;72;73;36;73;72;64;65;32;65;64;66;
   67;33;67;66;16;66;67;33;67;66;64;65;32;65;64;68;69;34;69;68;
   70;71;35;71;70;17;8;17;70;71;35;71;70;68;69;34;69;68;64;65;
   32;65;64;66;67;33;67;66;16;66;67;33;67;66;64;65;32;65;64;96;
   98;97;99;48;49;24;48;100;96;102;97;101;98;99;103;50;100;101;51;25;
   102;12;25;102;51;104;102;100;103;101;50;96;100;101;97;48;24;106;48;105;
   96;98;97;99;49;98;99;107;52;53;104;26;53;108;106;110;107;104;52;109;
   104;105;111;54;108;109;55;27;110;13;111;6;13;27;108;109;54;104;108;105;
   109;52;104;110;105;111;55;106;110;111;107;53;26;96;53;98;106;104;107;105;
   52;97;104;105;99;48;96;97;49;24;49;100;98;101;99;50;100;96;101;97;
   48;102;96;97;103;51;102;25;12;96;25;102;51;98;102;100;103;101;50;97;
   100;101;99;48;96;49;24;112;49;114;98;113;99;96;48;96;97;115;56;57;
   112;28;57;116;114;118;115;112;56;117;112;113;119;58;116;117;59;29;118;14;
   29;118;59;112;118;113;119;56;112;116;113;117;58;114;116;117;115;57;28;120;
   57;122;114;112;115;113;56;121;112;113;123;60;120;121;61;30;61;124;122;125;
   123;62;124;120;125;121;60;126;120;121;127;63;126;31;127;15;31;7;62;3;
   7;1;2;7;3;6;7;124;125;62;124;31;15;120;31;124;62;122;124;126;
   125;127;63;121;126;127;123;60;120;61;30;112;61;116;122;114;123;120;60;118;
   120;121;113;56;112;117;113;58;116;115;117;57;114;119;115;59;118;28;119;29;
   14;28;112;29;116;113;56;118;112;114;113;115;57;117;114;115;119;58;116;117;
   59;118;119].
Lemma clean_six : exists ms,gplay (tpreds 6) 8 [] ms 3 [1].
Proof.
 assert (trace:CountedPlays.replay (tpreds 6) 8 [] clean_word=Some (3,[1])) by (vm_compute;reflexivity).
 destruct (CountedPlays.replay_sound _ _ _ _ _ _ trace) as (ms&P&_);eauto.
Qed.
Lemma more_room pred s t C ms w D : s<=t -> gplay pred s C ms w D -> gplay pred t C ms w D.
Proof. intros space run;induction run;[constructor|econstructor;[eapply gmstep_more_room;eassumption|eassumption]]. Qed.
Lemma tidy_six h : clean_with h 6 8 3.
Proof.
 intros v level room C good clear space X nd eq. destruct clean_six as (ms&P).
 destruct (Graft.replay h 6 v level C clear _ _ _ _ _ P ltac:(intros x []) X nd eq)
 as (ns&Q&run&endQ).
 assert (0<v) by (destruct level as (i&total&lo&hi);pose proof(Nat.pow_nonzero 2 i ltac:(lia));lia).
 exists ns,Q,3;split;[eapply more_room;eassumption|]. split;[lia|].
 unfold Graft.board in endQ;cbn [map app] in endQ;rewrite Graft.addr_root in endQ by lia;exact endQ.
Qed.
Lemma six_spine h m c C room : 6+m<=133 -> at_level h (6+m) c -> tidy h C -> clear_of (6+m) c C ->
 length C+(6+m+2)<=room -> play h room C (spineB m c C) (3+m).
Proof.
 revert c C room;induction m;intros c C room range level good apart space.
 - rewrite Nat.add_0_r in *;cbn [spineB];eapply tidy_six;eauto.
 - replace (6+S m) with (S (6+m)) in level,apart by lia.
   destruct (frame_step h (6+m) c C level good apart) as (A&B&inner&fresh&clr&tid&off).
   cbn [spineB]. replace (3+S m) with (1+(3+m)) by lia.
   eapply join with (D:=(2*c)::C).
   + apply (clean_through_132 h (6+m) ltac:(lia) _ A room C good clr);lia.
   + apply IHm;auto;simpl;lia.
Qed.
Theorem through_133 h : 6<=h<=133 -> exists ms w D,
 gplay (tpreds h) (h+2) [] ms w D /\ In 1 D /\ w<=h-3.
Proof.
 intro bounds. set (m:=h-6). assert (E:6+m=h) by (unfold m;lia).
 assert (level:at_level h (6+m) 1) by (rewrite E;apply root_level).
 assert (good:tidy h []) by (split;[constructor|intros x []]).
 assert (apart:clear_of (6+m) 1 []) by (intros x []).
 pose proof (six_spine h m 1 [] (h+2) ltac:(lia) level good apart ltac:(simpl;lia)) as prep.
 destruct (spine_board h 6 m 1 [] level good apart) as (tid&size&chain).
 destruct (climb_free h 7 m 1 (spineB m 1 []) (h+2) ltac:(change(m<128);lia) chain tid ltac:(simpl in size;lia)) as (t&rise).
 destruct (join h _ _ _ _ _ _ prep (free h _ _ _ _ rise) [] (NoDup_nil _) (sameb_refl _)) as (ms&D&w&G&W&same).
 exists ms,w,D;split;auto;split;[apply same|lia]. apply in_app_iff.
 destruct m as [|m];[right;left;auto|left;apply stops_root;change (0<S m<128);lia].
Qed.
End Crown.
Print Assumptions Crown.through_133.

Module SparePrice.
Import LastPenny LastPennyFloor.
Definition affordable h n spare := exists ms w D,gplay (tpreds h) (h+2) [] ms w D /\
 w<=n /\ In 1 D /\ (spare=true -> length D<h+2).
Lemma assemble h w ms Q : 6<=h<=132 -> gplay (tpreds h) (h+2) [] ms w Q -> In 1 Q ->
 length Q<h+2 -> affordable (S h) (S w) false.
Proof.
 intros bounds run root small.
 destruct (frame_step (S h) h 1 [] (root_level _) ltac:(split;[constructor|intros x []]) ltac:(intros x []))
 as (A&B&inner&fresh&clear&tid&apart).
 change (at_level (S h) h 2) in A;change (at_level (S h) h 3) in B.
 change (clear_of h 3 [2]) in apart.
 destruct (clean_through_132 (S h) h bounds 2 A (S h+2) [] ltac:(split;[constructor|intros x []]) clear
     ltac:(simpl;lia) [] (NoDup_nil _) (sameb_refl _)) as (msL&left&wL&clean&paid&one).
 destruct (Graft.replay (S h) h 3 B [2] apart _ _ _ _ _ run ltac:(intros x []) left
     (gplay_nodup _ _ _ _ _ _ clean (NoDup_nil _)) one) as (ns&Z&raise&rep).
 replace (length [2]+(h+2)) with (S h+2) in raise by (simpl;lia).
 assert (L:In 2 Z) by (apply rep;apply in_or_app;right;left;auto).
 assert (R:In 3 Z).
 { apply rep,in_or_app;left;replace 3 with (Graft.addr 3 1) by reflexivity;apply in_map;auto. }
 assert (top:~In 1 Z).
 { intro found;apply rep in found;unfold Graft.board in found;apply in_app_iff in found as [I|[E|[]]];[|discriminate].
   apply in_map_iff in I as (x&E&I). destruct x as [|x];[discriminate|].
   assert (Graft.addr 3 1<=Graft.addr 3 (S x)).
   { destruct x;[lia|pose proof(Graft.strict 3 1 (S (S x)) ltac:(lia));lia]. }
   change (3<=Graft.addr 3 (S x)) in H;lia. }
 pose proof (sameb_length _ _ (gplay_nodup _ _ _ _ _ _ raise (gplay_nodup _ _ _ _ _ _ clean (NoDup_nil _))) rep) as lengthZ.
 unfold Graft.board in lengthZ;rewrite app_length,map_length in lengthZ;cbn [length] in lengthZ.
 assert (place:gmstep (tpreds (S h)) (S h+2) Z (Place 1) (1::Z) 0).
 { constructor;[apply (at_level_stored _ _ _ (root_level _))|exact top| |lia].
   destruct (tpreds_cases (S h) 1 (at_level_stored _ _ _ (root_level _))) as [_ [[_ E]|[F _]]].
   - rewrite E;intros u [<-|[<-|[]]];right;assumption.
   - rewrite Nat.pow_succ_r' in F;pose proof (Nat.pow_nonzero 2 h ltac:(lia));lia. }
 pose proof (gplay_single _ _ _ _ _ place) as last.
 exists (msL++ns++[Place 1]),(wL+(w+0)),(1::Z).
 split;[eapply gplay_join;[exact clean|eapply gplay_join;eassumption]|].
 split;[lia|];split;[left;auto|discriminate].
Qed.
Theorem price_with_one_spare h n : 6<=h<=132 ->
 (affordable (S h) (S n) false <-> affordable h n true).
Proof.
 intro range;split.
 - intros (ms&w&D&G&cost&hit&_).
   destruct (cheaper_child h ltac:(lia) ms w D G hit) as (xs&m&B&play&root&spare&less).
   exists xs,m,B;intuition lia.
 - intros (ms&w&D&G&cost&hit&spare).
   destruct (assemble h w ms D range G hit (spare eq_refl)) as (xs&m&B&play&paid&R&space).
   exists xs,m,B;intuition lia.
Qed.
End SparePrice.
Print Assumptions SparePrice.price_with_one_spare.

Module LastPennyGuard.
Import LastPennyFloor RelativeBranch ReservedBranch ConfinedPlay.
Lemma unmarked_root_stays h ms D : 6<=h -> gplay (tpreds h) (h+3) [1] ms 0 D -> D<>[].
Proof.
 intros high run empty;subst. assert (tidy1:tidy h [1]).
 { split;[constructor;[simpl;tauto|constructor]|intros x [<-|[]];apply(at_level_stored h _ _ (root_level h))]. }
 destruct (gplay_back _ _ _ _ _ _ run eq_refl tidy1 ltac:(simpl;lia) [] (NoDup_nil _) (sameb_refl _)) as (xs&B&back&len&endB).
 eapply no_free_clean_above_six;eassumption.
Qed.
Lemma singleton_cost h C ms w D : 8<=h -> length C<=1 -> ~In 1 C ->
 gplay (tpreds h) (h+2) C ms w D -> In 1 D -> 2<=w.
Proof.
 destruct h as [|h];[lia|];intros height small initial run goal.
 destruct (prefix_to_root _ _ _ _ _ _ run initial goal) as (pre&rest&cost&B&E&P&bound&space&roots).
 destruct (last_branch_play _ _ _ _ _ _ P (small_start _ small) roots) as
   (b&a&s&V&tail&t&ns&z&Q&parts&total&A&T&off&cover&sub&Z&rootQ).
 replace (S h+2-1) with (h+2) in sub by lia.
 pose proof (all_height_last_penny_floor h ltac:(lia) _ _ _ sub rootQ).
 pose proof (single_budget b tail);rewrite (count_all _ _ _ _ _ _ T) in H0;lia.
Qed.
Lemma throughout_join pred cap C ms w D : gplay pred cap C ms w D -> forall good rest,
 throughout good C ms -> throughout good D rest -> throughout good C (ms++rest).
Proof.
 induction 1 as [C|C m B z ms w D step run IH];intros good rest here there;[exact there|].
 cbn [app throughout] in *;rewrite (step_board _ _ _ _ _ _ step) in *;split;[apply here|apply IH;tauto].
Qed.
Lemma last_side_stays h C ms w D b : 6<=h ->
 gplay (tpreds (S h)) (h+3) C ms w D ->
 nodup Nat.eq_dec (map (rename b) (filter (inside b) C))=[1] ->
 branch_marks (inside b) ms=0 -> throughout (occ b) C ms.
Proof.
 intros high G start noCost;destruct(find_failure _ _ _ _ _ _ G (occ b)) as [yes|bad];auto;exfalso.
 destruct bad as (pre&rest&z&t&B&E&sum&P&off&R);rewrite E,add_marks in noCost.
 destruct (extract _ _ _ _ _ _ b 0 P (reserve_zero _ _ _)) as (xs&n&Q&run&cost&im).
 rewrite start,Nat.sub_0_r in run;assert (n=0) by lia;subst n.
 apply (unmarked_root_stays _ _ _ high run).
 destruct Q as [|x Q];auto;exfalso. assert (I:In x (x::Q)) by (left;auto).
 apply im in I as (y&Y&_);rewrite (filtered_empty _ _ off) in Y;contradiction.
Qed.
(** At the maximum occupancy of the last-empty child, its sibling is one
    root. The mark needed to obtain that root is already spent. Every
    continuation of this same minimum-cost play keeps the sibling occupied. *)
Theorem retained_sibling h pre rest w D : 8<=h -> w<=S h-5 ->
 gplay (tpreds (S h)) (S h+2) [] (pre++Place 1::rest) w D ->
 exists b early C s tail,pre=early++tail /\
 gplay (tpreds (S h)) (S h+2) [] early s C /\ occ b C=false /\
 throughout (occ (negb b)) C (tail++Place 1::rest) /\
 1<=branch_marks (inside (negb b)) pre.
Proof.
 intros high budget G.
 destruct(gplay_split _ _ _ _ _ _ _ G) as (t&later&B&P&after&sum).
 inversion after as [|B' m B1 pay moves remaining D' move suffix];subst.
 inversion move as [B' v valid new ready slot| |];subst.
 assert (roots:forall b,In(root b) B) by (eapply has_roots;eassumption).
 assert (bothEnd:both B=true) by (apply andb_true_iff;split;apply occ_root,roots).
 destruct (split_at_empty _ _ _ _ _ _ P eq_refl bothEnd) as
  (b&early&s&C&m&next&a&tail&z&E&sumPre&start&empty&cross&suffixP&cover&kept).
 assert (right:gplay (tpreds (S h)) (S h+2) C (m::tail) (a+z) B) by (econstructor;eassumption).
 destruct(extract _ _ _ _ _ _ b 1 right (reserve_if _ _ _ _ _ cover (opposite_reserves b))) as (xs&n&Q&run&cost&im).
 rewrite (filtered_empty _ _ empty) in run;cbn [map nodup] in run;replace (S h+2-1) with (h+2) in run by lia.
 pose proof(all_height_last_penny_floor h ltac:(lia) _ _ _ run (image_root _ _ _ im (roots b))) as lower.
 assert (spend:h-5<=branch_marks (inside b) (pre++Place 1::rest)) by (rewrite E,!add_marks;lia).
 pose proof(disjoint_spending _ _ (apart b) (pre++Place 1::rest)) as disj;rewrite(count_all _ _ _ _ _ _ G) in disj.
 assert (one:branch_marks (inside (negb b)) (pre++Place 1::rest)<=1) by lia.
 destruct (peak h _ _ _ _ _ b ltac:(lia) right empty (roots b)) as (climb&down&u&v&peakB&cuts&charge&up&height&drop).
 assert (nonempty:climb<>[]) by (intro N;subst;inversion up;subst;rewrite(filtered_empty _ _ empty) in height;cbn in height;lia).
 assert (bothLater:throughout both peakB down) by (eapply suffix_after_cross;eassumption).
 assert (Rheld:throughout (occ b) peakB down) by (eapply throughout_weaken;[|exact bothLater];intros X I;apply both_side,I).
 pose proof(gplay_join _ _ _ _ _ _ _ _ _ start up) as before.
 assert (size:length peakB<=S h+2) by (apply(segment_end_space _ _ _ _ _ _ before);cbn;lia).
 set (small:=nodup Nat.eq_dec (map (rename (negb b)) (filter (inside (negb b)) peakB))).
 assert (tiny:length small<=1).
 { unfold small;transitivity(length(map (rename (negb b)) (filter (inside (negb b)) peakB)));
   [apply NoDup_incl_length;[apply NoDup_nodup|intros x I;apply nodup_In in I;auto]|rewrite map_length;pose proof(two_counts b peakB);lia]. }
 assert (root:In 1 small).
 { destruct (in_dec Nat.eq_dec 1 small) as [yes|no];auto;exfalso.
   assert (reservedL:reserved (inside (negb b)) 1 peakB down).
   { eapply reserve_if;[exact Rheld|intros X I;apply opposite_reserves;now rewrite negb_involutive]. }
   destruct(extract _ _ _ _ _ _ (negb b) 1 drop reservedL) as (ys&k&F&subplay&L&img).
   change (gplay (tpreds h) (S h+2-1) small ys k F) in subplay;replace (S h+2-1) with (h+2) in subplay by lia.
   pose proof(singleton_cost _ _ _ _ _ high tiny no subplay (image_root _ _ _ img (roots (negb b)))).
   rewrite E,cuts,!add_marks in one;lia. }
 assert (unit:small=[1]) by (destruct small as [|x [|y l]];cbn in *;intuition congruence || lia).
 assert (paid:1<=branch_marks (inside (negb b)) (early++climb)).
 { destruct(extract _ _ _ _ _ _ (negb b) 0 before (reserve_zero _ _ _)) as (ys&k&F&subplay&L&img).
   rewrite Nat.sub_0_r in subplay;cbn [filter map nodup] in subplay. destruct k;[|lia];exfalso.
   apply(no_free_clean_above_six h ltac:(lia) ys F);[replace(h+3) with (S h+2) by lia;exact subplay|].
   intro x;rewrite (image_singleton _ _ _ img x);fold small;rewrite unit;reflexivity. }
 assert (noMore:branch_marks (inside (negb b)) (down++Place 1::rest)=0).
 { rewrite E,cuts,!add_marks in one;rewrite add_marks in paid|-*;lia. }
 assert (full:gplay (tpreds (S h)) (h+3) peakB (down++Place 1::rest) (v+(0+remaining)) D).
 { replace(h+3) with (S h+2) by lia;eapply gplay_join;[exact drop|exact after]. }
 pose proof(last_side_stays h _ _ _ _ (negb b) ltac:(lia) full unit noMore) as survives.
 exists b,early,C,s,(m::tail);split;[exact E|];split;[exact start|];split;[exact empty|];split.
 - rewrite cuts,<-app_assoc. eapply throughout_join;[exact up| |exact survives].
   rewrite cuts in cover. clear -up cover. induction up as [C|C move B w xs z D stepP P IH].
   + cbn [app throughout] in *;split;[apply (throughout_start _ _ _ cover)|auto].
   + cbn [app throughout] in *;rewrite (step_board _ _ _ _ _ _ stepP) in *;split;[apply cover|apply IH,cover].
 - rewrite E,cuts,!add_marks;rewrite add_marks in paid;lia.
Qed.
End LastPennyGuard.
Print Assumptions LastPennyGuard.retained_sibling.

(** Retention after the last permitted mark. *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations LastPennyFloor LastPennyGuard RelativeBranch ReservedBranch ConfinedPlay.
Module TwoGuards.
Fixpoint during good C ms:Prop:=match ms with
| []=>True | m::rest=>good C=true /\ during good (next_board C m) rest end.
Lemma first_failure pred cap C ms w D:gplay pred cap C ms w D -> forall good,
 throughout good C ms \/ exists pre B z,gplay pred cap C pre z B /\ z<=w /\ during good C pre /\ good B=false.
Proof.
 intro G;induction G as [C|C m V k rest t D act P IH];intro good;destruct(good C) eqn:now.
 - left;cbn;auto.
 - right;exists [],C,0;split;[constructor|];cbn;auto.
 - destruct(IH good) as [keep|(pre&B&z&run&cost&all&off)].
   + left;cbn [throughout];rewrite(step_board _ _ _ _ _ _ act);auto.
   + right;exists (m::pre),B,(k+z);split;[econstructor;eassumption|];split;[lia|].
     cbn [during];rewrite(step_board _ _ _ _ _ _ act);auto.
 - right;exists [],C,0;split;[apply gplay_nil|];split;[lia|];split;[exact I|exact now].
Qed.
Lemma reserves b ms C : during both C ms -> reserved (inside b) 1 C ms.
Proof. revert C;induction ms;intros C T;cbn;auto;destruct T as [bothNow rest];split;auto;
 destruct a;auto;intros;apply opposite_reserves,both_side,bothNow. Qed.
Definition subboard b C:=nodup Nat.eq_dec (map (rename b) (filter (inside b) C)).
Lemma projected_size b C:length (subboard b C)<=length (filter (inside b) C).
Proof. unfold subboard;rewrite <-(map_length (rename b) (filter (inside b) C)).
 apply NoDup_incl_length;[apply NoDup_nodup|intros x I;now apply nodup_In in I].
Qed.
Lemma tidy_run h sp C ms w D:gplay (tpreds h) sp C ms w D -> tidy h C -> tidy h D.
Proof. intro run;induction run;auto;intro good;apply IHrun;destruct H.
 - apply tidy_cons;auto.
 - split;[apply NoDup_filter,good|intros x I;apply in_del in I;apply good;tauto].
 - split;[apply NoDup_filter,good|intros x I;apply in_del in I;apply good;tauto].
Qed.
Lemma projected_tidy h cap pre w C:gplay (tpreds (S h)) cap [] pre w C ->
 forall b,tidy h (subboard b C).
Proof.
 intros G b. destruct(extract _ _ _ _ _ _ b 0 G (reserve_zero _ _ _)) as (xs&z&F&run&cost&img).
 cbn [filter map nodup] in run. pose proof(tidy_run _ _ _ _ _ _ run ltac:(split;[constructor|intros x []])) as good.
 split;[apply NoDup_nodup|]. intros x X;apply good. rewrite (image_singleton _ _ _ img x);exact X.
Qed.
Lemma cannot_empty_first h C rest D:5<=h -> length C<=h+3 -> (forall b,In(root b) C) ->
 (forall b,tidy h (subboard b C)) -> gplay (tpreds(S h)) (h+3) C rest 0 D -> throughout both C rest.
Proof.
 intros high size roots clean G;destruct(first_failure _ _ _ _ _ _ G both) as [ok|bad];auto;exfalso.
 destruct bad as (pre&B&cost&P&zero&all&fail).
 unfold both in fail;apply andb_false_iff in fail.
 assert (empty:exists b,occ b B=false) by (destruct fail;[exists false|exists true];auto).
 destruct empty as [b off]. destruct (extract _ _ _ _ _ _ b 1 P (reserves b pre C all)) as (xs&z&Q&run&charge&img).
 replace(h+3-1) with (h+2) in run by lia. change (gplay (tpreds h) (h+2) (subboard b C) xs z Q) in run.
 pose proof (single_budget b pre);rewrite(count_all _ _ _ _ _ _ P) in H;assert (z=0) by lia;subst z.
 assert (Q=[]) by (destruct Q as [|x Q];auto;exfalso;assert(In x (x::Q)) by(left;auto);apply img in H0 as (y&Y&_);rewrite(filtered_empty _ _ off) in Y;contradiction).
 subst Q. assert (root0:In 1 (subboard b C)) by (eapply image_root;[apply initial_image|auto]).
 assert (used:0<length (filter (inside (negb b)) C)).
 { assert (I:In (root(negb b)) (filter (inside(negb b)) C)) by (apply filter_In;split;[auto|apply is_root]).
   destruct(filter (inside(negb b)) C);cbn in *;[contradiction|lia]. }
 pose proof(projected_size b C);pose proof(two_counts b C).
 destruct(gplay_back _ _ _ _ _ _ run eq_refl (clean b) ltac:(lia) [] (NoDup_nil _) (sameb_refl _)) as (ys&F&back&len&same).
 pose proof(no_free_root_above_five h high _ _ _ back (proj2(same 1) root0));lia.
Qed.
End TwoGuards.
Print Assumptions TwoGuards.cannot_empty_first.

From Coq Require Import Arith Lia Bool List.
Import LastPennyFloor RelativeBranch ReservedBranch.
Module ReleasedSide.
Lemma never_both_roots h C moves D : 5<=h -> both C=false ->
 gplay (tpreds (S h)) (h+3) C moves 0 D -> ~ (forall b,In (root b) D).
Proof.
 intros tall off G roots.
 destruct(last_branch_play _ _ _ _ _ _ G off roots) as
 (b&a&s&B&tail&t&ns&z&Q&part&total&P&T&empty&kept&sub&charge&hit).
 replace(h+3-1) with (h+2) in sub by lia.
 pose proof(single_budget b tail);rewrite (count_all _ _ _ _ _ _ T) in H.
 pose proof(no_free_root_above_five _ tall _ _ _ sub hit);lia.
Qed.
Theorem frozen_parent h C ms D : 5<=h -> both C=false ->
 gplay (tpreds(S h)) (h+3) C ms 0 D -> (In 1 D <-> In 1 C).
Proof.
 intros high off G;split;intro hit.
 - destruct(in_dec Nat.eq_dec 1 C);auto.
   destruct(prefix_to_root _ _ _ _ _ _ G n hit) as (pre&rest&t&B&E&P&bound&slot&roots).
   assert(t=0) by lia;subst t;exfalso;eapply never_both_roots;eassumption.
 - destruct(in_dec Nat.eq_dec 1 D);auto.
   destruct(before_lost_root _ _ _ _ _ _ G eq_refl hit n) as (pre&t&B&P&->&all&roots).
   exfalso;eapply never_both_roots;eassumption.
Qed.
End ReleasedSide.
Print Assumptions ReleasedSide.frozen_parent.

From Coq Require Import List Arith Lia Bool.
Import ListNotations LastPenny.
Module ReleasedCheckpoint.
Section Ambient.
Variable h:nat.
Lemma remove_under n c B x : x<c -> chain_ok h n c B -> chain_ok h n c (del x B).
Proof. revert c;induction n;intros c LT;cbn [chain_ok];intro C.
 - apply in_del;intuition lia.
 - destruct C as (off&left&node&tail);split;[intro I;apply in_del in I;tauto|].
   split;[apply in_del;intuition lia|];split;[auto|apply IHn;auto;lia].
Qed.
Lemma exchange m c B room : 31<m<=62 -> chain_ok h m c B -> tidy h B ->
 length B+5<=room -> exists D,In c D /\ play h room B D 1.
Proof.
 intros bound K good space. set (a:=m-31). set (z:=rspine a c).
 assert (full:chain_ok h (a+31) c B) by (replace (a+31) with m by (unfold a;lia);auto).
 pose proof(chain_ok_lower h 31 a c B full) as base;fold z in base.
 pose proof(chain_ok_upper h 31 a c B full) as upper;fold z in upper.
 change (~In z B /\ In (2*z) B /\ 1<=z<2^h /\ chain_ok h 30 (2*z+1) B) in base.
 destruct base as (freeZ&left&interior&low).
 set (B':=z::del (2*z) B).
 assert (tid:tidy h B').
 { apply tidy_cons;[split;[apply NoDup_filter,good|intros x I;apply in_del in I;apply good;tauto]|
   intro I;apply in_del in I;tauto|apply stored_inner;auto]. }
 assert (sizes:length B'=length B) by (unfold B';cbn [length];apply del_length_nodup;[apply good|auto]).
 assert (low':chain_ok h 30 (2*z+1) B') by (unfold B';apply chain_ok_under;[lia|apply remove_under;[lia|auto]]).
 destruct(climb_free h 5 30 (2*z+1) B room ltac:(change(30<32);lia) low good space) as [n forward].
 destruct(climb_free h 5 30 (2*z+1) B' room ltac:(change(30<32);lia) low' tid ltac:(lia)) as [p reverse].
 apply treach_back in reverse;[|exact tid|lia].
 set (xs:=stops 5 30 (2*z+1)) in *.
 assert (large:forall x,In x xs -> 2*z<x) by (intros x I;pose proof(stops_ge 5 30 (2*z+1) x I);lia).
 assert (start:In (2*z+1) xs) by (apply stops_root;change (0<30<32);lia).
 assert (size:length xs<5) by (unfold xs;destruct(stops_size 5 30 (2*z+1)) as [_ S];destruct(S ltac:(change (31<32);lia));lia).
 assert (put:treach h room (xs++B) (z::(xs++B)) 1).
 { apply treach_place;[apply stored_inner;auto|rewrite in_app_iff;intro I;destruct I as [I|I];[specialize(large _ I);lia|contradiction]| |rewrite app_length;lia].
   intros u U;destruct(stored_inner h z interior) as [_ eq];rewrite eq in U;right;apply in_app_iff;destruct U as [<-|[<-|[]]];auto. }
 assert (after:sameb (del (2*z) (z::(xs++B))) (xs++B')).
 { intro x;unfold B';rewrite in_del;cbn [In];rewrite !in_app_iff;cbn [In];rewrite in_del.
   assert(In x xs -> x<>2*z) by (intro I;specialize(large _ I);lia). intuition lia. }
 pose proof(discard h room (z::(xs++B)) (2*z) ltac:(right;apply in_app_iff;auto)) as drop.
 pose proof(target _ _ _ _ _ _ after drop) as swapped.
 assert (top:chain_ok h a c B').
 { assert (D:B'=del (2*z) (z::B)) by (unfold B',del;cbn [filter];rewrite (proj2(Nat.eqb_neq z (2*z)) ltac:(lia));reflexivity).
   rewrite D;apply ReleasedFoot.above_removed;[fold z;lia|auto]. }
 destruct(climb_free h 5 a c B' room ltac:(unfold a;change(m-31<32);lia) top tid ltac:(lia)) as [t finish].
 exists (stops 5 a c++B');split;[apply in_app_iff;left;apply stops_root;unfold a;change(0<m-31<32);lia|].
 change 1 with (0+0+1+0+0). eapply join;[|eapply free;exact finish].
 eapply join;[|eapply free;exact reverse]. eapply join;[|exact swapped].
 eapply join;eapply free;eassumption.
Qed.
Theorem construction : 36<=h<=66 -> exists ms D w,
 gplay (tpreds h) (h+2) [] ms w D /\ In 1 D /\ w<=h-4.
Proof.
 intro range. set (m:=h-4). assert (eqh:4+m=h) by (unfold m;lia).
 assert (level:at_level h (4+m) 1) by (rewrite eqh;apply root_level).
 assert (good:tidy h []) by (split;[constructor|intros x []]).
 pose proof (spine_marked h m 1 [] (h+2) ltac:(lia) level good ltac:(intros x []) ltac:(simpl;lia)) as prep.
 destruct (spine_board h 4 m 1 [] level good ltac:(intros x [])) as (tid&size&chain).
 destruct (exchange m 1 (spineB m 1 []) (h+2) ltac:(unfold m;lia) chain tid ltac:(simpl in size;lia)) as (F&hit&rise).
 destruct (join h _ _ _ _ _ _ prep rise [] (NoDup_nil _) (sameb_refl _)) as (ms&D&w&G&W&same).
 exists ms,D,w;split;auto;split;[apply same,hit|lia].
Qed.
End Ambient.
End ReleasedCheckpoint.
Print Assumptions ReleasedCheckpoint.construction.
