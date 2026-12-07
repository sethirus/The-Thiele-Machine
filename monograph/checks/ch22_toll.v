(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own game and conditions as hypotheses and uses only the Coq standard library, so it does not import the foundation chain. *)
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
