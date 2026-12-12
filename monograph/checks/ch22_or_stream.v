(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own machine and conditions as hypotheses and uses only the Coq standard library, so it does not import the foundation chain. *)
(* Chapter twenty-two: a job read once, in fixed room. A machine with W states that reads n bits one at a time
   and says whether any of them is a 1 has n at most W - 1, plus W / 2 for every bit of toll. A machine with
   two states says whether the 1s are odd and pays no toll. *)

From Coq Require Import List Arith Lia Bool PeanoNat Reals Lra.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* Part 1. Counting what a table piles up.                             *)
(* ------------------------------------------------------------------ *)

Lemma filter_split_length : forall (A : Type) (p : A -> bool) (l : list A),
  length l = length (filter p l) + length (filter (fun x => negb (p x)) l).
Proof.
  intros A p l. induction l as [|x l IH]; [reflexivity|]. simpl. destruct (p x); simpl; lia.
Qed.

(* If no state has more than m states sent to it, a list of different states is at most m times as long as
   any list its states are all sent into. *)
Lemma piles_bound_a_list : forall (W : nat) (g : nat -> nat) (m : nat) (Img L : list nat),
  NoDup Img -> NoDup L -> (forall q, In q L -> q < W) -> (forall q, In q L -> In (g q) Img) ->
  (forall q', length (filter (fun q => g q =? q') (seq 0 W)) <= m) ->
  length L <= m * length Img.
Proof.
  intros W g m Img. induction Img as [|q' Img IH]; intros L HdI HdL HW Hin Hm.
  - destruct L as [|q L]; [simpl; lia|]. exfalso. exact (Hin q (or_introl eq_refl)).
  - rewrite (filter_split_length nat (fun q => g q =? q') L).
    assert (H1 : length (filter (fun q => g q =? q') L) <= m).
    { apply (Nat.le_trans _ (length (filter (fun q => g q =? q') (seq 0 W)))); [|apply Hm].
      apply NoDup_incl_length; [apply NoDup_filter; exact HdL|].
      intros q Hq. apply filter_In in Hq. destruct Hq as [Hq Hg]. apply filter_In. split; [|exact Hg].
      apply in_seq. pose proof (HW q Hq). lia. }
    assert (H2 : length (filter (fun q => negb (g q =? q')) L) <= m * length Img).
    { inversion HdI as [|? ? Hnot HdI']; subst. apply IH.
      - exact HdI'.
      - apply NoDup_filter. exact HdL.
      - intros q Hq. apply filter_In in Hq. apply HW. apply Hq.
      - intros q Hq. apply filter_In in Hq. destruct Hq as [Hq Hg]. apply negb_true_iff, Nat.eqb_neq in Hg.
        destruct (Hin q Hq) as [E|E]; [exfalso; apply Hg; symmetry; exact E | exact E].
      - exact Hm. }
    simpl length. lia.
Qed.

Lemma max_of_list : forall (l : list nat) x, In x l -> x <= fold_right Nat.max 0 l.
Proof.
  induction l as [|y l IH]; intros x Hx; [destruct Hx|]. simpl. destruct Hx as [->|Hx]; [lia|].
  pose proof (IH x Hx). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2. The machine.                                                *)
(* ------------------------------------------------------------------ *)

Section OnePass.

(* The states are 0, 1, ..., W - 1. The machine starts in q0. At place t, counted from 1, it has two tables:
   f t false says where each state goes on a 0, and f t true where it goes on a 1. *)
Variable W : nat.
Variable q0 : nat.
Variable f : nat -> bool -> nat -> nat.
Hypothesis start_is_a_state : q0 < W.
Hypothesis tables_keep_to_the_states : forall t b q, q < W -> f t b q < W.

(* Reading a row of bits from state q, the next bit standing at place t + 1. *)
Fixpoint read_from (t q : nat) (x : list bool) : nat :=
  match x with [] => q | b :: x' => read_from (S t) (f (S t) b q) x' end.
Definition ends (x : list bool) : nat := read_from 0 q0 x.

Definition any_one (x : list bool) : bool := existsb (fun b => b) x.

(* The machine says whether any of n bits is a 1: rows with different answers end in different states. *)
Definition says_whether_any_is_one (n : nat) : Prop :=
  forall x y, length x = n -> length y = n -> any_one x <> any_one y -> ends x <> ends y.

(* How many states a table sends to state q', and the biggest pile either table makes at place t. *)
Definition pile (t : nat) (b : bool) (q' : nat) : nat := length (filter (fun q => f t b q =? q') (seq 0 W)).
Definition biggest_pile (t : nat) : nat :=
  fold_right Nat.max 0 (map (pile t false) (seq 0 W) ++ map (pile t true) (seq 0 W)).

Lemma pile_le_biggest : forall t b q', pile t b q' <= biggest_pile t.
Proof.
  intros t b q'. destruct (lt_dec q' W) as [Hlt|Hge].
  - apply max_of_list. apply in_or_app. destruct b; [right | left]; apply in_map; apply in_seq; lia.
  - unfold pile. assert (E : filter (fun q => f t b q =? q') (seq 0 W) = []); [|rewrite E; simpl; lia].
    destruct (filter (fun q => f t b q =? q') (seq 0 W)) as [|q l] eqn:Ef; [reflexivity|]. exfalso.
    assert (Hq : In q (filter (fun q => f t b q =? q') (seq 0 W))) by (rewrite Ef; left; reflexivity).
    apply filter_In in Hq. destruct Hq as [Hq Hg]. apply in_seq in Hq. apply Nat.eqb_eq in Hg.
    pose proof (tables_keep_to_the_states t b q ltac:(lia)). lia.
Qed.

Lemma biggest_pile_is_one_or_more : forall t, 1 <= biggest_pile t.
Proof.
  intro t. apply (Nat.le_trans _ (pile t false (f t false q0))); [|apply pile_le_biggest].
  unfold pile. assert (Hin : In q0 (filter (fun q => f t false q =? f t false q0) (seq 0 W))).
  { apply filter_In. split; [apply in_seq; lia | apply Nat.eqb_refl]. }
  destruct (filter (fun q => f t false q =? f t false q0) (seq 0 W)); [destruct Hin | simpl; lia].
Qed.

Lemma read_from_app : forall x y t q, read_from t q (x ++ y) = read_from (t + length x) (read_from t q x) y.
Proof.
  induction x as [|b x IH]; intros y t q; simpl; [rewrite Nat.add_0_r; reflexivity|].
  rewrite IH. replace (S t + length x) with (t + S (length x)) by lia. reflexivity.
Qed.

(* The state after t zeros. *)
Fixpoint zeros_end (t : nat) : nat := match t with 0 => q0 | S t' => f (S t') false (zeros_end t') end.

Lemma zeros_end_reads : forall t, zeros_end t = ends (repeat false t).
Proof.
  induction t as [|t IH]; [reflexivity|].
  replace (repeat false (S t)) with (repeat false t ++ [false]) by (rewrite <- repeat_cons; reflexivity).
  unfold ends in *. rewrite read_from_app, repeat_length. simpl. rewrite <- IH. reflexivity.
Qed.

Lemma zeros_end_is_a_state : forall t, zeros_end t < W.
Proof. induction t as [|t IH]; simpl; [exact start_is_a_state | apply tables_keep_to_the_states; exact IH]. Qed.

(* The states the machine can be in after t bits that were not all zero. *)
Fixpoint seen_a_one (t q : nat) : bool :=
  match t with
  | 0 => false
  | S t' => existsb (fun p => seen_a_one t' p && ((f (S t') false p =? q) || (f (S t') true p =? q))) (seq 0 W)
            || (f (S t') true (zeros_end t') =? q)
  end.
Definition ones_side (t : nat) : list nat := filter (seen_a_one t) (seq 0 W).

Lemma any_one_app : forall x y, any_one (x ++ y) = any_one x || any_one y.
Proof. intros. unfold any_one. apply existsb_app. Qed.

Lemma any_one_zeros : forall t, any_one (repeat false t) = false.
Proof. induction t as [|t IH]; [reflexivity | simpl; exact IH]. Qed.

Lemma seen_a_one_has_a_row : forall t q, seen_a_one t q = true ->
  exists x, length x = t /\ any_one x = true /\ ends x = q.
Proof.
  induction t as [|t IH]; intros q H; [discriminate|]. simpl in H. apply orb_true_iff in H. destruct H as [H|H].
  - apply existsb_exists in H. destruct H as (p & _ & H). apply andb_true_iff in H. destruct H as [Hp H].
    destruct (IH p Hp) as (x & Hlen & Hone & Hend). apply orb_true_iff in H.
    destruct H as [H|H]; apply Nat.eqb_eq in H.
    + exists (x ++ [false]). rewrite app_length, any_one_app, Hone. simpl. split; [lia|]. split; [reflexivity|].
      unfold ends in *. rewrite read_from_app. simpl. rewrite Hlen, Hend. exact H.
    + exists (x ++ [true]). rewrite app_length, any_one_app, Hone. simpl. split; [lia|]. split; [reflexivity|].
      unfold ends in *. rewrite read_from_app. simpl. rewrite Hlen, Hend. exact H.
  - apply Nat.eqb_eq in H. exists (repeat false t ++ [true]).
    rewrite app_length, repeat_length, any_one_app. simpl. split; [lia|]. split; [apply orb_true_r|].
    unfold ends. rewrite read_from_app, repeat_length. simpl. fold (ends (repeat false t)).
    rewrite <- zeros_end_reads. exact H.
Qed.

(* The state after t zeros is not one of them, or a row with a 1 in it would end where the row of zeros ends. *)
Lemma zeros_stay_apart : forall n t, says_whether_any_is_one n -> t <= n -> seen_a_one t (zeros_end t) = false.
Proof.
  intros n t Hor Ht. destruct (seen_a_one t (zeros_end t)) eqn:E; [|reflexivity]. exfalso.
  destruct (seen_a_one_has_a_row t _ E) as (x & Hlen & Hone & Hend).
  apply (Hor (x ++ repeat false (n - t)) (repeat false t ++ repeat false (n - t))).
  - rewrite app_length, repeat_length. lia.
  - rewrite app_length, !repeat_length. lia.
  - rewrite !any_one_app, Hone, !any_one_zeros. discriminate.
  - unfold ends. rewrite !read_from_app. fold (ends x). fold (ends (repeat false t)).
    rewrite Hend, <- zeros_end_reads, Hlen, repeat_length. reflexivity.
Qed.

Lemma ones_side_nodup : forall t, NoDup (ones_side t).
Proof. intro t. apply NoDup_filter, seq_NoDup. Qed.

Lemma ones_side_states : forall t q, In q (ones_side t) -> q < W.
Proof. intros t q H. apply filter_In in H. destruct H as [H _]. apply in_seq in H. lia. Qed.

(* It never has all W states on the ones' side. *)
Lemma ones_side_leaves_room : forall n t, says_whether_any_is_one n -> t <= n -> S (length (ones_side t)) <= W.
Proof.
  intros n t Hor Ht. rewrite <- (seq_length W 0).
  apply (NoDup_incl_length (l := zeros_end t :: ones_side t)).
  - constructor; [|apply ones_side_nodup]. intro Hin. apply filter_In in Hin. destruct Hin as [_ Hin].
    rewrite (zeros_stay_apart n t Hor Ht) in Hin. discriminate.
  - intros q [<-|Hq]; apply in_seq; [pose proof (zeros_end_is_a_state t) | pose proof (ones_side_states t q Hq)]; lia.
Qed.

(* One more bit: the ones' side grows by one, cut down by the biggest pile the step makes. *)
Lemma one_more_bit : forall n t, says_whether_any_is_one n -> t < n ->
  S (length (ones_side t)) <= biggest_pile (S t) * length (ones_side (S t)).
Proof.
  intros n t Hor Ht.
  apply (piles_bound_a_list W (f (S t) true) (biggest_pile (S t)) (ones_side (S t)) (zeros_end t :: ones_side t)).
  - apply ones_side_nodup.
  - constructor; [|apply ones_side_nodup]. intro Hin. apply filter_In in Hin. destruct Hin as [_ Hin].
    rewrite (zeros_stay_apart n t Hor ltac:(lia)) in Hin. discriminate.
  - intros q [<-|Hq]; [apply zeros_end_is_a_state | exact (ones_side_states t q Hq)].
  - intros q Hq. apply filter_In.
    assert (HqW : q < W) by (destruct Hq as [<-|Hq]; [apply zeros_end_is_a_state | exact (ones_side_states t q Hq)]).
    split; [apply in_seq; pose proof (tables_keep_to_the_states (S t) true q HqW); lia|].
    simpl. apply orb_true_iff. destruct Hq as [<-|Hq]; [right; apply Nat.eqb_refl|]. left.
    apply existsb_exists. exists q. split; [apply in_seq; lia|].
    apply filter_In in Hq. destruct Hq as [_ Hq]. rewrite Hq, Nat.eqb_refl. apply orb_true_r.
  - intro q'. apply (pile_le_biggest (S t) true q').
Qed.

(* ------------------------------------------------------------------ *)
(* Part 3. The toll in bits, and the bound.                            *)
(* ------------------------------------------------------------------ *)

(* The charge of a step is the logarithm, base two, of its biggest pile. The toll is the sum of the charges. *)
Definition charge (t : nat) : R := (ln (INR (biggest_pile t)) / ln 2)%R.
Fixpoint toll (n : nat) : R := match n with 0 => 0%R | S n' => (toll n' + charge (S n'))%R end.

End OnePass.

Lemma ln2_pos : (0 < ln 2)%R.
Proof. pose proof ln_lt_2. lra. Qed.

Lemma ln_le_mono : forall x y : R, (0 < x)%R -> (x <= y)%R -> (ln x <= ln y)%R.
Proof.
  intros x y Hx Hxy. destruct (Rle_lt_or_eq_dec x y Hxy) as [Hlt|Heq]; [|subst; lra].
  pose proof (ln_increasing x y Hx Hlt). lra.
Qed.

(* For every whole m from one up, 1 - 1/m is at most half the logarithm of m. *)
Lemma a_pile_costs_its_share : forall m : nat, 1 <= m -> (1 - / INR m <= / 2 * (ln (INR m) / ln 2))%R.
Proof.
  intros m Hm. pose proof ln2_pos as H2.
  destruct m as [|[|[|[|m]]]]; [lia| | | |].
  - simpl INR. rewrite ln_1, Rinv_1. unfold Rdiv. rewrite Rmult_0_l. lra.
  - replace (INR 2) with 2%R by (simpl; lra). replace (ln 2 / ln 2)%R with 1%R by (field; lra). lra.
  - replace (INR 3) with 3%R by (simpl; lra).
    assert (H : (4 * ln 2 <= 3 * ln 3)%R).
    { assert (E16 : (ln 16 = 4 * ln 2)%R).
      { replace 16%R with (2 * (2 * (2 * 2)))%R by lra. rewrite !ln_mult by lra. lra. }
      assert (E27 : (ln 27 = 3 * ln 3)%R).
      { replace 27%R with (3 * (3 * 3))%R by lra. rewrite !ln_mult by lra. lra. }
      rewrite <- E16, <- E27. apply ln_le_mono; lra. }
    apply (Rmult_le_reg_r (ln 2)); [exact H2|].
    replace (/ 2 * (ln 3 / ln 2) * ln 2)%R with (/ 2 * ln 3)%R by (field; lra). lra.
  - set (M := S (S (S (S m)))).
    assert (HM : (4 <= INR M)%R).
    { unfold M. rewrite !S_INR. pose proof (pos_INR m). lra. }
    assert (H4 : (2 * ln 2 <= ln (INR M))%R).
    { replace (2 * ln 2)%R with (ln 4).
      - apply ln_le_mono; lra.
      - replace 4%R with (2 * 2)%R by lra. rewrite ln_mult by lra. lra. }
    assert (Hinv : (0 < / INR M)%R) by (apply Rinv_0_lt_compat; lra).
    assert (H1 : (1 <= / 2 * (ln (INR M) / ln 2))%R).
    { apply (Rmult_le_reg_r (ln 2)); [exact H2|].
      replace (/ 2 * (ln (INR M) / ln 2) * ln 2)%R with (/ 2 * ln (INR M))%R by (field; lra). lra. }
    lra.
Qed.

Section TheBound.

Variable W : nat.
Variable q0 : nat.
Variable f : nat -> bool -> nat -> nat.
Hypothesis start_is_a_state : q0 < W.
Hypothesis tables_keep_to_the_states : forall t b q, q < W -> f t b q < W.

Lemma the_ones_side_keeps_up : forall n, says_whether_any_is_one q0 f n -> forall t, t <= n ->
  (INR t - INR W / 2 * toll W f t <= INR (length (ones_side W q0 f t)))%R.
Proof.
  intros n Hor. induction t as [|t IH]; intro Ht.
  - simpl. pose proof (pos_INR (length (ones_side W q0 f 0))). lra.
  - specialize (IH ltac:(lia)).
    set (a := length (ones_side W q0 f t)) in *. set (a' := length (ones_side W q0 f (S t))).
    set (m := biggest_pile W f (S t)).
    pose proof (one_more_bit W q0 f start_is_a_state tables_keep_to_the_states n t Hor ltac:(lia)) as Hstep.
    fold a a' m in Hstep.
    pose proof (ones_side_leaves_room W q0 f start_is_a_state tables_keep_to_the_states n t Hor ltac:(lia)) as Hroom.
    fold a in Hroom.
    pose proof (biggest_pile_is_one_or_more W q0 f start_is_a_state tables_keep_to_the_states (S t)) as Hm1. fold m in Hm1.
    assert (HmR : (1 <= INR m)%R) by (apply (le_INR 1 m); exact Hm1).
    assert (HstepR : (INR a + 1 <= INR m * INR a')%R).
    { rewrite <- S_INR, <- mult_INR. apply le_INR. exact Hstep. }
    assert (HroomR : (INR a + 1 <= INR W)%R) by (rewrite <- S_INR; apply le_INR; exact Hroom).
    pose proof (a_pile_costs_its_share m Hm1) as Hshare.
    assert (Hinv : (0 < / INR m)%R) by (apply Rinv_0_lt_compat; lra).
    assert (Hinv1 : (/ INR m <= 1)%R).
    { rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
    assert (Ha' : ((INR a + 1) * / INR m <= INR a')%R).
    { apply (Rmult_le_reg_r (INR m)); [lra|].
      replace ((INR a + 1) * / INR m * INR m)%R with (INR a + 1)%R by (field; lra). lra. }
    assert (Hcut : ((INR a + 1) * (1 - / INR m) <= INR W * (/ 2 * (ln (INR m) / ln 2)))%R).
    { apply Rmult_le_compat; [pose proof (pos_INR a); lra | lra | exact HroomR | exact Hshare]. }
    rewrite S_INR. simpl toll. unfold charge. fold m. nra.
Qed.

(* A machine that reads n bits once and says whether any is a 1 has n at most W - 1, plus W / 2 for every bit
   of its toll. *)
Theorem a_row_read_once_pays_to_say_whether_any_is_one : forall n,
  says_whether_any_is_one q0 f n -> (INR n <= INR W - 1 + INR W / 2 * toll W f n)%R.
Proof.
  intros n Hor. pose proof (the_ones_side_keeps_up n Hor n (Nat.le_refl n)) as H.
  pose proof (ones_side_leaves_room W q0 f start_is_a_state tables_keep_to_the_states n n Hor (Nat.le_refl n)) as Hroom.
  apply le_INR in Hroom. rewrite S_INR in Hroom. lra.
Qed.

(* With 2^S states: one less than 2^S, plus 2^(S-1) for every bit of toll. *)
Theorem with_two_to_the_S_states : forall S n, 1 <= S -> W = 2 ^ S ->
  says_whether_any_is_one q0 f n -> (INR n <= INR (2 ^ S) - 1 + toll W f n * INR (2 ^ (S - 1)))%R.
Proof.
  intros S n HS HW Hor. pose proof (a_row_read_once_pays_to_say_whether_any_is_one n Hor) as H.
  rewrite HW in H at 1 2.
  replace (INR (2 ^ S) / 2)%R with (INR (2 ^ (S - 1))) in H; [lra|].
  destruct S as [|S']; [lia|]. replace (Datatypes.S S' - 1) with S' by lia.
  rewrite Nat.pow_succ_r', mult_INR. simpl INR. lra.
Qed.

End TheBound.

(* ------------------------------------------------------------------ *)
(* Part 4. Odd or even, with two states and no toll.                   *)
(* ------------------------------------------------------------------ *)

(* Two states. A 0 leaves the state alone and a 1 swaps the two. *)
Definition flip (t : nat) (b : bool) (q : nat) : nat := if b then 1 - q else q.

Definition odd_ones (x : list bool) : bool := fold_right xorb false x.

Lemma flip_reads : forall x t q, q < 2 ->
  read_from flip t q x = if odd_ones x then 1 - q else q.
Proof.
  induction x as [|b x IH]; intros t q Hq; [reflexivity|].
  change (read_from flip t q (b :: x)) with (read_from flip (S t) (flip (S t) b q) x).
  change (odd_ones (b :: x)) with (xorb b (odd_ones x)).
  rewrite IH by (destruct b; unfold flip; lia). unfold flip.
  destruct b; destruct (odd_ones x); cbv beta iota delta [xorb]; lia.
Qed.

Lemma flip_piles_nothing : forall t, biggest_pile 2 flip t = 1.
Proof. intro t. reflexivity. Qed.

(* It says whether the 1s are odd, for rows of every length, and its toll is nothing. *)
Theorem two_states_say_whether_the_ones_are_odd_for_nothing : forall n,
  (forall x y, odd_ones x <> odd_ones y -> ends 0 flip x <> ends 0 flip y) /\ toll 2 flip n = 0%R.
Proof.
  intro n. split.
  - intros x y Hxy. unfold ends. rewrite !flip_reads by lia.
    destruct (odd_ones x), (odd_ones y); simpl; try discriminate; exfalso; apply Hxy; reflexivity.
  - induction n as [|n IH]; [reflexivity|]. simpl. rewrite IH. unfold charge. rewrite flip_piles_nothing.
    simpl INR. rewrite ln_1. unfold Rdiv. rewrite Rmult_0_l. lra.
Qed.

Print Assumptions a_row_read_once_pays_to_say_whether_any_is_one.
Print Assumptions with_two_to_the_S_states.
Print Assumptions two_states_say_whether_the_ones_are_odd_for_nothing.

Module RepeatedPass.
Definition table := nat -> bool -> nat -> nat.
Definition stays (w : nat) (f : table) :=
  forall t b q, q < w -> f t b q < w.
Definition join_step w (f g : table) : table :=
  fun t b q => g t b (q / w) * w + f t b (q mod w).
Lemma unpack w x y : 0 < w -> x < w ->
  ((y*w+x)/w, (y*w+x) mod w) = (y,x).
Proof.
  intros H Hx. rewrite Nat.div_add_l, Nat.div_small by lia.
  replace (y*w+x) with (x+y*w) by lia.
  rewrite Nat.mod_add, Nat.mod_small by lia. f_equal; lia.
Qed.
Lemma join_at w f g t b x y : 0<w -> x<w ->
  join_step w f g t b (y*w+x) = g t b y*w+f t b x.
Proof. intros H Hx. pose proof (unpack w x y H Hx) as E.
  unfold join_step. injection E as Ediv Emod. now rewrite Ediv, Emod. Qed.
Lemma joined_stays w k f g : 0<w -> stays w f -> stays k g ->
  stays (k*w) (join_step w f g).
Proof.
  intros Hw Hf Hg t b q Hq. unfold join_step.
  assert (Hdiv : q/w < k) by (apply Nat.div_lt_upper_bound; nia).
  pose proof (Hg t b _ Hdiv). pose proof (Hf t b _ (Nat.mod_upper_bound q w ltac:(lia))). nia.
Qed.

Lemma joined_run w f g t x y row : 0<w -> stays w f -> x<w ->
  read_from (join_step w f g) t (y*w+x) row =
  read_from g t y row*w + read_from f t x row.
Proof.
  intros Hw Hf. revert t x y. induction row as [|b row IH]; intros t x y Hx; simpl; auto.
  rewrite join_at by lia. apply IH, Hf, Hx.
Qed.
Lemma results_stay w f : stays w f -> forall row t x,
  x<w -> read_from f t x row<w.
Proof. intros H row. induction row; intros; simpl; auto. Qed.
Definition table_pile size (h : nat -> nat) v :=
  length (filter (fun q => h q =? v) (seq 0 size)).
Lemma row_shift n start :
  map (fun x => start+x) (seq 0 n) = seq start n.
Proof. revert start. induction n; intros start; [reflexivity|].
  rewrite !seq_S, map_app, IHn. simpl. f_equal. Qed.
Lemma filtered_shift {A B} (pred:B->bool) (f:A->B) l :
  length (filter pred (map f l)) = length (filter (fun x => pred (f x)) l).
Proof. induction l; simpl; auto. destruct (pred (f a)); simpl; congruence. Qed.
Lemma pile_product w k f g t b tx ty : 0<w -> tx<w -> stays w f ->
  table_pile (k*w) (join_step w f g t b) (ty*w+tx) =
  table_pile k (g t b) ty * table_pile w (f t b) tx.
Proof.
  intros Hw Htx Hf. induction k as [|k IH]; [reflexivity|].
  unfold table_pile in *. replace (S k*w) with (k*w+w) by lia.
  rewrite seq_app, filter_app, app_length, IH. clear IH.
  rewrite (seq_S k 0), filter_app, app_length. simpl Nat.add.
  rewrite <- (row_shift w (k*w)), filtered_shift.
  assert (E: filter (fun x => join_step w f g t b (k*w+x) =? ty*w+tx) (seq 0 w) =
    filter (fun x => (g t b k =? ty) && (f t b x =? tx)) (seq 0 w)).
  { apply filter_ext_in. intros x Hx. apply in_seq in Hx.
    rewrite join_at by lia. destruct (g t b k =? ty) eqn:E; simpl.
    - apply Nat.eqb_eq in E. rewrite E. destruct (f t b x =? tx) eqn:Ex; [apply Nat.eqb_eq in Ex; subst; apply Nat.eqb_refl | apply Nat.eqb_neq in Ex; apply Nat.eqb_neq; lia].
    - apply Nat.eqb_neq in E. apply Nat.eqb_neq. pose proof (Hf t b x ltac:(lia)). nia. }
  rewrite E. clear E. destruct (g t b k =? ty) eqn:E; simpl.
  - lia.
  - assert (Z: forall l : list nat, filter (fun _ => false) l = []) by (induction l; simpl; auto). rewrite Z. simpl. lia.
Qed.
Lemma max_bounded l m : (forall a, In a l -> a <= m) -> fold_right Nat.max 0 l <= m.
Proof. induction l; simpl; intros H; [lia|].
  apply Nat.max_lub; [apply H; auto|apply IHl; intros; apply H; auto]. Qed.

Lemma joined_pile w k f g t : 0<w -> 0<k -> stays w f -> stays k g ->
  biggest_pile (k*w) (join_step w f g) t <= biggest_pile k g t * biggest_pile w f t.
Proof.
  intros Hw Hk Hf Hg. assert (Hb: forall b v,
    pile (k*w) (join_step w f g) t b v <= biggest_pile k g t * biggest_pile w f t).
  { intros b v. unfold pile. fold (table_pile (k*w) (join_step w f g t b) v).
    pose proof (Nat.div_mod v w ltac:(lia)) as E.
    replace v with (v/w*w+v mod w) at 1 by nia.
    rewrite pile_product by (try assumption; try apply Nat.mod_upper_bound; lia).
    apply Nat.mul_le_mono; apply (pile_le_biggest _ 0); auto. }
  unfold biggest_pile at 1. apply max_bounded. intros a Ha.
  apply in_app_or in Ha as [Ha|Ha]; apply in_map_iff in Ha as [v [<- _]]; apply Hb.
Qed.

Lemma joined_charge w k f g t : 0<w -> 0<k -> stays w f -> stays k g ->
  (charge (k*w) (join_step w f g) t <= charge k g t + charge w f t)%R.
Proof.
  intros Hw Hk Hf Hg. pose proof (joined_pile w k f g t Hw Hk Hf Hg) as H.
  apply le_INR in H. rewrite mult_INR in H.
  pose proof (biggest_pile_is_one_or_more w 0 f Hw Hf t) as H1.
  pose proof (biggest_pile_is_one_or_more k 0 g Hk Hg t) as H2.
  pose proof (biggest_pile_is_one_or_more (k*w) 0 _ ltac:(nia) (joined_stays w k f g Hw Hf Hg) t) as H3.
  apply le_INR in H1,H2,H3. simpl INR in H1,H2,H3.
  unfold charge, Rdiv. rewrite <- Rmult_plus_distr_r.
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; pose proof ln_lt_2; lra|].
  rewrite <- ln_mult by lra. destruct H as [H|H]; [left; apply ln_increasing; lra|right; now rewrite H].
Qed.
Lemma joined_toll w k f g n : 0<w -> 0<k -> stays w f -> stays k g ->
  (toll (k*w) (join_step w f g) n <= toll k g n + toll w f n)%R.
Proof. intros. induction n; simpl; [lra|].
  pose proof (joined_charge w k f g (S n) H H0 H1 H2); lra. Qed.

Section Rounds.
Variable w : nat.
Hypothesis room : 0 < w.

Fixpoint seats (ps:list table) := match ps with []=>1 | _::rest=>seats rest*w end.
Fixpoint parallel (ps:list table) : table :=
  match ps with []=>fun _ _ _ => 0 | f::rest=>join_step w f (parallel rest) end.
Fixpoint bill (ps:list table) n : R :=
  match ps with []=>0%R | f::rest=>(toll w f n + bill rest n)%R end.
Fixpoint serial (ps:list table) q x :=
  match ps with []=>q | f::rest=>serial rest (ends q f x) x end.
Fixpoint reference_starts (ps:list table) q z :=
  match ps with []=>0 | f::rest=>reference_starts rest (ends q f z) z*w+q end.

Lemma seat_count ps : seats ps = w^(length ps).
Proof. induction ps; simpl; [auto|rewrite IHps; lia]. Qed.
Lemma seats_positive ps : 0 < seats ps.
Proof. induction ps; simpl; nia. Qed.
Lemma legal_parallel ps : Forall (stays w) ps -> stays (seats ps) (parallel ps).
Proof. intros H. induction H; simpl; [unfold stays; intros; lia|apply joined_stays; auto]. Qed.
Lemma legal_start ps q z : Forall (stays w) ps -> q<w -> reference_starts ps q z < seats ps.
Proof. intros H. revert q. induction H; intros q Hq; simpl; [lia|].
  pose proof (IHForall _ (results_stay w x H z 0 q Hq)). unfold ends. nia. Qed.
Lemma parallel_cost ps n : Forall (stays w) ps ->
  (toll (seats ps) (parallel ps) n <= bill ps n)%R.
Proof. intros H. induction H; simpl.
  - induction n; simpl; [lra|]. unfold charge at 1. change (biggest_pile 1 (fun _ _ _ => 0) (S n)) with 1.
    simpl INR. rewrite ln_1. unfold Rdiv. lra.
  - pose proof (joined_toll w (seats l) x (parallel l) n room (seats_positive l) H (legal_parallel l H0)); lra.
Qed.

Lemma equal_finish_forces_serial ps q z x : Forall (stays w) ps -> q<w ->
  ends (reference_starts ps q z) (parallel ps) x =
  ends (reference_starts ps q z) (parallel ps) z ->
  serial ps q x = serial ps q z.
Proof.
  intros H. revert q. induction H as [|f ps Hf Hp IH]; intros q Hq E; [reflexivity|].
  simpl in E. unfold ends at 1 3 in E. rewrite !joined_run in E by auto.
  pose proof (results_stay w f Hf x 0 q Hq) as Hx.
  pose proof (results_stay w f Hf z 0 q Hq) as Hz.
  match type of E with ?l = ?r =>
    pose proof (f_equal (fun v=>v mod w) E) as Low;
    pose proof (f_equal (fun v=>v/w) E) as High end.
  cbn beta in Low,High.
  rewrite !(Nat.add_comm (_*w)), !Nat.mod_add, !Nat.mod_small in Low by lia.
  rewrite !Nat.div_add_l, !Nat.div_small, !Nat.add_0_r in High by lia.
  simpl. unfold ends at 1 2. rewrite Low. apply IH; auto.
Qed.

Lemma false_is_zeros x : any_one x = false -> x = repeat false (length x).
Proof. induction x as [|b x IH]; [auto|]. destruct b; simpl; [discriminate|].
  intro H. f_equal. now apply IH. Qed.

Theorem repeated_scan_room_and_toll ps q n : Forall (stays w) ps -> q<w ->
  (forall x y, length x=n -> length y=n -> any_one x <> any_one y ->
    serial ps q x <> serial ps q y) ->
  (INR n <= INR (w^(length ps)) - 1 + INR (w^(length ps))/2 * bill ps n)%R.
Proof.
  intros Hp Hq Hor. set (z:=repeat false n).
  assert (Hz : length z=n) by apply repeat_length.
  assert (Hdiff : forall x, length x=n -> any_one x=true ->
    ends (reference_starts ps q z) (parallel ps) x <> ends (reference_starts ps q z) (parallel ps) z).
  { intros x Hx Ho E. apply (Hor x z Hx Hz); [rewrite Ho; unfold z; rewrite any_one_zeros; discriminate|].
    now apply equal_finish_forces_serial. }
  assert (Hsep : says_whether_any_is_one (reference_starts ps q z) (parallel ps) n).
  { intros x y Hx Hy Hne. destruct (any_one x) eqn:Ex, (any_one y) eqn:Ey; try congruence.
    - apply false_is_zeros in Ey. rewrite Hy in Ey. subst y. now apply Hdiff.
    - apply false_is_zeros in Ex. rewrite Hx in Ex. subst x. intro E. apply (Hdiff y Hy Ey). symmetry; exact E. }
  pose proof (a_row_read_once_pays_to_say_whether_any_is_one (seats ps) _ _
    (legal_start ps q z Hp Hq) (legal_parallel ps Hp) n Hsep) as Hbound.
  rewrite <- seat_count. pose proof (parallel_cost ps n Hp).
  pose proof (pos_INR (seats ps)). nra.
Qed.
End Rounds.

Definition three_way (a b c q:nat) :=
  match q with 0=>a | 1=>b | 2=>c | _=>q end.
Definition first_scan : table := fun t bit q =>
  if bit then match t with 3=>three_way 1 0 2 q | _=>q end else q.
Definition second_scan : table := fun t bit q =>
  if bit then match t with 1=>three_way 2 0 1 q | 2=>three_way 1 0 2 q |
                            3=>three_way 1 2 0 q | _=>q end else q.
Theorem three_bits_in_three_states : forall a b c,
  negb (serial [first_scan;second_scan] 0 [a;b;c] =? 0) = any_one [a;b;c].
Proof. intros [] [] []; reflexivity. Qed.
Theorem six_visits_have_unit_piles :
  map (biggest_pile 3 first_scan) [1;2;3] = [1;1;1] /\
  map (biggest_pile 3 second_scan) [1;2;3] = [1;1;1].
Proof. split; reflexivity. Qed.
End RepeatedPass.

Print Assumptions RepeatedPass.repeated_scan_room_and_toll.
Print Assumptions RepeatedPass.three_bits_in_three_states.
