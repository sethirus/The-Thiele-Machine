(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain.  It states one finite machine and its three price lists here.  Two
   arguments are restated from elsewhere and proved again in this setting:
   the merge a kept flip forces on a finite machine
   (permanent_at_flip_is_not_injective, coq/kernel/nfi/PermanentRecordPricing.v),
   and the room a never-forgetting whole needs, the biggest pile
   (room_factor_is_the_biggest_pile, checks/ch00_free_room.v). *)
(** Chapter three: the toll, Bennett's rule and the room come to one list.

    The machine.  A finite set of states (every state on one list with no
    repeats, and an equality test), any set of instructions, a step, and a
    yes-or-no reading.  The reading is kept when no instruction takes a yes
    state to a no state.  The pile of an instruction on a state q is the
    list of states the instruction sends to q.

    The three lists, each a function from instructions to numbers.
      toll_list     1 if the instruction raises the reading from some state,
                    else 0.
      bennett_list  1 if two different states land on one under the
                    instruction (two arrows meet), else 0.
      room_list     the binary digits of the instruction's biggest pile,
                    rounded up: log2_up of the biggest pile.

    What each list is.
      toll_list_is_the_cheapest       toll_list obeys the toll, and every
                                      price list that obeys it charges each
                                      instruction at least as much.
      bennett_list_is_the_cheapest    the same for Bennett's rule.
      room_factor_is_the_biggest_pile a whole that never forgets carries the
                                      instruction on the part, with an outside
                                      number growing by at most a factor r,
                                      exactly when no pile has more than r
                                      states.
      room_list_is_the_least_room     room_list is the least number of
                                      binary digits the outside must grow by
                                      for some never-forgetting whole to
                                      carry the instruction.

    The join.
      kept_flip_merges                on a finite machine an instruction that
                                      keeps the reading and raises it
                                      somewhere has two arrows meet.
      three_lists_agree               keep the reading, let at most two
                                      states share a finish of any
                                      instruction, and let an instruction
                                      that never raises the reading have no
                                      merges.  Then the three lists are one
                                      list: 1 on every instruction that
                                      raises the reading, 0 on the others.
      lists_agree_only_on_that_kind   whenever the toll's list and the room
                                      agree, at most two states share a
                                      finish and an instruction that never
                                      raises the reading has no merges.
      stamp_and_idle_lists            the two-state stamp beside a move that
                                      does nothing: all three lists are 1 on
                                      the stamp and 0 on the idle move. *)

From Coq Require Import Arith Lia Bool List.
Import ListNotations.

Section SameList.

Variables S I : Type.
Variable S_eq : forall a b : S, {a = b} + {a <> b}.
Variable all : list S.
Hypothesis all_nodup : NoDup all.
Hypothesis all_full : forall s, In s all.
Variable step : S -> I -> S.
Variable yes : S -> bool.

Definition eqb (a b : S) : bool := if S_eq a b then true else false.

Lemma eqb_true : forall a b, eqb a b = true <-> a = b.
Proof. intros a b. unfold eqb. destruct (S_eq a b); split; congruence. Qed.

(** * The machine *)

(** No instruction takes a yes state to a no state. *)
Definition kept : Prop := forall s i, yes s = true -> yes (step s i) = true.

(** The instruction raises the reading from some state. *)
Definition raises (i : I) : Prop := exists s, yes s = false /\ yes (step s i) = true.

(** Two different states land on one: two arrows meet. *)
Definition merges (i : I) : Prop := exists s t, s <> t /\ step s i = step t i.

(** The states the instruction sends to q. *)
Definition pile (i : I) (q : S) : list S := filter (fun s => eqb (step s i) q) all.

Definition biggest_pile (i : I) : nat := list_max (map (fun q => length (pile i q)) all).

(** * The three lists *)

Definition raisesb (i : I) : bool := existsb (fun s => negb (yes s) && yes (step s i)) all.

Definition mergesb (i : I) : bool :=
  existsb (fun s => existsb (fun t => negb (eqb s t) && eqb (step s i) (step t i)) all) all.

Definition toll_list (i : I) : nat := if raisesb i then 1 else 0.
Definition bennett_list (i : I) : nat := if mergesb i then 1 else 0.
Definition room_list (i : I) : nat := Nat.log2_up (biggest_pile i).

Lemma raisesb_spec : forall i, raisesb i = true <-> raises i.
Proof.
  intros i. unfold raisesb, raises. rewrite existsb_exists. split.
  - intros [s [_ H]]. apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H1. eauto.
  - intros [s [H1 H2]]. exists s. split; [apply all_full |]. rewrite H1, H2. reflexivity.
Qed.

Lemma mergesb_spec : forall i, mergesb i = true <-> merges i.
Proof.
  intros i. unfold mergesb, merges. rewrite existsb_exists. split.
  - intros [s [_ H]]. apply existsb_exists in H as [t [_ H]].
    apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H1. apply eqb_true in H2.
    exists s, t. split; [| exact H2]. intros E. apply eqb_true in E. congruence.
  - intros [s [t [Hst E]]]. exists s. split; [apply all_full |].
    apply existsb_exists. exists t. split; [apply all_full |].
    apply andb_true_iff. split.
    + apply negb_true_iff. destruct (eqb s t) eqn:B; [apply eqb_true in B; contradiction | reflexivity].
    + apply eqb_true. exact E.
Qed.

(** * The toll and Bennett's rule: the cheapest lists *)

Definition obeys_toll (c : I -> nat) : Prop :=
  forall s i, yes s = false -> yes (step s i) = true -> 1 <= c i.

Definition obeys_bennett (c : I -> nat) : Prop := forall i, merges i -> 1 <= c i.

Theorem toll_list_is_the_cheapest :
  obeys_toll toll_list /\ forall c, obeys_toll c -> forall i, toll_list i <= c i.
Proof.
  split.
  - intros s i H1 H2. unfold toll_list.
    assert (R : raisesb i = true) by (apply raisesb_spec; exists s; split; assumption).
    rewrite R. lia.
  - intros c Hc i. unfold toll_list. destruct (raisesb i) eqn:B; [| lia].
    apply raisesb_spec in B as [s [H1 H2]]. exact (Hc s i H1 H2).
Qed.

Theorem bennett_list_is_the_cheapest :
  obeys_bennett bennett_list /\ forall c, obeys_bennett c -> forall i, bennett_list i <= c i.
Proof.
  split.
  - intros i Hm. unfold bennett_list. apply mergesb_spec in Hm. rewrite Hm. lia.
  - intros c Hc i. unfold bennett_list. destruct (mergesb i) eqn:B; [| lia].
    apply mergesb_spec in B. exact (Hc i B).
Qed.

(** * The room *)

(** A whole is the part and an outside number stepping together. *)
Definition one_to_one (G : S * nat -> S * nat) : Prop := forall x y, G x = G y -> x = y.
Definition carries (i : I) (G : S * nat -> S * nat) : Prop := forall p n, fst (G (p, n)) = step p i.
Definition fits (G : S * nat -> S * nat) (r : nat) : Prop :=
  forall p n M, n < M -> snd (G (p, n)) < r * M.

Lemma few_below : forall (l : list nat) r, NoDup l -> (forall x, In x l -> x < r) -> length l <= r.
Proof.
  intros l r H B. rewrite <- (seq_length r 0). apply NoDup_incl_length; [exact H |].
  intros x Hx. apply in_seq. specialize (B x Hx). lia.
Qed.

Lemma nodup_map_on : forall {A B : Type} (g : A -> B) (l : list A), NoDup l ->
  (forall x y, In x l -> In y l -> g x = g y -> x = y) -> NoDup (map g l).
Proof.
  intros A B g l. induction l as [|a l IH]; intros H Inj; simpl; [constructor|].
  inversion H; subst. constructor.
  - intro Hin. apply in_map_iff in Hin as [y [E Hy]].
    assert (a = y) by (apply Inj; [left; reflexivity | right; exact Hy | symmetry; exact E]).
    subst. contradiction.
  - apply IH; auto. intros x y Hx Hy E. apply Inj; [right | right |]; auto.
Qed.

Section Rank.
Variable i : I.

(** Where p stands in its pile: how many of its pile come before it in the list. *)
Fixpoint rank (l : list S) (p : S) : nat :=
  match l with
  | [] => 0
  | x :: l' => if S_eq x p then 0 else (if S_eq (step x i) (step p i) then 1 else 0) + rank l' p
  end.

Lemma rank_lt : forall l p, In p l -> rank l p < length (filter (fun s => eqb (step s i) (step p i)) l).
Proof.
  induction l as [|x l IH]; intros p Hp; [destruct Hp |]. simpl.
  unfold eqb at 1. destruct (S_eq x p) as [<- | Hxp].
  - destruct (S_eq (step x i) (step x i)) as [_ | Hn]; [simpl; lia | contradiction].
  - destruct Hp as [Hxp' | Hp]; [contradiction |]. specialize (IH p Hp).
    destruct (S_eq (step x i) (step p i)); simpl; lia.
Qed.

Lemma rank_inj : forall l p p', In p l -> In p' l -> step p i = step p' i -> rank l p = rank l p' -> p = p'.
Proof.
  induction l as [|x l IH]; intros p p' Hp Hp' Hf Hr; [destruct Hp |]. simpl in Hr.
  destruct (S_eq x p) as [<- | Hxp], (S_eq x p') as [<- | Hxp']; [reflexivity | | |].
  - rewrite Hf in Hr. destruct (S_eq (step p' i) (step p' i)); [simpl in Hr; lia | contradiction].
  - rewrite <- Hf in Hr. destruct (S_eq (step p i) (step p i)); [simpl in Hr; lia | contradiction].
  - destruct Hp as [E | Hp]; [contradiction |]. destruct Hp' as [E | Hp']; [contradiction |].
    rewrite Hf in Hr. apply IH; auto. lia.
Qed.

End Rank.

Lemma split_unique : forall r a b n m, a < r -> b < r -> r * n + a = r * m + b -> n = m /\ a = b.
Proof.
  intros r a b n m Ha Hb E.
  destruct (Nat.lt_trichotomy n m) as [Hl | [Heq | Hg]].
  - exfalso. assert (r * (n + 1) <= r * m) by (apply Nat.mul_le_mono_l; lia). nia.
  - subst. lia.
  - exfalso. assert (r * (m + 1) <= r * n) by (apply Nat.mul_le_mono_l; lia). nia.
Qed.

(** The labelled whole: the part moves as the instruction says, and the
    outside's number n becomes r n plus the part's place in its pile. *)
Definition labelled (i : I) (r : nat) (x : S * nat) : S * nat :=
  (step (fst x) i, r * snd x + rank i all (fst x)).

Theorem room_factor_is_the_biggest_pile : forall i r,
  (exists G, one_to_one G /\ carries i G /\ fits G r) <-> (forall q, length (pile i q) <= r).
Proof.
  intros i r. split.
  - intros [G [Hnf [Hc Hfit]]] q.
    rewrite <- (map_length (fun p => snd (G (p, 0)))). apply few_below.
    + apply nodup_map_on; [apply NoDup_filter; exact all_nodup |].
      intros x y Hx Hy E. unfold pile in Hx, Hy. apply filter_In in Hx as [_ Hx]. apply filter_In in Hy as [_ Hy].
      apply eqb_true in Hx. apply eqb_true in Hy.
      assert (EG : G (x, 0) = G (y, 0)).
      { destruct (G (x, 0)) as [a u] eqn:Gx, (G (y, 0)) as [b v] eqn:Gy.
        pose proof (Hc x 0) as Cx. pose proof (Hc y 0) as Cy. rewrite Gx in Cx. rewrite Gy in Cy.
        simpl in *. subst. congruence. }
      apply Hnf in EG. congruence.
    + intros y Hy. apply in_map_iff in Hy as [p [<- _]]. specialize (Hfit p 0 1 Nat.lt_0_1). lia.
  - intro Hpile. exists (labelled i r).
    assert (Hrank : forall p, rank i all p < r).
    { intro p. pose proof (rank_lt i all p (all_full p)). specialize (Hpile (step p i)).
      unfold pile in Hpile. lia. }
    split; [| split].
    + intros [p n] [p' n'] E. unfold labelled in E. simpl in E. injection E as Hf Hs.
      destruct (split_unique r _ _ n n' (Hrank p) (Hrank p') Hs) as [-> Hr].
      f_equal. apply rank_inj with i all; auto.
    + intros p n. reflexivity.
    + intros p n M HnM. unfold labelled. simpl. specialize (Hrank p).
      assert (r * (n + 1) <= r * M) by (apply Nat.mul_le_mono_l; lia). nia.
Qed.

Definition room_suffices (i : I) (d : nat) : Prop :=
  exists G, one_to_one G /\ carries i G /\ fits G (2 ^ d).

Lemma pile_le_biggest : forall i q, length (pile i q) <= biggest_pile i.
Proof.
  intros i q. unfold biggest_pile.
  assert (H : Forall (fun k => k <= list_max (map (fun q => length (pile i q)) all))
                     (map (fun q => length (pile i q)) all)) by (apply list_max_le; lia).
  rewrite Forall_forall in H. apply H. apply in_map_iff. exists q. split; [reflexivity | apply all_full].
Qed.

Lemma biggest_le : forall i n, biggest_pile i <= n <-> forall q, length (pile i q) <= n.
Proof.
  intros i n. split.
  - intros H q. pose proof (pile_le_biggest i q). lia.
  - intros H. unfold biggest_pile. apply list_max_le. apply Forall_forall.
    intros k Hk. apply in_map_iff in Hk as [q [<- _]]. apply H.
Qed.

Lemma log2_up_le_iff : forall a d, Nat.log2_up a <= d <-> a <= 2 ^ d.
Proof.
  intros a d. destruct a as [|a].
  - rewrite Nat.log2_up_nonpos by lia. split; intros; lia.
  - symmetry. apply Nat.log2_up_le_pow2. lia.
Qed.

Lemma room_suffices_iff : forall i d, room_suffices i d <-> room_list i <= d.
Proof.
  intros i d. unfold room_suffices, room_list. rewrite room_factor_is_the_biggest_pile.
  rewrite log2_up_le_iff, biggest_le. reflexivity.
Qed.

Theorem room_list_is_the_least_room :
  forall i, room_suffices i (room_list i) /\ forall d, room_suffices i d -> room_list i <= d.
Proof.
  intros i. split; [apply room_suffices_iff; lia |]. intros d H. apply room_suffices_iff. exact H.
Qed.

(** * Piles and merges *)

Lemma merges_iff_big_pile : forall i, merges i <-> 2 <= biggest_pile i.
Proof.
  intros i. split.
  - intros [s [t [Hst E]]]. pose proof (pile_le_biggest i (step s i)) as Hle.
    assert (H2 : length [s; t] <= length (pile i (step s i))).
    { apply NoDup_incl_length.
      - constructor; [intros [E' | []]; congruence | constructor; [intros [] | constructor]].
      - intros x [<- | [<- | []]]; unfold pile; apply filter_In; split; try apply all_full;
          apply eqb_true; congruence. }
    simpl in H2. lia.
  - intros Hbig. destruct (existsb (fun q => 2 <=? length (pile i q)) all) eqn:B.
    + apply existsb_exists in B as [q [_ Hq]]. apply Nat.leb_le in Hq.
      assert (Hnd : NoDup (pile i q)) by (apply NoDup_filter; exact all_nodup).
      assert (Hin : forall x, In x (pile i q) -> step x i = q).
      { intros x Hx. unfold pile in Hx. apply filter_In in Hx as [_ Hx]. apply eqb_true. exact Hx. }
      destruct (pile i q) as [| a [| b rest]] eqn:Ep; simpl in Hq; try lia.
      exists a, b. split.
      * intros E. subst b. inversion Hnd as [| ? ? Hn _]. apply Hn. left. reflexivity.
      * rewrite (Hin a), (Hin b); [reflexivity | right; left; reflexivity | left; reflexivity].
    + exfalso. assert (H1 : biggest_pile i <= 1).
      { apply biggest_le. intros q. destruct (Nat.le_gt_cases (length (pile i q)) 1) as [H | H]; [exact H |].
        exfalso. assert (existsb (fun q => 2 <=? length (pile i q)) all = true).
        { apply existsb_exists. exists q. split; [apply all_full | apply Nat.leb_le; lia]. }
        congruence. }
      lia.
Qed.

(** * The join *)

(** A kept flip on a finite machine merges two states. *)
Theorem kept_flip_merges : kept -> forall i, raises i -> merges i.
Proof.
  intros Hk i [s [Hs Hflip]]. destruct (mergesb i) eqn:B; [apply mergesb_spec; exact B |]. exfalso.
  assert (Hinj : forall x y, step x i = step y i -> x = y).
  { intros x y E. destruct (S_eq x y) as [Exy | Nxy]; [exact Exy |].
    assert (mergesb i = true) by (apply mergesb_spec; exists x, y; split; assumption). congruence. }
  set (L := filter yes all). set (f := fun t => step t i).
  assert (HinL : forall t, In t L <-> yes t = true).
  { intros t. unfold L. rewrite filter_In. split; [intros [_ H]; exact H | intros H; split; [apply all_full | exact H]]. }
  assert (HndM : NoDup (map f L)).
  { apply nodup_map_on; [apply NoDup_filter; exact all_nodup |]. intros x y _ _ E. apply Hinj. exact E. }
  assert (Hincl : incl (map f L) L).
  { intros y Hy. apply in_map_iff in Hy as [x [<- Hx]]. apply HinL. apply HinL in Hx. apply Hk. exact Hx. }
  assert (Hback : incl L (map f L)) by (apply NoDup_length_incl; [exact HndM | rewrite map_length; lia | exact Hincl]).
  assert (Hfs : In (f s) (map f L)) by (apply Hback; apply HinL; exact Hflip).
  apply in_map_iff in Hfs as [c [Hc HcL]]. apply Hinj in Hc. subst c.
  apply HinL in HcL. congruence.
Qed.

Theorem three_lists_agree :
  kept ->
  (forall i q, length (pile i q) <= 2) ->
  (forall i, ~ raises i -> ~ merges i) ->
  forall i, toll_list i = bennett_list i /\ bennett_list i = room_list i /\
            (raises i -> toll_list i = 1) /\ (~ raises i -> toll_list i = 0).
Proof.
  intros Hk Htwo Hquiet i.
  assert (Hb2 : biggest_pile i <= 2) by (apply biggest_le; apply Htwo).
  destruct (raisesb i) eqn:R.
  - apply raisesb_spec in R as Hr. pose proof (kept_flip_merges Hk i Hr) as Hm.
    pose proof Hm as Hm'. apply merges_iff_big_pile in Hm'. apply mergesb_spec in Hm.
    assert (Eb : biggest_pile i = 2) by lia.
    unfold toll_list, bennett_list, room_list. rewrite R, Hm, Eb.
    repeat split; intros; try reflexivity. contradiction.
  - assert (Hr : ~ raises i) by (intros H; apply raisesb_spec in H; congruence).
    assert (Hm : ~ merges i) by (apply Hquiet; exact Hr).
    assert (Eb : biggest_pile i <= 1).
    { destruct (Nat.le_gt_cases (biggest_pile i) 1) as [H | H]; [exact H |].
      exfalso. apply Hm. apply merges_iff_big_pile. lia. }
    assert (Bm : mergesb i = false) by (destruct (mergesb i) eqn:B; [apply mergesb_spec in B; contradiction | reflexivity]).
    assert (Er : room_list i = 0).
    { unfold room_list. pose proof (proj2 (log2_up_le_iff (biggest_pile i) 0)). simpl in H. lia. }
    unfold toll_list, bennett_list. rewrite R, Bm, Er.
    repeat split; intros; try reflexivity. contradiction.
Qed.

(** The other way round: wherever the toll's list and the room agree, the
    machine is of that kind. *)
Theorem lists_agree_only_on_that_kind :
  (forall i, toll_list i = room_list i) ->
  (forall i q, length (pile i q) <= 2) /\ (forall i, ~ raises i -> ~ merges i).
Proof.
  intros Heq. split.
  - intros i q. assert (H : room_list i <= 1) by (rewrite <- Heq; unfold toll_list; destruct (raisesb i); lia).
    apply log2_up_le_iff in H. pose proof (pile_le_biggest i q). simpl in H. lia.
  - intros i Hr Hm. assert (R : raisesb i = false) by (destruct (raisesb i) eqn:B; [apply raisesb_spec in B; contradiction | reflexivity]).
    assert (H : room_list i <= 0) by (rewrite <- Heq; unfold toll_list; rewrite R; lia).
    apply log2_up_le_iff in H. apply merges_iff_big_pile in Hm. simpl in H. lia.
Qed.

End SameList.

(** * The stamp beside a move that does nothing *)

Inductive SI := Stamp | Idle.

Definition si_step (b : bool) (m : SI) : bool := match m with Stamp => true | Idle => b end.

Definition bool_eq (a b : bool) : {a = b} + {a <> b} := bool_dec a b.

Lemma bools_nodup : NoDup [false; true].
Proof. constructor; [intros [E | []]; discriminate | constructor; [intros [] | constructor]]. Qed.

Lemma bools_full : forall b : bool, In b [false; true].
Proof. intros []; simpl; auto. Qed.

Theorem stamp_and_idle_lists :
  map (toll_list bool SI [false; true] si_step (fun b => b)) [Stamp; Idle] = [1; 0] /\
  map (bennett_list bool SI bool_eq [false; true] si_step) [Stamp; Idle] = [1; 0] /\
  map (room_list bool SI bool_eq [false; true] si_step) [Stamp; Idle] = [1; 0] /\
  kept bool SI si_step (fun b => b) /\
  (forall i q, length (pile bool SI bool_eq [false; true] si_step i q) <= 2) /\
  (forall i, ~ raises bool SI si_step (fun b => b) i -> ~ merges bool SI si_step i).
Proof.
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [| split]]]].
  - intros s [] H; simpl; [reflexivity | exact H].
  - intros [] [];  vm_compute; lia.
  - intros [] Hr [s [t [Hst E]]].
    + apply Hr. exists false. split; reflexivity.
    + apply Hst. exact E.
Qed.

Print Assumptions eqb_true.
Print Assumptions raisesb_spec.
Print Assumptions mergesb_spec.
Print Assumptions toll_list_is_the_cheapest.
Print Assumptions bennett_list_is_the_cheapest.
Print Assumptions few_below.
Print Assumptions nodup_map_on.
Print Assumptions rank_lt.
Print Assumptions rank_inj.
Print Assumptions split_unique.
Print Assumptions room_factor_is_the_biggest_pile.
Print Assumptions pile_le_biggest.
Print Assumptions biggest_le.
Print Assumptions log2_up_le_iff.
Print Assumptions room_suffices_iff.
Print Assumptions room_list_is_the_least_room.
Print Assumptions merges_iff_big_pile.
Print Assumptions kept_flip_merges.
Print Assumptions three_lists_agree.
Print Assumptions lists_agree_only_on_that_kind.
Print Assumptions bools_nodup.
Print Assumptions bools_full.
Print Assumptions stamp_and_idle_lists.
