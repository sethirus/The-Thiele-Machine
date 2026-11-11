(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   machine, prices, lists and trees as hypotheses and uses only the Coq standard library, so it
   does not import the foundation chain. *)
(** Chapter twelve: count the rivals.

    A tree of yes-or-no questions is a leaf, or a question with a tree for
    each answer ([tree]).  The number of halvings it takes to point at one
    thing on a list of n is the rounded-up base-two logarithm of n
    ([halvings]); [halvings_point_at_one] shows it is the fewest questions
    deep a tree can be and still have n leaves.  A run is a list of moves of
    any machine, each move with one price; its paid steps are the steps
    charged at least one, and what it paid is the sum of the charges.

      leaves_le_two_to_the_depth
                                a tree d questions deep has at most 2 to the
                                d leaves.
      halvings_point_at_one     every tree with at least n leaves is at
                                least [halvings n] deep, and the full tree
                                [halvings n] deep has at least n leaves.
      a_covered_narrowing_is_paid_for
                                a run comes with a long list and a short
                                list; if a tree no deeper than the run's
                                paid steps has enough leaves to cover the
                                narrowing (the long list is at most its
                                leaves times the short one), the run paid at
                                least the halvings to point at one thing on
                                the long list minus the same for the short
                                list.  The count does not use that the short
                                list sits inside the long one.
      a_set_share_bounds_the_halvings
                                if each test in a row of tests keeps at least
                                one over 2 to the k of the list standing in
                                front of it, the halvings dropped are at
                                most k times the number of tests.
      the_survivors_are_on_the_list_and_keep_the_start,
      the_run_narrows_its_list_and_pays
                                the run does the narrowing itself: the list
                                is of candidate starts, every test step of
                                the run is asked again of each candidate by
                                running the same moves from it, and a
                                candidate stays while it answers every test
                                the way the run did.  The survivors sit on
                                the list and keep the real start.  When
                                every test step is charged at least one and
                                every test keeps at least one over 2 to the
                                k of the list, the halvings dropped are at
                                most k times what the run paid.
      eight_things_and_one_question, the_share_does_real_work
                                without the share the bound breaks: eight
                                things and one test, "is it this one?",
                                drop three halvings for one paid step, and
                                for every k, 2 to the k + 1 things and the
                                same test drop k + 1 halvings for one paid
                                step. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.

(** * Trees of questions *)

Inductive tree : Type :=
| leaf
| ask (yes no : tree).

Fixpoint depth (t : tree) : nat :=
  match t with
  | leaf => 0
  | ask y n => S (Nat.max (depth y) (depth n))
  end.

Fixpoint leaves (t : tree) : nat :=
  match t with
  | leaf => 1
  | ask y n => leaves y + leaves n
  end.

(** The full tree d questions deep. *)
Fixpoint full (d : nat) : tree :=
  match d with
  | 0 => leaf
  | S d' => ask (full d') (full d')
  end.

Lemma full_depth : forall d, depth (full d) = d.
Proof. induction d as [| d IH]; simpl; [reflexivity | rewrite IH, Nat.max_id; reflexivity]. Qed.

Lemma full_leaves : forall d, leaves (full d) = 2 ^ d.
Proof. induction d as [| d IH]; simpl; [reflexivity | rewrite IH; lia]. Qed.

Theorem leaves_le_two_to_the_depth : forall t, leaves t <= 2 ^ depth t.
Proof.
  induction t as [| y IHy n IHn]; simpl; [lia |].
  assert (2 ^ depth y <= 2 ^ Nat.max (depth y) (depth n)) by (apply Nat.pow_le_mono_r; lia).
  assert (2 ^ depth n <= 2 ^ Nat.max (depth y) (depth n)) by (apply Nat.pow_le_mono_r; lia).
  lia.
Qed.

(** The halvings it takes to point at one thing on a list of n. *)
Definition halvings (n : nat) : nat := Nat.log2_up n.

Lemma halvings_le : forall n d, n <= 2 ^ d -> halvings n <= d.
Proof.
  intros n d H. unfold halvings. destruct n as [| n].
  - change (Nat.log2_up 0) with 0. lia.
  - apply (proj1 (Nat.log2_up_le_pow2 (S n) d ltac:(lia))). exact H.
Qed.

Lemma le_two_to_the_halvings : forall n, n <= 2 ^ halvings n.
Proof.
  intro n. unfold halvings. destruct n as [| n]; [simpl; lia |].
  apply (proj2 (Nat.log2_up_le_pow2 (S n) (Nat.log2_up (S n)) ltac:(lia))). lia.
Qed.

Theorem halvings_point_at_one : forall n,
  (forall t, n <= leaves t -> halvings n <= depth t) /\
  n <= leaves (full (halvings n)).
Proof.
  intro n. split.
  - intros t H. apply halvings_le. pose proof (leaves_le_two_to_the_depth t). lia.
  - rewrite full_leaves. apply le_two_to_the_halvings.
Qed.

Lemma halvings_pow2 : forall m, halvings (2 ^ m) = m.
Proof. intro m. unfold halvings. apply Nat.log2_up_pow2. lia. Qed.

(** A long list at most l times a short one drops at most [halvings l]. *)
Lemma cover_halvings : forall a b l,
  a <= l * b -> halvings a - halvings b <= halvings l.
Proof.
  intros a b l H. unfold halvings. destruct b as [| b].
  - rewrite Nat.mul_0_r in H. assert (a = 0) by lia. subst a. change (Nat.log2_up 0) with 0. lia.
  - assert (H1 : Nat.log2_up a <= Nat.log2_up (l * S b)) by (apply Nat.log2_up_le_mono; exact H).
    destruct l as [| l].
    + simpl in H. assert (a = 0) by lia. subst a. change (Nat.log2_up 0) with 0. lia.
    + assert (H2 : Nat.log2_up (S l * S b) <= Nat.log2_up (S l) + Nat.log2_up (S b))
        by (apply Nat.log2_up_mul_above; lia).
      lia.
Qed.

(** * A run and what it paid *)

Section Run.

Variables (S I : Type).
Variable step : S -> I -> S.
Variable price : I -> nat.

Fixpoint run (tr : list I) (s : S) : S :=
  match tr with
  | [] => s
  | i :: rest => run rest (step s i)
  end.

(** What the run paid: the sum of what each step was charged. *)
Fixpoint paid (tr : list I) : nat :=
  match tr with
  | [] => 0
  | i :: rest => price i + paid rest
  end.

(** The paid steps: the steps charged at least one. *)
Fixpoint paid_steps (tr : list I) : nat :=
  match tr with
  | [] => 0
  | i :: rest => (if Nat.leb 1 (price i) then 1 else 0) + paid_steps rest
  end.

Lemma paid_steps_le_paid : forall tr, paid_steps tr <= paid tr.
Proof.
  induction tr as [| i tr IH]; simpl; [lia |].
  destruct (price i) as [| n]; simpl; lia.
Qed.

Theorem a_covered_narrowing_is_paid_for :
  forall (X : Type) (tr : list I) (long short : list X) (t : tree),
    length long <= leaves t * length short ->
    depth t <= paid_steps tr ->
    halvings (length long) - halvings (length short) <= paid tr.
Proof.
  intros X tr long short t Hcover Hdeep.
  pose proof (cover_halvings _ _ _ Hcover) as Hc.
  pose proof (proj1 (halvings_point_at_one (leaves t)) t (le_n _)) as Ht.
  pose proof (paid_steps_le_paid tr). lia.
Qed.

End Run.

Arguments run {S I} step tr s.
Arguments paid {I} price tr.
Arguments paid_steps {I} price tr.

(** * Narrowing by tests that keep a share *)

Section Narrowing.

Variable X : Type.

Fixpoint narrow (fs : list (X -> bool)) (L : list X) : list X :=
  match fs with
  | [] => L
  | f :: fs' => narrow fs' (filter f L)
  end.

(** The length of the list in front of each test and after it. *)
Fixpoint stages (fs : list (X -> bool)) (L : list X) : list (nat * nat) :=
  match fs with
  | [] => []
  | f :: fs' => (length L, length (filter f L)) :: stages fs' (filter f L)
  end.

Lemma narrow_keeps_exactly : forall fs L x,
  In x (narrow fs L) <-> In x L /\ forallb (fun f => f x) fs = true.
Proof.
  induction fs as [| f fs IH]; intros L x; simpl.
  - split; [intro H; split; [exact H | reflexivity] | intros [H _]; exact H].
  - rewrite IH, filter_In, andb_true_iff. tauto.
Qed.

Lemma share_cover : forall fs L k,
  Forall (fun st => fst st <= 2 ^ k * snd st) (stages fs L) ->
  length L <= 2 ^ (k * length fs) * length (narrow fs L).
Proof.
  induction fs as [| f fs IH]; intros L k H; simpl in *.
  - rewrite Nat.mul_0_r. simpl. lia.
  - inversion H as [| st rest Hk Hrest]; subst. simpl in Hk.
    specialize (IH (filter f L) k Hrest).
    replace (k * S (length fs)) with (k + k * length fs) by lia.
    rewrite Nat.pow_add_r, <- Nat.mul_assoc.
    assert (2 ^ k * length (filter f L)
            <= 2 ^ k * (2 ^ (k * length fs) * length (narrow fs (filter f L))))
      by (apply Nat.mul_le_mono_l; exact IH).
    lia.
Qed.

Theorem a_set_share_bounds_the_halvings : forall fs L k,
  Forall (fun st => fst st <= 2 ^ k * snd st) (stages fs L) ->
  halvings (length L) - halvings (length (narrow fs L)) <= k * length fs.
Proof.
  intros fs L k H.
  pose proof (cover_halvings _ _ _ (share_cover fs L k H)) as Hc.
  rewrite halvings_pow2 in Hc. exact Hc.
Qed.

End Narrowing.

Arguments narrow {X} fs L.
Arguments stages {X} fs L.

(** * The run does the narrowing itself *)

Section RunNarrowing.

Variables (S I : Type).
Variable step : S -> I -> S.
Variable price : I -> nat.

(** Which moves are tests, and what each asks of the state it runs in. *)
Variable test : I -> option (S -> bool).

(** The test steps of a run. *)
Fixpoint test_steps (tr : list I) : nat :=
  match tr with
  | [] => 0
  | i :: rest => (match test i with Some _ => 1 | None => 0 end) + test_steps rest
  end.

(** The tests the run made, each with the moves made before it. *)
Fixpoint tests_made (pre tr : list I) : list (list I * (S -> bool)) :=
  match tr with
  | [] => []
  | i :: rest =>
      match test i with
      | Some t => (pre, t) :: tests_made (pre ++ [i]) rest
      | None => tests_made (pre ++ [i]) rest
      end
  end.

(** A candidate start x answers a test the way the run from s0 did: the
    same moves made from x reach a state where the test gives the same
    answer. *)
Definition answers_alike (s0 : S) (bt : list I * (S -> bool)) (x : S) : bool :=
  Bool.eqb (snd bt (run step (fst bt) x)) (snd bt (run step (fst bt) s0)).

Definition run_tests (s0 : S) (tr : list I) : list (S -> bool) :=
  map (answers_alike s0) (tests_made [] tr).

(** The candidates left standing after the run's tests. *)
Definition survivors (s0 : S) (tr : list I) (L : list S) : list S :=
  narrow (run_tests s0 tr) L.

Lemma tests_made_length : forall tr pre, length (tests_made pre tr) = test_steps tr.
Proof.
  induction tr as [| i tr IH]; intro pre; simpl; [reflexivity |].
  destruct (test i); simpl; rewrite IH; reflexivity.
Qed.

Lemma test_steps_le_paid_steps :
  (forall i t, test i = Some t -> 1 <= price i) ->
  forall tr, test_steps tr <= paid_steps price tr.
Proof.
  intros Hq tr. induction tr as [| i tr IH]; simpl; [lia |].
  destruct (test i) as [t |] eqn:E.
  - pose proof (Hq i t E). destruct (price i) as [| n]; [lia |]. simpl. lia.
  - destruct (Nat.leb 1 (price i)); simpl; lia.
Qed.

Theorem the_survivors_are_on_the_list_and_keep_the_start : forall s0 tr L,
  incl (survivors s0 tr L) L /\ (In s0 L -> In s0 (survivors s0 tr L)).
Proof.
  intros s0 tr L. unfold survivors. split.
  - intros x Hx. apply narrow_keeps_exactly in Hx. apply Hx.
  - intro H. apply narrow_keeps_exactly. split; [exact H |].
    apply forallb_forall. intros f Hf. unfold run_tests in Hf.
    apply in_map_iff in Hf as [bt [<- _]]. unfold answers_alike. apply eqb_reflx.
Qed.

Theorem the_run_narrows_its_list_and_pays :
  (forall i t, test i = Some t -> 1 <= price i) ->
  forall (s0 : S) (tr : list I) (L : list S) (k : nat),
    Forall (fun st => fst st <= 2 ^ k * snd st) (stages (run_tests s0 tr) L) ->
    halvings (length L) - halvings (length (survivors s0 tr L)) <= k * paid price tr.
Proof.
  intros Hq s0 tr L k Hshare.
  pose proof (a_set_share_bounds_the_halvings S (run_tests s0 tr) L k Hshare) as Hb.
  unfold run_tests at 2 in Hb. rewrite map_length, tests_made_length in Hb.
  pose proof (test_steps_le_paid_steps Hq tr) as H1.
  pose proof (paid_steps_le_paid I price tr) as H2.
  assert (k * test_steps tr <= k * paid price tr) by (apply Nat.mul_le_mono_l; lia).
  unfold survivors. lia.
Qed.

End RunNarrowing.

Arguments survivors {S I} step test s0 tr L.
Arguments run_tests {S I} step test s0 tr.

(** * Without the share the bound breaks *)

(** The candidates are numbers; the one move asks "is it this one?" of
    the number 0, changes nothing, and is charged one. *)
Inductive question : Type := is_it_this_one.

Definition stay (x : nat) (_ : question) : nat := x.

Definition one_each (_ : question) : nat := 1.

Definition asks (_ : question) : option (nat -> bool) := Some (fun x => Nat.eqb x 0).

Lemma no_one_past_zero : forall m start, 1 <= start ->
  filter (answers_alike nat question stay 0 ([], fun x => Nat.eqb x 0)) (seq start m) = [].
Proof.
  induction m as [| m IH]; intros start Hs; simpl; [reflexivity |].
  unfold answers_alike at 1. simpl.
  destruct start as [| start']; [lia |]. simpl. apply IH. lia.
Qed.

Lemma one_survivor : forall m,
  survivors stay asks 0 [is_it_this_one] (seq 0 (S m)) = [0].
Proof.
  intro m. unfold survivors, run_tests. simpl.
  unfold answers_alike at 1. simpl. f_equal. apply no_one_past_zero. lia.
Qed.

Theorem eight_things_and_one_question :
  let L := seq 0 8 in
  halvings (length L) - halvings (length (survivors stay asks 0 [is_it_this_one] L)) = 3 /\
  paid one_each [is_it_this_one] = 1 /\
  ~ Forall (fun st => fst st <= 2 ^ 1 * snd st) (stages (run_tests stay asks 0 [is_it_this_one]) L).
Proof.
  intro L. unfold L. rewrite (one_survivor 7). split; [reflexivity |]. split; [reflexivity |].
  unfold run_tests. simpl. intro H. inversion H as [| st rest Hk _]. simpl in Hk. lia.
Qed.

Lemma one_stage : forall m,
  stages (run_tests stay asks 0 [is_it_this_one]) (seq 0 (S m)) = [(S m, 1)].
Proof.
  intro m. unfold run_tests. simpl map. unfold stages.
  rewrite seq_length. f_equal. f_equal.
  change (seq 0 (S m)) with (0 :: seq 1 m). simpl filter.
  unfold answers_alike at 1. simpl. rewrite no_one_past_zero by lia. reflexivity.
Qed.

Theorem the_share_does_real_work : forall k,
  let L := seq 0 (2 ^ S k) in
  k * paid one_each [is_it_this_one]
    < halvings (length L) - halvings (length (survivors stay asks 0 [is_it_this_one] L)) /\
  ~ Forall (fun st => fst st <= 2 ^ k * snd st) (stages (run_tests stay asks 0 [is_it_this_one]) L).
Proof.
  intros k L. unfold L.
  assert (Hpos : 2 ^ S k = S (2 ^ S k - 1)) by (pose proof (Nat.pow_nonzero 2 (S k)); lia).
  split.
  - rewrite Hpos, one_survivor, <- Hpos, seq_length, halvings_pow2. simpl. lia.
  - rewrite Hpos, one_stage, <- Hpos. intro H. inversion H as [| st rest Hk _].
    cbn [fst snd] in Hk.
    pose proof (Nat.pow_nonzero 2 k ltac:(lia)). lia.
Qed.

Print Assumptions full_depth.
Print Assumptions full_leaves.
Print Assumptions leaves_le_two_to_the_depth.
Print Assumptions halvings_le.
Print Assumptions le_two_to_the_halvings.
Print Assumptions halvings_point_at_one.
Print Assumptions halvings_pow2.
Print Assumptions cover_halvings.
Print Assumptions paid_steps_le_paid.
Print Assumptions a_covered_narrowing_is_paid_for.
Print Assumptions narrow_keeps_exactly.
Print Assumptions share_cover.
Print Assumptions a_set_share_bounds_the_halvings.
Print Assumptions tests_made_length.
Print Assumptions test_steps_le_paid_steps.
Print Assumptions the_survivors_are_on_the_list_and_keep_the_start.
Print Assumptions the_run_narrows_its_list_and_pays.
Print Assumptions no_one_past_zero.
Print Assumptions one_survivor.
Print Assumptions eight_things_and_one_question.
Print Assumptions one_stage.
Print Assumptions the_share_does_real_work.
