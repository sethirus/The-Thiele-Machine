(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** Evidence and the cost of equivocation.  Coq 8.18, standard library only, no axioms.

   Part A (a wall leaves evidence, it does not prevent).  A signer whose statements are pairs
   (position, content) that a reader can check, but with no counter, can sign anything.
   Two views a reader accepts are either compatible, or the signer signed two different
   contents for one position: a contradiction anyone holding both statements can check.
   Part B (a fee prices volume, not contradiction).  Each delivery to reader i is charged
   fee i u m, from reader i's own view u and the content m.  The cost of any run, in any
   interleaving, is the sum over readers of what that reader's own sequence costs.  So
   showing v1 to reader 0 and v2 to reader 1 costs exactly walk 0 v1 + walk 1 v2, never more
   than the two honest runs (v1 to both, v2 to both) together, and with one fee table for
   both readers exactly half of their sum. *)

Require Import List Arith Lia.
Import ListNotations.

Definition prefix {A : Type} (u v : list A) := exists t, v = u ++ t.
Definition compat {A : Type} (u v : list A) := prefix u v \/ prefix v u.

(* ------------------------------------------------------------------ *)
(* Part A                                                              *)
(* ------------------------------------------------------------------ *)
Section Evidence.
  Variable Content : Type.
  Variable Content_dec : forall x y : Content, {x = y} + {x <> y}.

  Lemma compat_or_split : forall v w : list Content,
      compat v w \/
      exists p x y, nth_error v p = Some x /\ nth_error w p = Some y /\ x <> y.
  Proof.
    induction v as [|a v IH]; intros w.
    - left. left. exists w. reflexivity.
    - destruct w as [|b w].
      + left. right. exists (a :: v). reflexivity.
      + destruct (Content_dec a b) as [E|N].
        * subst b. destruct (IH w) as [[[t Ht]|[t Ht]] | [p [x [y [Hx [Hy Hxy]]]]]].
          -- left. left. exists t. simpl. now rewrite Ht.
          -- left. right. exists t. simpl. now rewrite Ht.
          -- right. exists (S p), x, y. simpl. auto.
        * right. exists 0, a, b. simpl. auto.
  Qed.

  (* Statements the signer has signed: a list of (position, content), positions from 1. *)
  Definition accepts_view (T : list (nat * Content)) (v : list Content) :=
    forall p x, nth_error v p = Some x -> In (S p, x) T.

  Theorem equivocation_leaves_evidence : forall T v w,
      accepts_view T v -> accepts_view T w -> ~ compat v w ->
      exists n x y, x <> y /\ In (n, x) T /\ In (n, y) T.
  Proof.
    intros T v w Hv Hw Hnc.
    destruct (compat_or_split v w) as [Hc | [p [x [y [Hx [Hy Hxy]]]]]].
    - contradiction.
    - exists (S p), x, y. auto.
  Qed.

  (* And the wall alone does not prevent it: a signer with no counter signs both. *)
  Theorem a_key_alone_can_equivocate : forall a b : Content, a <> b ->
      accepts_view [(1, a); (1, b)] [a] /\ accepts_view [(1, a); (1, b)] [b] /\ ~ compat [a] [b].
  Proof.
    intros a b Hab. repeat split.
    - intros p x Hx. destruct p; simpl in Hx; [inversion Hx; subst; left; reflexivity | destruct p; discriminate].
    - intros p x Hx. destruct p; simpl in Hx; [inversion Hx; subst; right; left; reflexivity | destruct p; discriminate].
    - intros [[t Ht] | [t Ht]]; simpl in Ht; inversion Ht; congruence.
  Qed.
End Evidence.

(* ------------------------------------------------------------------ *)
(* Part B                                                              *)
(* ------------------------------------------------------------------ *)
Section Cost.
  Variable C : Type.
  Variable fee : nat -> list C -> C -> nat.

  (* what reader i pays along its own sequence v, starting from view u *)
  Fixpoint walk (i : nat) (u v : list C) : nat :=
    match v with
    | [] => 0
    | m :: v' => fee i u m + walk i (u ++ [m]) v'
    end.

  Definition upd (s : nat -> list C) (i : nat) (m : C) : nat -> list C :=
    fun j => if Nat.eqb j i then s i ++ [m] else s j.

  (* a run is a list of deliveries (reader, content), in the order they happen *)
  Fixpoint cost (s : nat -> list C) (run : list (nat * C)) : nat :=
    match run with
    | [] => 0
    | (i, m) :: r => fee i (s i) m + cost (upd s i m) r
    end.

  Fixpoint paid_at (k : nat) (s : nat -> list C) (run : list (nat * C)) : nat :=
    match run with
    | [] => 0
    | (i, m) :: r => (if Nat.eqb i k then fee k (s k) m else 0) + paid_at k (upd s i m) r
    end.

  Definition proj (k : nat) (run : list (nat * C)) : list C :=
    map snd (filter (fun d => Nat.eqb (fst d) k) run).

  Lemma paid_at_walk : forall run k s, paid_at k s run = walk k (s k) (proj k run).
  Proof.
    induction run as [|[i m] r IH]; intros k s; simpl; [reflexivity|].
    unfold proj in *. simpl. destruct (Nat.eqb i k) eqn:E.
    - apply Nat.eqb_eq in E. subst i. simpl. rewrite IH. unfold upd. rewrite Nat.eqb_refl. reflexivity.
    - rewrite IH. unfold upd.
      assert (E' : Nat.eqb k i = false) by (rewrite Nat.eqb_sym; exact E). rewrite E'. reflexivity.
  Qed.

  Lemma cost_split2 : forall run s, (forall d, In d run -> fst d = 0 \/ fst d = 1) ->
      cost s run = paid_at 0 s run + paid_at 1 s run.
  Proof.
    induction run as [|[i m] r IH]; intros s H; simpl; [reflexivity|].
    rewrite IH by (intros d Hd; apply H; now right).
    destruct (H (i, m) (or_introl eq_refl)) as [E | E]; simpl in E; subst i; simpl; lia.
  Qed.

  Definition empty : nat -> list C := fun _ => [].

  Theorem cost_is_per_reader : forall run, (forall d, In d run -> fst d = 0 \/ fst d = 1) ->
      cost empty run = walk 0 [] (proj 0 run) + walk 1 [] (proj 1 run).
  Proof.
    intros run H. rewrite cost_split2 by exact H. rewrite !paid_at_walk. reflexivity.
  Qed.

  (* the honest run that shows v to both readers *)
  Definition honest (v : list C) : list (nat * C) := map (pair 0) v ++ map (pair 1) v.

  Lemma honest_readers : forall v d, In d (honest v) -> fst d = 0 \/ fst d = 1.
  Proof.
    intros v d Hd. unfold honest in Hd. apply in_app_or in Hd.
    destruct Hd as [Hd | Hd]; apply in_map_iff in Hd; destruct Hd as [x [<- _]]; simpl; auto.
  Qed.

  Lemma proj_pair_same : forall k v, proj k (map (pair k) v) = v.
  Proof.
    intros k v. induction v as [|x v IH]; [reflexivity|].
    unfold proj in *. simpl. rewrite Nat.eqb_refl. simpl. now rewrite IH.
  Qed.

  Lemma proj_pair_other : forall k j v, j <> k -> proj k (map (pair j) v) = [].
  Proof.
    intros k j v Hjk. induction v as [|x v IH]; [reflexivity|].
    unfold proj in *. simpl. assert (E : Nat.eqb j k = false) by (apply Nat.eqb_neq; exact Hjk).
    rewrite E. exact IH.
  Qed.

  Lemma proj_app : forall k a b, proj k (a ++ b) = proj k a ++ proj k b.
  Proof. intros. unfold proj. now rewrite filter_app, map_app. Qed.

  Lemma honest_cost : forall v, cost empty (honest v) = walk 0 [] v + walk 1 [] v.
  Proof.
    intros v. rewrite cost_is_per_reader by apply honest_readers. unfold honest.
    rewrite !proj_app, proj_pair_same, proj_pair_same,
      (proj_pair_other 0 1) by lia. rewrite (proj_pair_other 1 0) by lia.
    rewrite app_nil_r. reflexivity.
  Qed.

  (* Any run that ends with reader 0 shown v1 and reader 1 shown v2, in any interleaving. *)
  Theorem equivocation_costs_no_more_than_both_honest_runs : forall E v1 v2,
      (forall d, In d E -> fst d = 0 \/ fst d = 1) ->
      proj 0 E = v1 -> proj 1 E = v2 ->
      cost empty E <= cost empty (honest v1) + cost empty (honest v2).
  Proof.
    intros E v1 v2 H H1 H2. rewrite cost_is_per_reader by exact H.
    rewrite H1, H2, !honest_cost. lia.
  Qed.

  Theorem one_fee_table_equivocation_is_the_average : forall E v1 v2,
      (forall u m, fee 0 u m = fee 1 u m) ->
      (forall d, In d E -> fst d = 0 \/ fst d = 1) ->
      proj 0 E = v1 -> proj 1 E = v2 ->
      2 * cost empty E = cost empty (honest v1) + cost empty (honest v2).
  Proof.
    intros E v1 v2 Hsym H H1 H2.
    assert (W : forall v u, walk 0 u v = walk 1 u v).
    { induction v as [|m v IH]; intros u; simpl; [reflexivity|]. rewrite Hsym, IH. reflexivity. }
    rewrite cost_is_per_reader by exact H. rewrite H1, H2, !honest_cost, !W. lia.
  Qed.
End Cost.

Print Assumptions equivocation_leaves_evidence.
Print Assumptions a_key_alone_can_equivocate.
Print Assumptions equivocation_costs_no_more_than_both_honest_runs.
Print Assumptions one_fee_table_equivocation_is_the_average.
