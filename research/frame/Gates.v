(* Chapters 16 and 17. Keep the step relation arbitrary, even when no
   numerical height can be put on any of the records. *)
From Coq Require Import Arith Lia Bool List.
Require Import ch16_the_next_level.

Section Scrap.
Variable P : Type.
Variable step : P -> P -> Prop.
Hypothesis wait : forall p, step p p.
Definition legal (x : nat -> P) := forall k, step (x k) (x (S k)).
Definition copy (x : nat -> P) (n : nat) (p : P) :=
  fun k => if k <=? n then x k else p.

Lemma extend x n p : legal x -> step (x n) p ->
  legal (copy x n p) /\ (forall k, k <= n -> copy x n p k = x k) /\
  (forall k, n < k -> copy x n p k = p).
Proof.
  intros H E. unfold legal, copy. split.
  - intro k. destruct (k <=? n) eqn:A, (S k <=? n) eqn:B;
      first [apply Nat.leb_le in A | apply Nat.leb_gt in A];
      first [apply Nat.leb_le in B | apply Nat.leb_gt in B].
    + apply H.
    + replace k with n by lia. exact E.
    + lia.
    + apply wait.
  - split; intros k G; destruct (k <=? n) eqn:A;
      first [apply Nat.leb_le in A | apply Nat.leb_gt in A]; first [reflexivity | lia].
Qed.

Theorem scrap (test : (nat -> P) -> bool) x n p :
  (forall y z, (forall k, k <= n -> y k = z k) -> test y = test z) ->
  legal x -> test x = true -> step (x n) p -> p <> x n ->
  exists y z, legal y /\ legal z /\ test y = true /\ test z = true /\
    (forall k, n <= k -> y k = x n) /\ z (S n) <> z n.
Proof.
  intros view H T E diff.
  destruct (extend x n (x n) H (wait _)) as [Hy [Ay By]].
  destruct (extend x n p H E) as [Hz [Az Bz]].
  exists (copy x n (x n)), (copy x n p).
  rewrite (view _ x Ay), (view _ x Az), Bz by lia.
  rewrite Az by lia. repeat split; try assumption.
  intros k L. destruct (Nat.eq_dec n k); [subst k; apply Ay | apply By]; lia.
Qed.
End Scrap.

Section StrictCheck.
Variables (State : Type) (box : State -> bool) (x : nat -> State) (passes : State -> Prop).
Hypothesis kept : forall a b, a <= b -> box (x a) = true -> box (x b) = true.
Definition up j := box (x j) = false /\ box (x (S j)) = true.
Hypothesis checked : forall j, up j -> exists k, k < j /\ passes (x k).

Theorem both_ends j : up j -> exists k, k < j /\ passes (x k) /\
  box (x k) = false /\ box (x (S k)) = false.
Proof.
  intro U. destruct (checked _ U) as [k [L H]]. destruct U as [D _].
  assert (before : forall i, i <= j -> box (x i) = false).
  { intros i B. destruct (box (x i)) eqn:V; [|reflexivity].
    rewrite (kept _ _ B V) in D. discriminate. }
  exists k. repeat split; try assumption; apply before; lia.
Qed.

Corollary grounded (needs : forall s, passes s -> box s = true) j : ~ up j.
Proof.
  intro U. destruct (both_ends _ U) as [k [_ [P [B _]]]].
  rewrite (needs _ P) in B. discriminate.
Qed.
End StrictCheck.

Import LevelUp ListNotations.

(* An arbitrary strict upper rise. The upper machine need not supply a
   Boolean question that identifies the rise. *)
Section Price.
Variables (L I R : Type) (move : I -> L -> L) (read : L -> R) (leL : R -> R -> Prop)
          (price : I -> nat) (gate : R -> bool).
Hypothesis lr : forall a, leL a a.
Hypothesis lt : forall a b c, leL a b -> leL b c -> leL a c.
Hypothesis mono : forall i x, leL (read x) (read (move i x)).
Hypothesis stays : forall x y, leL x y -> gate x = true -> gate y = true.
Variables (U J Q : Type) (act : J -> U -> U) (watch : U -> Q) (leU : Q -> Q -> Prop)
          (charge : J -> nat).
Hypothesis ur : forall a, leU a a.
Hypothesis ut : forall a b c, leU a b -> leU b c -> leU a c.
Hypothesis toll : forall j y, ~ leU (watch (act j y)) (watch y) -> 1 <= charge j.

Theorem strict_bill c l s :
  (forall w, gate (read (runM L I move w (snd s))) = true -> c <= totalM I price w) ->
  ~ leU (watch (fst (runC L I R move read U J act gate l s))) (watch (fst s)) ->
  S c <= totalC I price J charge l.
Proof.
  intros floor rise.
  pose proof (steps_only_on_a_settled_point L I R move read leL lr lt mono
    U J Q act watch leU ur gate stays l s rise) as open_gate.
  rewrite snd_run in open_gate.
  specialize (floor _ open_gate).
  pose proof (rise_above_is_paid_above L I R move read U J Q act watch leU
    charge ur ut toll gate l s rise).
  rewrite total_split. lia.
Qed.
End Price.

(* Here immobility is required only of actual steps from open states.
   Incomparable or unreachable records can be ignored. *)
Section Freeze.
Variables (L I R : Type) (move : I -> L -> L) (read : L -> R)
          (U J : Type) (act : J -> R -> U -> U) (gate : R -> bool).
Hypothesis freeze : forall i x, gate (read x) = true -> read (move i x) = read x.
Let run := runR L I R move read U J act gate.
Let observations := reads L I R move read U J act gate.

Lemma fixed l s : gate (read (snd s)) = true -> read (snd (run l s)) = read (snd s).
Proof.
  revert s. induction l as [|[i|j] l IH]; intros [y x] G; simpl in *.
  - reflexivity.
  - rewrite IH; simpl; rewrite (freeze i x G); auto.
  - rewrite G. apply IH. exact G.
Qed.

Theorem final_read l s r : In r (observations l s) -> read (snd (run l s)) = r.
Proof.
  revert s. induction l as [|[i|j] l IH]; intros [y x] H; simpl in *.
  - contradiction.
  - apply IH. exact H.
  - destruct (gate (read x)) eqn:G.
    + destruct H as [<-|H]; [apply fixed; exact G | apply IH; exact H].
    + apply IH. exact H.
Qed.
End Freeze.

Definition latch (signal old : bool) := signal || old.
Definition mark (_ : unit) := latch true.
Lemma retained signal : latch signal true = true.
Proof. destruct signal; reflexivity. Qed.
Definition one (_ : unit) := 1.
Theorem tight k :
  Tower.runT bool unit bool mark (fun x => x) (fun x => x)
    (Tower.climb unit [tt] k) (fun _ => false) k = true /\
  Tower.totalT unit one (Tower.climb unit [tt] k) = S k.
Proof.
  split.
  - exact (Tower.tower_can_settle bool unit bool mark (fun x => x) (fun x => x)
      [tt] false k eq_refl).
  - rewrite Tower.climb_cost. simpl. lia.
Qed.

Require Import UniversalCertificationCost.
(* The latch in the tower has a permanent reading and an exact bill. *)
Definition gate_meter : CertificationSystem.
Proof.
  refine (mk_cert_system bool unit (fun b i => mark i b) one (fun b => b) _).
  intros. unfold one. lia.
Defined.
Theorem first_mark w :
  cs_cert gate_meter (cs_run gate_meter w false) = true <->
  cs_total_cost gate_meter w > 0.
Proof.
  assert (H : forall u, cs_run gate_meter u true = true).
  { induction u as [|[] u IH]; simpl; auto. }
  destruct w as [|[] w]; simpl; [split; [discriminate|lia]|]. change (cs_run gate_meter w true = true <-> S (cs_total_cost gate_meter w) > 0). rewrite (H w). intuition lia.
Qed.
