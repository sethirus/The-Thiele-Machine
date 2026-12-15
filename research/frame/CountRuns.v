(* Costs that depend on the starting state of the step, and exact
   counter boundaries that do not assume any bound on the run. *)
From Coq Require Import List Arith Lia Bool ZArith.
Import ListNotations.

Section Runs.
Variables (X I : Type) (step : X -> I -> X).
Fixpoint finish (x:X) (l:list I) :=
  match l with [] => x | i::t => finish (step x i) t end.
Fixpoint cost (p:X -> I -> nat) (x:X) (l:list I) :=
  match l with [] => 0 | i::t => p x i + cost p (step x i) t end.

Variable p : X -> I -> nat.
Variable mu : X -> nat.
Hypothesis exact_step : forall x i, mu (step x i) = mu x + p x i.
Lemma step_invariant_iff_free x i : mu (step x i) = mu x <-> p x i = 0.
Proof. rewrite exact_step. lia. Qed.
Lemma conservation x l : mu (finish x l) = mu x + cost p x l.
Proof.
  revert x. induction l; intros; simpl; [lia | rewrite IHl, exact_step; lia].
Qed.
Theorem cycle_free x l : finish x l = x -> cost p x l = 0.
Proof. intro e. pose proof (conservation x l). rewrite e in H. lia. Qed.
Theorem new_landing x l i : 0 < p (finish x l) i -> step (finish x l) i <> x.
Proof.
  intros h e. pose proof (exact_step (finish x l) i) as K.
  rewrite e, conservation in K. lia.
Qed.
Lemma press i j x : finish x (repeat i (S j)) = step (finish x (repeat i j)) i.
Proof. revert x. induction j; intros; [reflexivity | apply IHj]. Qed.
Theorem endless i (positive : forall x, 0 < p x i) x :
  forall a b, a < b -> mu (finish x (repeat i a)) < mu (finish x (repeat i b)).
Proof.
  intros a b h. induction h as [|b h ih]; rewrite press, exact_step;
    [specialize (positive (finish x (repeat i a))) | specialize (positive (finish x (repeat i b)))]; lia.
Qed.

Variable phi : X -> Z.
Local Open Scope Z_scope.
Theorem potential_floor :
  (forall x i, 0 <= Z.of_nat (p x i) + phi (step x i) - phi x) <->
  (forall x l, phi x - phi (finish x l) <= Z.of_nat (cost p x l)).
Proof.
  split.
  - intros h x l. revert x. induction l as [|i l ih]; intro x; simpl; [lia |].
    specialize (ih (step x i)). specialize (h x i). lia.
  - intros h x i. specialize (h x [i]). simpl in h. lia.
Qed.
Theorem potential_ceiling a :
  (forall x i, Z.of_nat (p x i) + phi (step x i) - phi x <= a) <->
  (forall x l, Z.of_nat (cost p x l) <= a * Z.of_nat (length l) + phi x - phi (finish x l)).
Proof.
  split.
  - intros h x l. revert x. induction l as [|i l ih]; intro x; cbn [cost finish length]; [lia |].
    specialize (ih (step x i)). specialize (h x i).
    rewrite Nat2Z.inj_add.
    rewrite Nat2Z.inj_succ, Z.mul_succ_r. lia.
  - intros h x i. specialize (h x [i]). simpl in h. lia.
Qed.
Local Close Scope Z_scope.

Variable box : X -> bool.
Definition mark x i := if box x then 0 else if box (step x i) then 1 else 0.
Hypothesis toll : forall x i, box x = false -> box (step x i) = true -> 1 <= p x i.
Theorem count x l : cost mark x l <= cost p x l.
Proof.
  revert x. induction l as [|i l ih]; intro x; simpl; [lia|].
  specialize (ih (step x i)). unfold mark at 1.
  specialize (toll x i). destruct (box x), (box (step x i)); simpl in *; intuition lia.
Qed.
Theorem paid x l : box x = false -> box (finish x l) = true -> 1 <= cost p x l.
Proof.
  revert x. induction l as [|i l ih]; intros x D U; simpl in *; [congruence|].
  destruct (box (step x i)) eqn:e;
    [pose proof (toll x i D e)|pose proof (ih _ e U)]; lia.
Qed.
End Runs.

Definition pop (s k : nat) := s - Nat.min k s + 1.
Definition work (s k : nat) := Nat.min k s + 1.
Theorem stack s l :
  cost nat nat pop work s l + finish nat nat pop s l = 2 * length l + s.
Proof.
  revert s. induction l as [|i l ih]; intro s; simpl; [lia|].
  specialize (ih (pop s i)). unfold work, pop in *. lia.
Qed.
Theorem switch :
  finish bool bool (fun _ i => i) false [true] =
  finish bool bool (fun _ i => i) false [false;true] /\
  ~ (exists f : bool -> list bool, forall l, f (finish bool bool (fun _ i => i) false l) = l) /\
  (forall g : list bool -> list bool, (forall l, g l = l) -> forall l, g l = id l).
Proof.
  split; [reflexivity|]. split; [|auto].
  intros [f h]. pose proof (h [true]). specialize (h [false;true]). simpl in *. congruence.
Qed.

Inductive button := Wait | Work | Check | Stamp.
Definition press_board (x:bool) (i:button) := match i with Stamp => true | _ => x end.
Definition bill (b:nat) (_:bool) (i:button) := match i with Stamp => 1 | Check => b | _ => 0 end.
Theorem board b :
  (forall x i, x = true -> press_board x i = true) /\
  (forall x i, x = false -> press_board x i = true -> 1 <= bill b x i) /\
  (forall P : bool -> Prop, P true -> P (finish bool button press_board false [Stamp])) /\
  finish bool button press_board false [Stamp] = true /\
  finish bool button press_board false [Check;Stamp] = true /\
  ~ In Check [Stamp] /\
  cost bool button press_board (bill b) false [Stamp] = 1 /\
  cost bool button press_board (bill b) false [Check;Stamp] = 1 + b.
Proof.
  split; [intros [] []; simpl; congruence|].
  split; [intros [] []; simpl; intuition (try discriminate; try lia)|].
  split; [intros P h; exact h|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [simpl; intros [H|[]]; discriminate|]. split; [reflexivity|simpl;lia].
Qed.

Theorem uncharged (X I R:Type) (d:X -> I -> X) (r:X -> R) (leR:R -> R -> Prop)
    (p:I -> nat) i (eqd : forall j, {j=i}+{j<>i}) :
  (forall x j, ~ leR (r (d x j)) (r x) -> 1 <= p j) ->
  (forall x, leR (r (d x i)) (r x)) ->
  exists q:I -> nat, q i = 0 /\ forall x j, ~ leR (r (d x j)) (r x) -> 1 <= q j.
Proof.
  intros price silent. exists (fun j => if eqd j then 0 else p j).
  split; [destruct (eqd i); congruence|].
  intros x j rise. destruct (eqd j); [subst j; contradiction (rise (silent x))|exact (price x j rise)].
Qed.

Definition guarded (s : bool * bool) (i : button) :=
  match i with
  | Check => (fst s,true)
  | Stamp => (fst s || snd s,snd s)
  | _ => s
  end.
Theorem checked l :
  let x := finish _ _ guarded (false,false) l in
  (fst x = true \/ snd x = true) -> In Check l.
Proof.
  induction l as [|i l IH]; simpl; [intuition discriminate|].
  destruct i; simpl; auto.
Qed.

Theorem blind (X O : Type) (view:X -> O) (m:X -> nat) x y :
  view x = view y -> m x <> m y -> ~ exists f, forall z, f (view z) = m z.
Proof.
  intros same different [f reader]. apply different.
  now rewrite <- (reader x), <- (reader y), same.
Qed.

Theorem capable (X I : Type) (raise:X -> I -> Prop) (p:I -> nat)
    (floor:forall x i, raise x i -> 1 <= p i)
    (limit:forall i, p i <= 1)
    (silent:forall i, (~ exists x, raise x i) -> p i = 0) :
  forall i, ((exists x, raise x i) -> p i = 1) /\
    ((~ exists x, raise x i) -> p i = 0) /\
    (forall x, (exists y, raise y i) -> ~raise x i -> p i = 1).
Proof.
  intro i. specialize (limit i).
  assert (price : (exists x, raise x i) -> p i = 1).
  { intros [x r]. specialize (floor x i r). lia. }
  auto.
Qed.

From Kernel Require Import UniversalCertificationCost.
(* Count every upward crossing, including those after a reset. *)
Theorem paid_crossings (C : CertificationSystem) x w :
  cost _ _ (cs_step C) (mark _ _ (cs_step C) (cs_cert C)) x w <= cs_total_cost C w.
Proof.
  pose (p := fun (_ : cs_state C) => cs_cost C).
  assert (E : forall l s, cost _ _ (cs_step C) p s l = cs_total_cost C l).
  { induction l; intros; simpl; [reflexivity|]. now rewrite IHl. }
  rewrite <- (E w x). exact (count _ _ _ p (fun _ => 0%Z) _ (cs_cert_costs C) x w).
Qed.

Section Prices.
Variables (X I R : Type) (next : X -> I -> X).
Variables (read : X -> R) (leq : R -> R -> Prop) (price : I -> nat).

(* The extra halving hypothesis is only used for the entropy bound,
   replayed separately in ch06_the_certainty_count. *)
Theorem two_climbs
    (grows : forall x i, leq (read x) (read (next x i)))
    (paid : forall x i, ~leq (read (next x i)) (read x) -> 1 <= price i)
    x i total :
  leq (read x) (read (next x i)) /\ total <= total + price i /\
  (~leq (read (next x i)) (read x) -> total + 1 <= total + price i).
Proof.
  split; [apply grows|]. split; [lia|]. intro H. specialize (paid x i H). lia.
Qed.

Variable up : X -> bool.
Definition pays (c : I -> nat) :=
  forall x i, up x = false -> up (next x i) = true -> 1 <= c i.

Theorem clock_pays : pays (fun _ => 1).
Proof. unfold pays; auto. Qed.

Theorem repeat_cost : pays price ->
  forall x i, up x = false -> up (next x i) = true ->
  2 <= cost X I next (fun _ => price) x [i;i] /\
  cost X I next (mark X I next up) x [i;i] = 1.
Proof.
  intros H x i A B. specialize (H x i A B).
  cbn [cost]. unfold mark. rewrite A,B. split; [lia|reflexivity].
Qed.
End Prices.
