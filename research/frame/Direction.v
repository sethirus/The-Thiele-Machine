(* Chapter 23. Keep the equality test for a mathematical state separate
   from any claim that the test can be programmed. *)
From Coq Require Import List Bool Arith Lia.
From Kernel Require Import AxCore AxThiele.
Require Import ch23_what_a_run_computes.

Section Projection.
Variables S I : Type.
Variable step : S -> I -> S.
Definition bare := mk_axsys bool two_pre S I step (fun _ => 0) (fun _ => false).
Variable choose : forall P : Prop, {P}+{~P}.
Definition at_goal (s t:S) := if choose (s=t) then true else false.
Lemma exact_test s t : at_goal s t = true <-> s=t.
Proof. unfold at_goal. destruct (choose (s=t)); intuition discriminate. Qed.

Definition lift := history_lift bool two_pre bare at_goal.
Definition arrives := lift_reachable bool two_pre bare at_goal.
Theorem blindfold (s:S) (w:list I) (x:S) :
  ax_run (X:=bare) w s = x -> s <> x ->
  ax_thiele (lift x) (fun p => snd p = false) /\
  (forall u y b, fst (ax_run (X:=lift x) u (y,b)) = ax_run (X:=bare) u y) /\
  (forall i, ax_cost bool two_pre (lift x) i = 1 /\ ax_cost bool two_pre bare i = 0) /\
  arrives x (x,false) /\ arrives x (x,true) /\
  ~ (exists f:S -> bool, forall p, arrives x p -> f (fst p) = snd p).
Proof.
  intros L D. split.
  - exact (history_lift_is_thiele bool two_pre bare at_goal exact_test x s w L D).
  - split; [exact (history_lift_shadow bool two_pre bare at_goal x)|].
    split; [intro; split; reflexivity|].
    exact (shadow_hides_history_reachable bool two_pre bare at_goal exact_test x s w L D).
Qed.
End Projection.

(* A negative guarantee has an operational witness in classical logic. *)
Theorem later_disagreement (em : forall P:Prop, P \/ ~P)
    (X:Type) (f:X->X) (Q:X->Prop) (s:X) :
  (~exists t, kept (one f) Q (iter f t s)) ->
  forall t, exists n, t < n /\ ~ (Q (iter f n s) <-> Q (iter f t s)).
Proof.
  intros never t. destruct (em (exists n, t < n /\
    ~ (Q (iter f n s) <-> Q (iter f t s)))) as [E|D]; [exact E|].
  exfalso. apply never. apply (proj1 (a_late_look_can_rely_on_it_exactly_when_it_is_kept X f Q s)).
  exists t. intros n le. destruct (Nat.eq_dec t n); [subst; tauto|].
  destruct (em (Q (iter f n s) <-> Q (iter f t s))); [assumption|].
  exfalso. apply D. exists n. split; [lia|assumption].
Qed.

Theorem joint_return (X Y M:Type) (step:M -> X*Y -> X*Y)
    (s t:X*Y) (read:Y->Prop) :
  reach step s t -> ~read (snd s) ->
  (forall u, reach step t u -> read (snd u)) ->
  unsettled step (fun p => read (snd p)) s /\
  kept step (fun p => read (snd p)) t /\ ~reach step t s.
Proof.
  intros H N R. pose proof (R _ (here step t)) as T.
  split; [exists t; tauto|]. split; [intros y Y'; specialize (R y Y'); tauto|auto].
Qed.

Theorem infinite_counter :
  (forall i j, S i = S j -> i=j) /\
  (forall n, ~reach (fun (_:unit) => S) (S n) n).
Proof.
  split; [intros; lia|].
  assert (A:forall a b, reach (fun (_:unit) => S) a b -> a<=b).
  { intros a b E. induction E; simpl in *; lia. }
  intros n E. specialize (A _ _ E). lia.
Qed.

(* De Bruijn indices count binders from zero. Raise the free indices when
   putting an arbitrary, possibly open, term under an unused binder. *)
Module Beta.
Inductive term := var (i:nat) | lam (body:term) | app (head arg:term).
Fixpoint raise d t :=
  match t with
  | var i => var (if i <? d then i else S i)
  | lam b => lam (raise (S d) b)
  | app f a => app (raise d f) (raise d a)
  end.
Fixpoint plug d v t :=
  match t with
  | var i => if i <? d then var i else if i =? d then v else var (pred i)
  | lam b => lam (plug (S d) (raise 0 v) b)
  | app f a => app (plug d v f) (plug d v a)
  end.
Inductive contracts : term -> term -> Prop :=
| beta : forall b v, contracts (app (lam b) v) (plug 0 v b).
Lemma unused t d v : plug d v (raise d t) = t.
Proof.
  revert d v. induction t; intros d v; cbn [raise plug].
  - destruct (Nat.ltb_spec i d).
    + rewrite (proj2 (Nat.ltb_lt i d)) by lia. reflexivity.
    + rewrite (proj2 (Nat.ltb_ge (S i) d)) by lia.
      rewrite (proj2 (Nat.eqb_neq (S i) d)) by lia. reflexivity.
  - rewrite IHt. reflexivity.
  - rewrite IHt1,IHt2. reflexivity.
Qed.
Theorem collision t : exists a b, a<>b /\ contracts a t /\ contracts b t.
Proof.
  exists (app (lam (var 0)) t), (app (lam (raise 0 t)) (lam t)).
  assert (D: forall x, x<>lam x).
  { induction x; intro E; try discriminate. inversion E. contradiction. }
  split; [intro E; injection E; intros; apply (D t); assumption|]. split.
  - exact (beta (var 0) t).
  - pose proof (beta (raise 0 t) (lam t)) as B. rewrite unused in B. exact B.
Qed.
End Beta.

Module Listing.
(* A finite batch at each stage, allowing empty stages and repetitions.
   A stopped machine leaves the stage index and the answer unchanged. *)
Section Search.
Variable batch : nat -> list nat.
Definition initial (x:nat) := (x,(0,false)).
Definition step (s:nat*(nat*bool)) :=
  let '(x,(t,b)) := s in
  if b then s else (x,(S t,existsb (Nat.eqb x) (batch t))).
Definition yes x n := snd (snd (Nat.iter n step (initial x))).
Theorem persistent x n : yes x n = true -> yes x (S n) = true.
Proof.
  unfold yes. rewrite Nat.iter_succ. destruct (Nat.iter n step (initial x)) as [a [t []]]; [intros; reflexivity|discriminate].
Qed.
Lemma inspected x n :
  (Nat.iter n step (initial x) = (x,(n,false)) /\ (forall i, i<n -> ~In x (batch i))) \/
  (yes x n = true /\ exists i, i<n /\ In x (batch i)).
Proof.
  induction n as [|n [[E B]|[Y [i [L I]]]]].
  - left. split; [reflexivity|intros; lia].
  - unfold yes. rewrite Nat.iter_succ. rewrite E. cbn [step].
    destruct (existsb (Nat.eqb x) (batch n)) eqn:T.
    + right. split; [reflexivity|]. apply existsb_exists in T as [z [A D]].
      apply Nat.eqb_eq in D. subst. exists n; auto.
    + left. split; [reflexivity|]. intros i L. destruct (Nat.eq_dec i n) as [->|D].
      * intro A. assert (existsb (Nat.eqb x) (batch n)=true).
        { apply existsb_exists. exists x. split; [auto|apply Nat.eqb_refl]. } congruence.
      * apply B. lia.
  - right. split; [apply persistent; auto|exists i; split; [lia|auto]].
Qed.
Theorem from_list x : (exists n, yes x n=true) <-> exists i, In x (batch i).
Proof.
  split.
  - intros [n H]. destruct (inspected x n) as [[E _]|[_ [i [_ B]]]].
    + unfold yes in H. rewrite E in H. discriminate.
    + eauto.
  - intros [i H]. exists (S i). destruct (inspected x (S i)) as [[_ B]|[Y _]]; auto.
    exfalso. apply (B i); auto.
Qed.

(* Run x on its own index. For a programmable listing the search
   'wait for my input to occur' has an index e. Specialize it to e. *)
Theorem no_complement (halts:nat -> Prop) :
  (exists e, halts e <-> exists i, In e (batch i)) ->
  ~ (forall x, (exists i, In x (batch i)) <-> ~halts x).
Proof. intros [e E] H. specialize (H e). tauto. Qed.
End Search.
End Listing.

Section Running.
Variable stop : nat -> bool.
Hypothesis fixed : forall t, stop t = true -> stop (S t) = true.
Definition display t := match t with 0 => false | S n => negb (stop n) end.
Theorem eventual : (exists k, forall t, k<=t -> display t=true) <->
    ~ exists t, stop t=true.
Proof.
  split.
  - intros [k H] [n N].
    assert (M : stop (n+k)=true) by (clear H; induction k; rewrite ?Nat.add_0_r, ?Nat.add_succ_r; auto).
    specialize (H (S (n+k)) ltac:(lia)). cbn [display] in H. rewrite M in H. discriminate.
  - intro N. exists 1. intros [|t] H; [lia|]. cbn [display].
    destruct (stop t) eqn:E; [exfalso; eauto|reflexivity].
Qed.
End Running.
