(** Chapter 14. An event can depend on the instruction as well as the
    base state. No finiteness or unique initial state is required. *)
From Coq Require Import List Bool Lia.
Import ListNotations.
Set Implicit Arguments.

Section Moves.
Context {B I : Type} (step : B -> I -> B) (start stop : B -> Prop).

Fixpoint run {X} (act : X -> I -> X) (x : X) (w : list I) : X :=
  match w with [] => x | i::t => run act (act x i) t end.

Fixpoint seen (h : B -> I -> bool) (b : B) (w : list I) : bool :=
  match w with [] => false | i::t => h b i || seen h (step b i) t end.

Definition reached (h : B -> I -> bool) :=
  exists b w i, start b /\ h (run step b w) i = true.

Section Box.
Context {X : Type} (act : X -> I -> X) (init halt : X -> Prop)
        (p : X -> B) (r : X -> bool) (t : X -> nat).
Definition faithful :=
  (forall x i, p (act x i) = step (p x) i) /\
  (forall b, start b <-> exists x, init x /\ p x = b) /\
  (forall x, halt x <-> stop (p x)).
Definition driven (f : B -> I -> bool -> bool) :=
  forall x i, r (act x i) = f (p x) i (r x).
Definition keeps := forall x i, r x = true -> r (act x i) = true.
Definition turns := exists x w i, init x /\ r (run act x w) = false /\
  r (act (run act x w) i) = true.
Definition five :=
  (exists f, driven f) /\ (forall x i, t x <= t (act x i)) /\
  (forall x i, r x = false -> r (act x i) = true -> 1 <= t (act x i) - t x) /\
  keeps /\ turns.

Variable f : B -> I -> bool -> bool.
Definition event b i := f b i false.

Theorem factor : driven f -> keeps -> forall x i,
  r (act x i) = r x || event (p x) i.
Proof.
  intros D K x i. destruct (r x) eqn:E.
  - exact (K x i E).
  - rewrite D, E. reflexivity.
Qed.

Theorem whole_run : faithful -> driven f -> keeps -> forall w x,
  p (run act x w) = run step (p x) w /\
  r (run act x w) = r x || seen event (p x) w.
Proof.
  intros [P _] D K w. induction w as [|i w IH]; intro x; simpl.
  - rewrite orb_false_r. auto.
  - specialize (IH (act x i)). rewrite P, (factor D K), <- orb_assoc in IH. exact IH.
Qed.

Theorem clean : faithful -> driven f -> keeps -> forall w x, r x = false ->
  (r (run act x w) = true <-> seen event (p x) w = true).
Proof.
  intros H D K w x e. rewrite (proj2 (whole_run H D K w x)), e. reflexivity.
Qed.

Theorem must_reach : faithful -> driven f -> keeps -> turns -> reached event.
Proof.
  intros H D K [x [w [i [A [R S]]]]].
  exists (p x), w, i. split.
  - apply (proj1 (proj2 H)). exists x. auto.
  - rewrite (factor D K), R, (proj1 (whole_run H D K w x)) in S. exact S.
Qed.
End Box.

Definition cup (h : B -> I -> bool) (x : B * bool * nat) (i : I) :=
  let '(b,r,t) := x in
  (step b i, r || h b i, t + if negb r && h b i then 1 else 0).
Definition fresh (x : B * bool * nat) := start (fst (fst x)) /\ snd (fst x) = false /\ snd x = 0.

Theorem cup_box (h : B -> I -> bool) : reached h ->
  faithful (cup h) fresh (fun x => stop (fst (fst x))) (fun x => fst (fst x)) /\
  five (cup h) fresh (fun x => fst (fst x)) (fun x => snd (fst x)) snd.
Proof.
  intros [b [w [i [A E]]]]. split.
  - split; [intros [[? ?] ?] ?;reflexivity|]. split; [|firstorder].
    intro a. split.
    + intro H. exists (a,false,0). repeat split; auto.
    + intros [x [[H _] <-]]. exact H.
  - split; [exists (fun b i r => r || h b i); intros [[? ?] ?] ?;reflexivity|].
    split; [intros [[? ?] ?] ?;simpl;lia|].
    split.
    { intros [[a []] n] j; simpl; destruct (h a j);simpl;intros;try discriminate;lia. }
    split.
    + intros [[a []] n] j; simpl; congruence.
    + assert (L : forall u a n j, h (run step a u) j = true ->
         exists v k, snd (fst (run (cup h) (a,false,n) v)) = false /\
           snd (fst (cup h (run (cup h) (a,false,n) v) k)) = true).
      { induction u as [|k u IH]; intros a n j H.
        - exists [], j. auto.
        - destruct (h a k) eqn:P.
          + exists [], k. auto.
          + destruct (IH (step a k) (n+0) j H) as [v [l V]].
            exists (k::v), l. simpl. rewrite P. exact V. }
      destruct (L w b 0 i E) as [v [k V]]. exists (b,false,0), v, k.
      split; [repeat split;auto|exact V].
Qed.

Theorem start_matters (b : B) : let h := fun (_ : B) (_ : I) => false in
  snd (fst (run (cup h) (b,true,0) [])) = true /\ seen h b [] = false.
Proof. auto. Qed.

Theorem choose_event (h k : B -> I -> bool) (b : B) (i : I) :
  h b i = true -> k b i = false ->
  snd (fst (cup h (b,false,0) i)) = true /\ snd (fst (cup k (b,false,0) i)) = false.
Proof. auto. Qed.

End Moves.

Section Extra.
Context {B I X : Type} (step : B -> I -> B) (start stop : B -> Prop)
        (act : X -> I -> X) (init halt : X -> Prop)
        (p : X -> B) (r : X -> bool) (t : X -> nat).

Definition more (z : X * nat) (i : I) :=
  (act (fst z) i, snd z + (t (act (fst z) i) - t (fst z)) + 1).
Definition begin_more (z : X * nat) := init (fst z) /\ snd z = 0.

Lemma forget_more : forall w z, fst (run more z w) = run act (fst z) w.
Proof. induction w; intros; simpl; auto. Qed.

Theorem surcharge :
  faithful step start stop act init halt p -> five act init p r t ->
  faithful step start stop more begin_more (fun z => halt (fst z)) (fun z => p (fst z)) /\
  five more begin_more (fun z => p (fst z)) (fun z => r (fst z)) snd /\
  (forall z i, snd (more z i) - snd z = t (act (fst z) i) - t (fst z) + 1).
Proof.
  intros [P [A H]] [[f F] [_ [_ [K [x [w [i [J [D U]]]]]]]]].
  split.
  - split; [intros; apply P|]. split; [|intros;apply H].
    intro b. rewrite A. split.
    + intros [y [a e]]. exists (y,0). repeat split;auto.
    + intros [z [[a _] e]]. exists (fst z). auto.
  - split; [|intros;simpl;lia].
    split; [exists f;intros z j;apply F|].
    split; [intros;simpl;lia|]. split; [intros;simpl;lia|].
    split; [intros z j;apply K|].
    exists (x,0),w,i. split; [split;auto|].
    change (r (fst (run more (x,0) w)) = false /\ r (act (fst (run more (x,0) w)) i) = true).
    rewrite forget_more. auto.
Qed.
End Extra.

Section Die.
Definition roll (_ : unit) (_ : nat) := tt.
Definition hit (face : nat) (_ : unit) (i : nat) := Nat.eqb face i.

Theorem die_reachable : forall face, reached roll (fun _ => True) (hit face).
Proof.
  intro face. exists tt, [], face. split; [exact I|].
  unfold hit. apply PeanoNat.Nat.eqb_refl.
Qed.

Theorem die_after_one : forall w,
  seen roll (hit 1) tt (1::w) = true /\
  seen roll (hit 6) tt (1::w) = seen roll (hit 6) tt w.
Proof. auto. Qed.
End Die.

From Kernel Require Import ProbabilisticRecordCore ProbabilisticRecord.

Theorem random_boxes :
  forall (k : weighted_kernel),
  (k = fair_branch_kernel \/ k = biased_branch_kernel) ->
  ~ exists f : bool -> bool, forall b w b', In (w,b') (k b) -> f b = b'.
Proof.
  intros k E [f H]. destruct E; subst k;
  pose proof (H false 1 false (or_introl eq_refl)) as A.
  - pose proof (H false 1 true (or_intror (or_introl eq_refl))). congruence.
  - pose proof (H false 2 true (or_intror (or_introl eq_refl))). congruence.
Qed.

Definition mass (k : weighted_kernel) (b : bool) :=
  fold_right (fun a n => if Bool.eqb (snd a) b then fst a + n else n) 0 (k false).

Theorem chances :
  let odds := fun k => (mass k true, mass k true + mass k false) in
  odds fair_branch_kernel = (1,2) /\ odds biased_branch_kernel = (2,3) /\
  fst (odds fair_branch_kernel)*snd (odds biased_branch_kernel) <>
  fst (odds biased_branch_kernel)*snd (odds fair_branch_kernel).
Proof. repeat split; discriminate. Qed.

Definition tick (x : nat*nat*bool) (_ : unit) :=
  let '(n,k,r) := x in (S n, S k, r || Nat.eqb k 5).
Definition face (x : nat*nat*bool) := fst (fst x).
Definition lamp (x : nat*nat*bool) := snd x.

Theorem hidden_clock :
  keeps tick lamp /\ ~ exists f, driven tick face lamp f.
Proof.
  split.
  - intros [[n k] []] []; simpl; congruence.
  - intros [f F]. pose proof (F (0,5,false) tt) as A.
    pose proof (F (0,0,false) tt) as B. cbv in A,B. congruence.
Qed.

Theorem in_step : forall w, let x := run tick (0,0,false) w in
  face x = snd (fst x) /\ lamp (tick x tt) = lamp x || Nat.eqb (face x) 5.
Proof.
  assert (H : forall w n r, let x := run tick (n,n,r) w in face x = snd (fst x)).
  { induction w as [|[] w IH]; intros; [reflexivity|simpl; apply IH]. }
  intro w. specialize (H w 0 false). destruct (run tick (0,0,false) w) as [[n k] r].
  cbv in H. subst k. auto.
Qed.

Section Strip.
Context {B : Type} (f : B -> B) (h : B -> bool).
Definition store (x : B * bool * list bool) (_ : unit) :=
  let '(b,r,w) := x in (f b, r || h b, r::w).

Theorem no_merge : (forall a b, f a = f b -> a = b) ->
    forall x y, store x tt = store y tt -> x = y.
Proof.
  intros F [[b r] w] [[c s] v] E. simpl in E. injection E as A _ R W.
  rewrite (F _ _ A), R, W. reflexivity.
Qed.

Theorem grows : forall u x, length (snd (run store x u)) = length (snd x) + length u.
Proof.
  induction u as [|[] u IH]; intros [[b r] w];simpl; [lia|].
  rewrite IH. simpl. lia.
Qed.

Theorem no_return : forall x u, u <> [] -> run store x u <> x.
Proof.
  intros x u A E. pose proof (grows u x) as L. rewrite E in L.
  destruct u; [contradiction|simpl in L;lia].
Qed.
End Strip.

From Kernel Require Import UniversalCertificationCost.
(* The strip appends the old bit on each press. With one unit charged
   per press, growth of its history equals the whole bill. *)
Section ChargedStrip.
Variable B : Type.
Variable f : B -> B.
Variable h : B -> bool.
Definition history_meter : CertificationSystem.
Proof.
  refine (mk_cert_system (B*bool*list bool) unit (store f h)
    (fun _ => 1) (fun s => snd (fst s)) _). auto.
Defined.
Theorem history_bill u x :
  length (snd (cs_run history_meter u x)) =
  length (snd x) + cs_total_cost history_meter u.
Proof.
  revert x. induction u as [|[] u IH]; intros [[b r] w]; simpl; [lia|].
  rewrite IH. simpl. lia.
Qed.
End ChargedStrip.
