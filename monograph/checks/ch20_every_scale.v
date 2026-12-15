(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   machine, prices and conditions as hypotheses and uses only the Coq standard library and two lemmas from minimal/, so it
   does not import the foundation chain. *)
(* Chapter twenty, every scale pays the same way, in its finite case: if the fine step merges nothing
   on finitely many fine states, and a coarse description follows it exactly, the coarse rule merges
   nothing either. So a coarse merge forces a fine merge (or, on fenced states, a step out of the fence,
   or endlessly many fine states). The second proof handles arbitrary fences.
   Built on Minimal.Recurrence.returns_to_start: a one-to-one step on finitely many states brings
   every run back to its start. *)
From Coq Require Import List Arith Lia.
Require Import Minimal.StepLaw Minimal.Recurrence.
Import ListNotations.

Section EveryScale.
  Variables X C : Type.
  Hypothesis eq_dec : forall a b : X, {a = b} + {a <> b}.
  Variable F : X -> X.
  Hypothesis inj : forall a b, F a = F b -> a = b.
  Variable all : list X.
  Hypothesis all_in : forall x, In x all.
  Variable pi : X -> C.                         (* the fence each fine state sits in *)
  Variable f : C -> C.                          (* the coarse rule *)
  Hypothesis follows : forall x, pi (F x) = f (pi x).

  Fixpoint iterc (n : nat) (s : C) : C := match n with 0 => s | S k => f (iterc k s) end.

  Lemma iterc_shift : forall n s, iterc (S n) s = iterc n (f s).
  Proof. induction n; intro s; simpl; [reflexivity | rewrite <- IHn; reflexivity]. Qed.

  Lemma pi_run : forall n x, pi (StepLaw.run X F x n) = iterc n (pi x).
  Proof. induction n; intro x; simpl; [reflexivity | rewrite follows, IHn; reflexivity]. Qed.

  Lemma run_plus : forall x m n, StepLaw.run X F x (m + n) = StepLaw.run X F (StepLaw.run X F x n) m.
  Proof. intros x m n. induction m; simpl; [reflexivity | rewrite IHm; reflexivity]. Qed.

  Lemma run_multiple : forall x p k, StepLaw.run X F x p = x -> StepLaw.run X F x (k * p) = x.
  Proof.
    intros x p k Hp. induction k as [|k IHk]; [reflexivity|].
    replace (S k * p) with (p + k * p) by lia.
    rewrite run_plus, IHk. exact Hp.
  Qed.

  Theorem coarse_merges_nothing : forall a b, f (pi a) = f (pi b) -> pi a = pi b.
  Proof.
    intros a b E.
    destruct (returns_to_start X eq_dec F inj all all_in a) as [pa [Ha Ra]].
    destruct (returns_to_start X eq_dec F inj all all_in b) as [pb [Hb Rb]].
    set (n := pb * pa).
    assert (An : StepLaw.run X F a n = a) by (apply run_multiple; exact Ra).
    assert (Bn : StepLaw.run X F b n = b).
    { unfold n. rewrite Nat.mul_comm. apply run_multiple; exact Rb. }
    assert (Pos : 0 < n) by (unfold n; nia).
    destruct n as [|m] eqn:En; [lia|].
    rewrite <- An, <- Bn, !pi_run, !iterc_shift, E. reflexivity.
  Qed.
End EveryScale.

(* The fence can be infinite. Only the two chosen runs need to return. *)
From Coq Require Classical_Prop.
Section Fence.
  Context {X C : Type} (F : X -> X) (inside : X -> Prop)
          (pi : X -> C) (g : C -> C).
  Local Notation road := (StepLaw.run X F).
  Hypothesis follows_inside : forall x, inside x -> inside (F x) -> pi (F x) = g (pi x).
  Section Closed.
    Hypothesis stays : forall x, inside x -> inside (F x).
    Hypothesis separate : forall x y, inside x -> inside y -> F x = F y -> x = y.

    Lemma fenced_run x (hx : inside x) n :
        inside (road x n) /\ pi (road x n) = iterc C g n (pi x).
    Proof.
      induction n as [|n [h e]]; simpl; [auto|].
      split; [auto|]. rewrite follows_inside, e; auto.
    Qed.

    Lemma cancel_prefix n x y (hx : inside x) (hy : inside y) :
        road x n = road y n -> x = y.
    Proof.
      induction n; simpl; [auto|]. intro h. apply IHn.
      apply separate; [apply (fenced_run _ hx)|apply (fenced_run _ hy)|exact h].
    Qed.

    Lemma returns_or_fresh x (hx : inside x) :
        (exists p, 0 < p /\ road x p = x) \/
        (forall i j, i < j -> road x i <> road x j).
    Proof.
      destruct (Classical_Prop.classic (exists p, 0 < p /\ road x p = x)) as [yes|no]; [auto|].
      right. intros i j lt eq. apply no. exists (j-i). split; [lia|].
      apply (cancel_prefix i); [apply (fenced_run _ hx)|auto|].
      rewrite <- run_plus. replace (i+(j-i)) with j by lia. auto.
    Qed.
  End Closed.

  Theorem every_scale a b (ha : inside a) (hb : inside b)
      (apart : pi a <> pi b) (same : g (pi a) = g (pi b)) :
      (exists x y, inside x /\ inside y /\ x <> y /\ F x = F y) \/
      (exists x, inside x /\ ~ inside (F x)) \/
      (exists x, (x=a \/ x=b) /\ forall i j, i < j -> road x i <> road x j).
  Proof.
    apply Classical_Prop.NNPP. intro no.
    assert (stays : forall x, inside x -> inside (F x)).
    { intros x hx. apply Classical_Prop.NNPP. intro escape. apply no. right. left. now exists x. }
    assert (inj : forall x y, inside x -> inside y -> F x = F y -> x = y).
    { intros x y hx hy eq. apply Classical_Prop.NNPP. intro ne. apply no. left. now exists x,y. }
    destruct (returns_or_fresh stays inj a ha) as [[p [hp ep]]|fresh].
    2: { apply no. right. right. exists a. auto. }
    destruct (returns_or_fresh stays inj b hb) as [[q [hq eq]]|fresh].
    2: { apply no. right. right. exists b. auto. }
    pose proof (proj2 (fenced_run stays a ha (q*p))) as ea.
    pose proof (proj2 (fenced_run stays b hb (p*q))) as eb.
    rewrite (run_multiple X F a p q ep), Nat.mul_comm in ea.
    rewrite (run_multiple X F b q p eq) in eb.
    assert (0 < p*q) by nia. destruct (p*q) as [|n]; [lia|].
    rewrite iterc_shift, same in ea. rewrite iterc_shift in eb. congruence.
  Qed.
End Fence.
Print Assumptions every_scale.

(* Chapter twenty, the worst input, over exact rationals: if the K known inputs add to at least K times L,
   some input is at least L. With the average equal to the entropy produced on the even spread plus k ln K, and that
   at least zero by the second law (both assumed physics, named on the page), some input pays k ln K. *)
From Coq Require Import QArith Lqa ZArith.
Local Open Scope Q_scope.
Fixpoint qsum (l : list Q) : Q := match l with [] => 0 | x :: r => x + qsum r end.

Lemma below_all_sum_below : forall (l : list Q) (c : Q),
    l <> [] -> (forall x, In x l -> x < c) -> qsum l < c * inject_Z (Z.of_nat (length l)).
Proof.
  induction l as [|x r IH]; intros c Hne H; [congruence|].
  destruct r as [|y r'].
  - simpl. specialize (H x (or_introl eq_refl)). unfold inject_Z. simpl. lra.
  - assert (Hr : qsum (y :: r') < c * inject_Z (Z.of_nat (length (y :: r')))).
    { apply IH; [discriminate | intros z Hz; apply H; right; exact Hz]. }
    specialize (H x (or_introl eq_refl)).
    change (qsum (x :: y :: r')) with (x + qsum (y :: r')).
    replace (Z.of_nat (length (x :: y :: r'))) with (Z.of_nat (length (y :: r')) + 1)%Z
      by (simpl; lia).
    rewrite inject_Z_plus. unfold inject_Z at 2. lra.
Qed.

Theorem some_input_pays : forall (l : list Q) (L : Q),
    l <> [] -> L * inject_Z (Z.of_nat (length l)) <= qsum l -> exists x, In x l /\ L <= x.
Proof.
  intros l L Hne Hs.
  assert (D : forall x, {L <= x} + {x < L}) by (intro x; destruct (Qlt_le_dec x L); [right|left]; assumption).
  induction l as [|a r IH]; [congruence|].
  destruct (D a) as [Le | Lt]; [exists a; split; [left; reflexivity | exact Le]|].
  destruct (List.Exists_dec (fun x => L <= x) r (fun x => match D x with left p => left p | right q => right (Qlt_not_le _ _ q) end)) as [Ex | Nex].
  - apply Exists_exists in Ex as [x [Hx Lx]]. exists x. split; [right; exact Hx | exact Lx].
  - exfalso. assert (All : forall x, In x (a :: r) -> x < L).
    { intros x [<- | Hx]; [exact Lt|]. destruct (D x) as [Le|Lt']; [|exact Lt'].
      exfalso. apply Nex. apply Exists_exists. exists x. split; assumption. }
    pose proof (below_all_sum_below (a :: r) L Hne All). lra.
Qed.

Print Assumptions coarse_merges_nothing.
Print Assumptions some_input_pays.

(* The quantities need not be rational. Use the identity only on the
   uniform spread. The underlying device stays fixed across the list. *)
From Coq Require Import Reals Lra.
Local Open Scope R_scope.
Section Device.
  Context {X : Type} (sigma : X -> R).
  Fixpoint production (l : list X) : R :=
    match l with nil => 0 | x::r => sigma x + production r end.

  Lemma all_below l bound :
      (forall x, In x l -> sigma x < bound) ->
      production l <= INR (length l) * bound /\
      (l <> nil -> production l < INR (length l) * bound).
  Proof.
    induction l as [|x r ih]; intro h.
    - simpl. split; [lra|congruence].
    - destruct (ih (fun y hy => h y (or_intror hy))) as [le _].
      specialize (h x (or_introl eq_refl)).
      change (sigma x + production r <= INR (S (length r)) * bound /\
              (x::r <> nil -> sigma x + production r < INR (S (length r)) * bound)).
      rewrite S_INR. split; intros; lra.
  Qed.

  Theorem fixed_device l k T mixture
      (nonempty : l <> nil) (law : 0 <= mixture) (warm : 0 < T)
      (average : production l / INR (length l) = mixture + k * ln (INR (length l))) :
      exists x, In x l /\ k * ln (INR (length l)) <= sigma x /\
          k*T*ln (INR (length l)) <= T*sigma x.
  Proof.
    apply Classical_Prop.NNPP. intro none. set (b := k * ln (INR (length l))).
    assert (h : forall x, In x l -> sigma x < b).
    { intros x hx. destruct (Rlt_dec (sigma x) b) as [lt|ge]; [exact lt|].
      exfalso. apply none. exists x. unfold b in ge. split; [auto|].
      split; [lra|]. replace (k*T*ln (INR (length l))) with (T*(k*ln (INR (length l)))) by ring.
      apply Rmult_le_compat_l; lra. }
    pose proof (proj2 (all_below l b h) nonempty) as strict.
    assert (pos : 0 < INR (length l)).
    { apply lt_0_INR. destruct l; [congruence|simpl; lia]. }
    assert (production l / INR (length l) < b).
    { apply Rmult_lt_reg_r with (INR (length l)); [auto|].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r; [lra|lra]. }
    unfold b in *. lra.
  Qed.
End Device.
Print Assumptions fixed_device.
