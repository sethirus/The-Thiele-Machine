(* SCOPE NOTE: standalone proof scope. Chapter 23 uses outer length on
   the line. The only length primitive here is the cost of an interval.
   No finiteness, measurability or additivity premise on the target. *)
From Coq Require Import Reals List Lra Lia.
Require Import ch23_even_spread.
Import ListNotations.
Open Scope R_scope.

Definition segment := (R*R)%type.
Definition inside (s:segment) x := fst s <= x < snd s.
Definition price (s:segment) := Rmax 0 (snd s - fst s).
Definition sheet := nat -> list segment.
Definition covers (c:sheet) (A:R -> Prop) :=
  forall x, A x -> exists n s, In s (c n) /\ inside s x.
Fixpoint sum (l:list segment) := match l with
 | [] => 0 | s::t => price s + sum t end.
Fixpoint bill (c:sheet) n := match n with
 | O => 0 | S m => bill c m + sum (c m) end.
Definition fits c b := forall n, bill c n <= b.
Definition lower A b := forall c a, covers c A -> fits c a -> b <= a.

Lemma increases c i j : (i<=j)%nat -> bill c i <= bill c j.
Proof.
  induction 1; [lra|]. simpl.
  assert (forall l, 0 <= sum l).
  { induction l; simpl; [lra|]. unfold price at 1. pose proof (Rmax_l 0 (snd a - fst a)). lra. }
  specialize (H0 (c m)). lra.
Qed.

Definition edit (f:segment -> list segment) (c:sheet) : sheet :=
  fun n => flat_map f (c n).
Lemma transport A B c f :
  covers c A ->
  (forall y, B y -> exists x, A x /\ forall s, inside s x ->
    exists t, In t (f s) /\ inside t y) ->
  covers (edit f c) B.
Proof.
  intros C M y Y. destruct (M y Y) as [x [X F]].
  destruct (C x X) as [n [s [N I]]]. destruct (F s I) as [t [T U]].
  exists n,t. split; [apply in_flat_map; eauto|assumption].
Qed.
Lemma append l r : sum (l++r) = sum l + sum r.
Proof. induction l; simpl; lra. Qed.
Lemma scale f c k :
  (forall s, sum (f s) = k * price s) ->
  forall n, bill (edit f c) n = k * bill c n.
Proof.
  intros H. assert (forall l, sum (flat_map f l) = k * sum l).
  { induction l; simpl; [lra|]. rewrite append,H,IHl. ring. }
  induction n; simpl; [lra|]. rewrite IHn. unfold edit. rewrite H0. ring.
Qed.

Definition down (s:segment) := [(fst s/2,snd s/2)].
Definition up (s:segment) := [(2*fst s,2*snd s)].
Definition half (A:R -> Prop) := fun x:R => A (2*x).
Theorem halve_cost (A:R -> Prop) b : lower (half A) (b/2) <-> lower A b.
Proof.
  split; intros H c a C F.
  - assert (D : covers (edit down c) (half A)).
    { eapply transport; [exact C|]. intros y Y. exists (2*y). split; [exact Y|].
      intros [l r] I. exists (l/2,r/2). unfold inside,down in *. simpl in *. intuition lra. }
    assert (E : fits (edit down c) (a/2)).
    { intro n. rewrite (scale down c (1/2)); [specialize (F n); lra|].
      intros [l r]. unfold down. simpl. unfold price,Rmax. simpl. repeat destruct Rle_dec; lra. }
    specialize (H _ _ D E). lra.
  - assert (D : covers (edit up c) A).
    { eapply transport; [exact C|]. intros y Y. exists (y/2). split.
      - unfold half. replace (2*(y/2)) with y by lra. exact Y.
      - intros [l r] I. exists (2*l,2*r). unfold inside,up in *. simpl in *. intuition lra. }
    assert (E : fits (edit up c) (2*a)).
    { intro n. rewrite (scale up c 2); [specialize (F n); lra|].
      intros [l r]. unfold up. simpl. unfold price,Rmax. simpl. repeat destruct Rle_dec; lra. }
    specialize (H _ _ D E). lra.
Qed.

Definition pull (A:R -> Prop) x := 0<=x<1 /\ A (dbl x).
Definition copies (s:segment) :=
  [(fst s/2,snd s/2); ((fst s+1)/2,(snd s+1)/2)].
Definition left_half (s:segment) := [(2*fst s,Rmin (2*snd s) 1)].
Definition right_half (s:segment) := [(Rmax 0 (2*fst s-1),2*snd s-1)].

Lemma split_cost s : sum (left_half s) + sum (right_half s) = 2*price s.
Proof.
  destruct s as [l r]. unfold left_half,right_half. simpl. unfold price. simpl.
  unfold Rmax,Rmin. repeat destruct Rle_dec; lra.
Qed.
Lemma split_bill c n :
  bill (edit left_half c) n + bill (edit right_half c) n = 2*bill c n.
Proof.
  assert (forall l, sum (flat_map left_half l)+sum (flat_map right_half l) = 2*sum l).
  { induction l; cbn [flat_map sum]; [lra|].
    rewrite !append. pose proof (split_cost a). lra. }
  induction n; cbn [bill]; [lra|]. specialize (H (c n)).
  change (sum (edit left_half c n) + sum (edit right_half c n) = 2*sum (c n)) in H. lra.
Qed.
Lemma split_budget c a i j : fits c a ->
  bill (edit left_half c) i + bill (edit right_half c) j <= 2*a.
Proof.
  intro F. pose proof (increases (edit left_half c) i (Nat.max i j) (Nat.le_max_l _ _)).
  pose proof (increases (edit right_half c) j (Nat.max i j) (Nat.le_max_r _ _)).
  specialize (F (Nat.max i j)). pose proof (split_bill c (Nat.max i j)). lra.
Qed.
Theorem double_cost (A:R -> Prop) b :
  (forall x, A x -> 0<=x<1) -> (lower (pull A) b <-> lower A b).
Proof.
  intro U. split; intros H c a C F.
  - apply (H (edit copies c) a).
    + eapply transport; [exact C|]. intros y [Y B]. exists (dbl y). split; [exact B|].
      intros [l r] I. unfold copies,inside in *. simpl in *.
      unfold dbl in I. destruct Rlt_dec.
      * exists (l/2,r/2). simpl. intuition lra.
      * exists ((l+1)/2,(r+1)/2). simpl. intuition lra.
    + intro n. rewrite (scale copies c 1); [specialize (F n); lra|].
      intros [l r]. unfold copies. simpl. unfold price. simpl.
      unfold Rmax. repeat destruct Rle_dec; lra.
  - assert (L : covers (edit left_half c) A).
    { eapply transport; [exact C|]. intros y Y. specialize (U y Y).
      exists (y/2). split.
      - unfold pull,dbl. destruct Rlt_dec; [|lra]. split; [lra|].
        replace (2*(y/2)) with y by lra. assumption.
      - intros [l r] I. exists (2*l,Rmin (2*r) 1).
        unfold inside,left_half in *. simpl in *. unfold Rmin. destruct Rle_dec; intuition lra. }
    assert (R : covers (edit right_half c) A).
    { eapply transport; [exact C|]. intros y Y. specialize (U y Y).
      exists ((y+1)/2). split.
      - unfold pull,dbl. destruct Rlt_dec; [lra|]. split; [lra|].
        replace (2*((y+1)/2)-1) with y by lra. assumption.
      - intros [l r] I. exists (Rmax 0 (2*l-1),2*r-1).
        unfold inside,right_half in *. simpl in *. unfold Rmax. destruct Rle_dec; intuition lra. }
    assert (B : fits (edit left_half c) (2*a-b)).
    { intro i. assert (D : fits (edit right_half c) (2*a-bill (edit left_half c) i)).
      { intro j. pose proof (split_budget c a i j F). lra. }
      specialize (H _ _ R D). lra. }
    specialize (H _ _ L B). lra.
Qed.
Theorem exactly_two x y : 0<=x<1 -> 0<=y<1 ->
   (dbl x = y <-> x = y/2 \/ x=(y+1)/2).
Proof.
  intros X Y. unfold dbl. destruct Rlt_dec; intuition lra.
Qed.

(* Add one interval of length epsilon to the first handful. *)
Definition add_zero (c:sheet) (e:R) : sheet :=
  fun n => match n with O => (0,e)::c O | S _ => c n end.
Lemma extra c e n : 0<e -> bill (add_zero c e) n <= bill c n+e.
Proof.
  intro E. induction n as [|[|n]]; cbn [bill add_zero sum]; try lra.
  - unfold price,Rmax. simpl. destruct Rle_dec; lra.
  - change (bill (add_zero c e) (S n)+sum (c (S n)) <=
            bill c (S n)+sum (c (S n))+e). lra.
Qed.
Lemma ignore_zero (A B:R -> Prop) b :
  (forall x, x<>0 -> A x -> B x) -> lower A b -> lower B b.
Proof.
  intros transfer H c a C F. destruct (Rle_dec b a) as [BA|BA]; [assumption|].
  set (e:=(b-a)/2). assert (E:0<e) by (unfold e; lra).
  assert (D:covers (add_zero c e) A).
  { intros x X. destruct (Req_EM_T x 0) as [->|N].
    - exists O,(0,e). unfold inside. simpl. intuition lra.
    - destruct (C x (transfer x N X)) as [n [s [P Q]]].
      exists n,s. split; [destruct n; simpl; auto|exact Q]. }
  assert (G:fits (add_zero c e) (a+e)).
  { intro n. pose proof (extra c e n E). specialize (F n). lra. }
  specialize (H _ _ D G). unfold e in H. lra.
Qed.
Theorem one_point (A:R->Prop) b :
  lower (fun x => A (merge_at_zero x)) b <-> lower A b.
Proof.
  split; apply ignore_zero; intros x N; unfold merge_at_zero;
    destruct Req_EM_T; auto; contradiction.
Qed.
Print Assumptions halve_cost.
Print Assumptions double_cost.
Print Assumptions exactly_two.
Print Assumptions one_point.
