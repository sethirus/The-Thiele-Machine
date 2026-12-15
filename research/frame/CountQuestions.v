(* The book uses ordinary sets. When a proof makes a Boolean test from
   arbitrary membership, the needed decision is an explicit argument. *)
From Coq Require Import Arith Lia List Bool.
Require ch12_count_the_rivals.
Import ListNotations.

Section Pile.
Variable X : Type.
Variable frame : (X -> X) -> Prop.
Definition orbit x y := exists f, frame f /\ f x = y.
Theorem orbits :
  frame (fun x => x) ->
  (forall f, frame f -> exists g, frame g /\ forall x, g (f x) = x) ->
  (forall f g, frame f -> frame g -> frame (fun x => g (f x))) ->
  (forall x, orbit x x) /\ (forall x y, orbit x y -> orbit y x) /\
  (forall x y z, orbit x y -> orbit y z -> orbit x z).
Proof.
  intros unit inv comp. split; [intro x; exists (fun x => x);auto|].
  split.
  - intros x y [f [F <-]]. destruct (inv _ F) as [g [G E]]. exists g; auto.
  - intros x y z [f [F <-]] [g [G <-]]. exists (fun x => g (f x)); auto.
Qed.

Variable B:Type.
Variable label:X -> B.
Variable leB:B -> B -> Prop.
Definition lift x y := leB (label x) (label y).
Theorem pullback :
  (forall i, leB i i) ->
  (forall i j k, leB i j -> leB j k -> leB i k) ->
  (forall i j, leB i j -> leB j i -> i=j) ->
  (forall x, lift x x) /\ (forall x y z, lift x y -> lift y z -> lift x z) /\
  (forall x y, lift x y /\ lift y x <-> label x = label y).
Proof.
  intros refl trans anti. unfold lift. split; [auto|]. split; [eauto|].
  intros x y. split; [intros [h k]; auto|intro E; rewrite E;auto].
Qed.
Theorem buckets :
  (forall x y, (x,label x) = (y,label y) -> x = y) /\
  (forall x, exists y, (x,label x) = (y,label y) /\ y=x) /\
  (forall x y, x<>y -> (label x=label y <-> exists b, label x=b /\ label y=b)).
Proof. split; [intros;congruence|]. split; [intro x;exists x;auto|].
  intros x y _. split; [intro e;exists (label y);auto | intros [b [e f]];congruence].
Qed.
Theorem identity : (forall x y:X, id x=id y -> x=y) /\
  (forall x:X, (fun _ : X => true) (id x) = true /\ id x = x).
Proof. split; intros; auto. Qed.

Definition divides (q:X->bool) := exists x y, q x <> q y.
Definition same (q:X->bool) x y := q x = q y.
Lemma parts q : divides q <-> (exists x, q x=false) /\ (exists y, q y=true).
Proof.
  split.
  - intros [x [y h]]. destruct (q x) eqn:E, (q y) eqn:F; try congruence; split; eauto.
  - intros [[x E] [y F]]. exists x,y;congruence.
Qed.
Theorem orientations q p (a:X) :
  (forall x y, same q x y <-> same p x y) <->
    (forall x, p x = q x) \/ (forall x, p x = negb (q x)).
Proof.
  unfold same. split.
  - intro h. destruct (Bool.bool_dec (p a) (q a)).
    + left. intro x. specialize (h a x). destruct (p a),(q a),(p x),(q x);intuition congruence.
    + right. intro x. specialize (h a x). destruct (p a),(q a),(p x),(q x);intuition congruence.
  - intros [h|h] x y; rewrite h,h; destruct (q x),(q y);simpl;intuition congruence.
Qed.
Theorem two_blocks (A C:X -> Prop) (test : forall x, {A x}+{~A x}) :
  (exists x,A x) -> (exists y,C y) -> (forall x, C x <-> ~A x) ->
  exists q:X->bool, divides q /\ (forall x, q x = true <-> A x) /\
    (forall x,q x = false <-> C x) /\ (forall x, q x <> negb (q x)).
Proof.
  intros [x a] [y b] cut. exists (fun z => if test z then true else false).
  split.
  - exists x,y. specialize (cut y). destruct (test x),(test y);intuition congruence.
  - split; [|split]; intros z; specialize (cut z); destruct (test z);simpl;intuition congruence.
Qed.

(* One position of a tuple must exist, and at least two possible values
   of the answer have to be distinct there. *)
Record name := Name {arity:nat; answers:Type;
  ask:(Fin.t arity -> X) -> answers}.
Definition tells (f:name) := exists (i:Fin.t (arity f)) u v,
  (forall j, j<>i -> u j = v j) /\ ask f u <> ask f v.
Theorem minimum l :
  (exists f, In f l /\ tells f) ->
  1 <= length l /\ exists f, In f l /\ 1 <= arity f /\
    exists a b:answers f, a<>b.
Proof.
  intros [f [E [i [u [v [_ d]]]]]]. split.
  - destruct l; simpl in *; [contradiction|lia].
  - exists f. split; [assumption|]. split.
    + destruct (Fin.to_nat i) as [n k]. lia.
    + exists (ask f u),(ask f v). exact d.
Qed.
Definition unary (q:X->bool) := Name 1 bool (fun u => q (u Fin.F1)).
Theorem smallest q : tells (unary q) <-> divides q.
Proof.
  split.
  - intros [i [u [v [_ d]]]]. exists (u Fin.F1),(v Fin.F1);exact d.
  - intros [x [y h]]. exists Fin.F1,(fun _ => x),(fun _ => y).
    split; [|exact h]. intros j ne. exfalso. apply ne.
    apply Fin.to_nat_inj. destruct (Fin.to_nat j) as [k K]. simpl in *. lia.
Qed.
Theorem available (x y:X) (diff:x<>y) (test:forall z,{z=x}+{z<>x}) :
  exists q, tells (unary q).
Proof.
  exists (fun z => if test z then true else false). apply smallest.
  exists x,y. destruct (test x),(test y); congruence.
Qed.

Variable obs:X -> B.
Definition seen (s:X->Prop) z := exists x, s x /\ obs x=z.
Theorem narrower (a b:X -> Prop) (sub:forall x,b x -> a x) :
  (forall z, seen b z -> seen a z) /\
  ((exists z, seen a z /\ ~seen b z) <->
    exists x,a x /\ ~b x /\ forall y,b y -> obs x<>obs y).
Proof.
  split; [intros z [x [h e]]; exists x; auto|]. split.
  - intros [z [[x [h e]] n]]. exists x. split; [exact h|]. split.
    + intro k. apply n. exists x;auto.
    + intros y k eq. apply n. exists y; split;congruence.
  - intros [x [h [_ n]]]. exists (obs x). split;[exists x;auto|].
    intros [y [k e]]. exact (n y k (eq_sym e)).
Qed.

Variable H:Type.
Variable h:X->H.
Definition safe {A K:Type} (g:X->A) (k:X->K) := forall x y, g x = g y -> k x = k y.
Theorem transfer :
  (forall (K:Type) (k:X -> K), safe label k -> safe h k) <-> safe h label.
Proof.
  split; [intro all;apply (all B label);unfold safe;auto|].
  unfold safe; auto.
Qed.
Theorem depends (same_blocks:forall x y,label x=label y <-> h x=h y) K (k:X->K) :
  safe label k <-> safe h k.
Proof. unfold safe; split; intros s x y E; apply s;apply same_blocks;assumption. Qed.
Theorem lose (dec:forall i j:B, {i=j}+{i<>j}) x y :
  h x=h y -> label x<>label y -> exists k:X->bool, safe label k /\ ~ safe h k.
Proof.
  intros e d. exists (fun z => if dec (label z) (label x) then true else false).
  split; [intros a b same_label;now rewrite same_label|].
  intro ok. specialize (ok x y e). cbn beta in ok. destruct (dec (label x) (label x)),(dec (label y) (label x)); congruence.
Qed.
End Pile.

(* The two picture counts ignore loops. *)
Theorem direction (X:Type) (vertices:list X) (edges:list (X*X)) :
  (exists x y, In x vertices /\ In y vertices /\ x<>y /\ In (x,y) edges) ->
  2 <= length vertices /\ 1 <= length edges.
Proof.
  intros [x [y [a [b [d e]]]]]. split.
  - destruct vertices as [|v [|w l]]; simpl in *; intuition (try congruence; try lia).
  - destruct edges; simpl in *; intuition lia.
Qed.
Theorem arrow_min :
  length [false;true]=2 /\ length [(false,true)]=1 /\ false<>true /\
  forall a b:bool, (a=false \/ b=true) <-> (a=b \/ In (a,b) [(false,true)]).
Proof. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. intros [] [];simpl;intuition congruence. Qed.

Theorem diagonal : forall p q:nat, 0 < p -> p*p = 2*(q*q) -> False.
Proof.
  assert (even : forall a b:nat, a*a = 2*b -> exists k,a=2*k).
  { intros a b eq. exists (a/2).
    pose proof (Nat.div_mod a 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound a 2 ltac:(lia)).
    assert (a mod 2 = 0 \/ a mod 2 = 1) by lia. destruct H1; [lia|].
    assert (a = 2*(a/2)+1) by lia. rewrite H2 in eq. nia. }
  induction p using lt_wf_ind. intros q pos E.
  destruct (even _ _ E) as [k e]. subst p.
  apply (H q ltac:(nia) k); nia.
Qed.

Theorem ballots :
  let vote := fun a b c => (a && b) || (b && c) || (a && c) in
  vote true true false = true /\ vote true false true = true /\
  vote (true && true) (true && false) (false && true) = false.
Proof. repeat split. Qed.

(* A tree annotated at its leaves. Concatenation counts each assignment.
   Choosing one leaf per candidate makes the sum its population. *)
Import ch12_count_the_rivals.
Inductive loads (m:nat) : tree -> nat -> Prop :=
| single a : a<=m -> loads m leaf a
| together l r a b : loads m l a -> loads m r b -> loads m (ask l r) (a+b).
Theorem capacity m t n : loads m t n ->
  n <= 2^depth t * m /\ halvings n - halvings m <= depth t.
Proof.
  intro L. assert (count : n <= leaves t * m).
  { induction L; simpl; [lia|rewrite Nat.mul_add_distr_r;lia]. }
  assert (cap : n <= 2^depth t * m).
  { eapply Nat.le_trans; [exact count|]. apply Nat.mul_le_mono_r, leaves_le_two_to_the_depth. }
  split; [exact cap|]. pose proof (cover_halvings _ _ _ cap) as B.
  rewrite halvings_pow2 in B. exact B.
Qed.
Theorem eight t : loads 2 t 8 -> 2 <= depth t.
Proof. intro L. exact (proj2 (capacity _ _ _ L)). Qed.
Example two_enough : loads 2 (ask (ask leaf leaf) (ask leaf leaf)) 8.
Proof.
  replace 8 with ((2+2)+(2+2)) by reflexivity. apply together; apply together; apply single;lia.
Qed.
Theorem share k t a b (price:nat) :
  (exists sizes:nat -> nat, sizes 0=a /\ sizes t=b /\
    forall j, j<t -> sizes j <= 2^k * sizes (S j)) ->
  t<=price -> halvings a - halvings b <= k*t /\ halvings a - halvings b <= k*price.
Proof.
  intros [f [<- [<- bounds]]] pay.
  assert (limit : forall j, j<=t -> halvings (f 0) <= k*j + halvings (f j)).
  { intros j. induction j; intro h; [lia|].
    specialize (IHj ltac:(lia)).
    pose proof (cover_halvings _ _ _ (bounds j h)) as B.
    rewrite halvings_pow2 in B. lia. }
  specialize (limit _ (le_n t)). split;nia.
Qed.

From Kernel Require Import UniversalCertificationCost.
(* If a free question cannot halve a pile, only paid ones enter the bound. *)
Theorem paid_halvings (C : CertificationSystem) (w : list (cs_instr C))
    (sizes : nat -> nat) k :
  (forall j, j < length w -> sizes j <=
    2^(k * cs_total_cost C (firstn 1 (skipn j w))) * sizes (S j)) ->
  sizes 0 <= 2^(k * cs_total_cost C w) * sizes (length w).
Proof.
  revert sizes. induction w as [|i w IH]; intros sizes H.
  - simpl. rewrite Nat.mul_0_r. simpl. lia.
  - specialize (IH (fun j => sizes (S j)) (fun j J => H (S j) (proj1 (Nat.succ_lt_mono _ _) J))).
    specialize (H 0 ltac:(simpl;lia)). simpl in *.
    rewrite Nat.add_0_r in H. rewrite Nat.mul_add_distr_l, Nat.pow_add_r.
    eapply Nat.le_trans; [exact H|]. rewrite <- Nat.mul_assoc. apply Nat.mul_le_mono_l. exact IH.
Qed.

(* Changing the key can break an earlier certificate even with no
   change at all to the items or grouping. *)
Theorem old_key (X H K : Type) (h : X -> H) (v : K) (new : X -> K) x y :
  h x = h y -> new x <> new y ->
  safe X h (fun _ => v) /\ ~ safe X h new.
Proof.
  intros E D. split; [intros a b _; reflexivity|].
  intro now. apply D. apply now. exact E.
Qed.
