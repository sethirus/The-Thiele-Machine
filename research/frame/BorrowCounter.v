(* SCOPE NOTE: standalone proof scope. This is a translation between
   two Chapter 22 register instruction sets. It assumes modular addition
   and table-selected permutations and derives exact register return. *)
(* Borrowing the high bit of an arbitrary counter. A number is read only
   by an instruction targeting the other dial. *)
From Coq Require Import Arith PeanoNat Bool Lia List.
Import ListNotations.

Section Switch.
Variable m : nat.
Hypothesis pos : 0 < m.
Definition turn a c x := (x + (m+a-c)) mod m.
Lemma lands a c : a<m -> c<m -> turn a c c=a.
Proof.
  intros. unfold turn. replace (c+(m+a-c)) with (a+1*m) by lia.
  rewrite Nat.Div0.mod_add by lia. apply Nat.mod_small. lia.
Qed.
Lemma cancel a c x : a<m -> c<m -> x<m -> turn c a (turn a c x)=x.
Proof.
  intros. unfold turn. rewrite Nat.Div0.add_mod_idemp_l by lia.
  replace (x+(m+a-c)+(m+c-a)) with (x+2*m) by lia.
  rewrite Nat.Div0.mod_add by lia. apply Nat.mod_small. lia.
Qed.

Definition move a c (s:nat*bool) :=
  (if snd s then turn a c (fst s) else fst s, snd s).
Definition toggle (f:nat->bool) (s:nat*bool) :=
  (fst s, xorb (snd s) (f (fst s))).
Definition cross a c s :=
  move c a (toggle (Nat.eqb a) (move a c s)).
Lemma crossed a c x t : a<m -> c<m -> x<m ->
  cross a c (x,t) =
  if t then (if c =? x then (a,false) else (x,true))
  else (if a =? x then (c,true) else (x,false)).
Proof.
  intros A C X. destruct t; unfold cross, move, toggle; cbn.
  - destruct (c =? x) eqn:E.
    + apply Nat.eqb_eq in E. subst x. rewrite lands, Nat.eqb_refl by lia. reflexivity.
    + apply Nat.eqb_neq in E.
      assert (B:(a =? turn a c x)=false).
      { apply Nat.eqb_neq. intro L. apply E.
        rewrite <- (lands c a C A) at 1. rewrite L at 2.
        now apply cancel. }
      rewrite B. cbn. rewrite cancel by lia. reflexivity.
  - destruct (a =? x) eqn:V; [apply Nat.eqb_eq in V; subst x; change ((turn c a a, true) = (c, true)); rewrite lands by lia|]; reflexivity.
Qed.

Definition swap a c x := if a =? x then c else if c =? x then a else x.
Definition seven a c s :=
  if a =? c then s else
  toggle (fun x => (a =? x) || (c =? x)) (cross c a (cross a c s)).
Theorem exchange a c x t : a<m -> c<m -> x<m ->
  seven a c (x,t) = (swap a c x,t).
Proof.
  intros A C X. unfold seven, swap. destruct (a =? c) eqn:E.
  - apply Nat.eqb_eq in E. subst c. destruct (a =? x) eqn:V; auto.
    now apply Nat.eqb_eq in V; subst x.
  - assert (F:(c =? a)=false) by now rewrite Nat.eqb_sym.
    destruct t; rewrite crossed by lia;
      destruct (a =? x) eqn:P; destruct (c =? x) eqn:Q;
      try (apply Nat.eqb_eq in P; apply Nat.eqb_eq in Q; apply Nat.eqb_neq in E; congruence);
      rewrite crossed by lia; unfold toggle;
      repeat (rewrite Nat.eqb_refl || rewrite E || rewrite F || rewrite P || rewrite Q ||
              (progress cbn)); reflexivity.
Qed.
End Switch.

(* The counter need not be a one-bit register. Its high bit is a floor
   and the rest of its value stays in the same room on either floor. *)
Definition address h r (t:bool) := if t then r+h else r.
Theorem high_bit h r t : r<h ->
  (address h r t + h) mod (h+h) = address h r (negb t).
Proof.
  intro R. destruct t; unfold address; cbn.
  - replace (r+h+h) with (r+1*(h+h)) by lia.
    rewrite Nat.Div0.mod_add. apply Nat.mod_small. lia.
  - apply Nat.mod_small. lia.
Qed.

Theorem all_counters h c : c<h+h ->
  exists r t, r<h /\ c=address h r t /\ (h <=? c)=t.
Proof.
  intro C. destruct (h <=? c) eqn:B.
  - apply Nat.leb_le in B. exists (c-h),true. unfold address. auto with arith; intuition lia.
  - apply Nat.leb_gt in B. exists c,false. unfold address. auto.
Qed.

Lemma swap_range m a b x : a<m -> b<m -> x<m -> swap a b x < m.
Proof. unfold swap. destruct (a =? x), (b =? x); auto. Qed.

Lemma involution a b x : swap a b (swap a b x) = x.
Proof.
  unfold swap. destruct (Nat.eqb_spec a x) as [E|N].
  - subst x. destruct (Nat.eqb_spec a b); [congruence|now rewrite Nat.eqb_refl].
  - destruct (Nat.eqb_spec b x) as [E|M].
    + subst x. now rewrite Nat.eqb_refl.
    + destruct (Nat.eqb_spec a x), (Nat.eqb_spec b x); congruence.
Qed.

(* Work down the rows of the permutation table. Undo the repairs in reverse. *)
Fixpoint plan left i (f:nat->nat) : list (nat*nat) :=
  match left with
  | 0 => []
  | S n => plan n (S i) (fun x => swap i (f i) (f x)) ++ [(i,f i)]
  end.

Definition execute m pairs s :=
  fold_left (fun t ab => seven m (fst ab) (snd ab) t) pairs s.

Lemma fixed_length left i f : length (plan left i f) = left.
Proof.
  revert i f. induction left; intros; cbn; auto. rewrite app_length, IHleft. cbn. lia.
Qed.

Definition selects m (f:nat->nat) :=
  (forall x, x<m -> f x<m) /\
  (forall x y, x<m -> y<m -> f x=f y -> x=y).

Theorem repair left i m f : i+left=m -> selects m f ->
  (forall x, x<i -> f x=x) ->
  forall x t, x<m -> execute m (plan left i f) (x,t)=(f x,t).
Proof.
  revert i f. induction left as [|n IH]; intros i f L [R I] F x t X.
  - cbn. rewrite F by lia. reflexivity.
  - assert (B : i<m) by lia. pose proof (R i B) as Y.
    set (g:=fun y => swap i (f i) (f y)).
    assert (G: selects m g).
    { split.
      - intros y H. apply swap_range; auto.
      - intros y z A D E. unfold g in E.
        apply (f_equal (swap i (f i))) in E.
        rewrite !involution in E. auto. }
    assert (P: forall y, y<S i -> g y=y).
    { intros y A. unfold g. destruct (Nat.eq_dec i y) as [->|N].
      - unfold swap. destruct (Nat.eqb_spec y (f y)); [congruence|now rewrite Nat.eqb_refl].
      - assert (D: f i <> f y) by (intro E; apply N; apply I; auto; lia).
        rewrite (F y) in D by lia. rewrite (F y) by lia.
        unfold swap. destruct (Nat.eqb_spec i y), (Nat.eqb_spec (f i) y); congruence. }
    specialize (IH (S i) g ltac:(lia) G P x t X).
    change (execute m (plan n (S i) g ++ [(i,f i)]) (x,t) = (f x,t)).
    unfold execute in *. rewrite fold_left_app, IH.
    change (seven m i (f i) (g x,t)=(f x,t)).
    rewrite exchange by (try lia; apply (proj1 G); auto).
    unfold g. rewrite involution. reflexivity.
Qed.

Theorem arbitrary_permutation m f : selects m f ->
  length (plan m 0 f) = m /\
  forall x t, x<m -> execute m (plan m 0 f) (x,t)=(f x,t).
Proof. intro F. split; [apply fixed_length|apply repair; auto; intros; lia]. Qed.

(* Encode the floor back into the actual counter after a complete block. *)
Definition block m h f x c :=
  let r := if h <=? c then c-h else c in
  let '(z,t) := execute m (plan m 0 f) (x,h <=? c) in (z,address h r t).

Theorem returned m h f x c : selects m f -> x<m -> c<h+h ->
  block m h f x c = (f x,c).
Proof.
  intros P X C. destruct (all_counters h c C) as (r&t&R&E&B).
  unfold block. rewrite B, (proj2 (arbitrary_permutation m f P) x t X).
  destruct t; cbn in *; f_equal; lia.
Qed.

(* A client is allowed to change the counter between successive loans.
   Each row gives an input-selected permutation and the client's next step. *)
Section Composition.
Variable m h : nat.
Definition row := ((nat -> nat) * ((nat*nat) -> (nat*nat)))%type.
Definition legal (s:nat*nat) := fst s < m /\ snd s < h+h.
Definition allowed (p:row) :=
  selects m (fst p) /\ forall x c, x<m -> c<h+h -> legal (snd p (fst p x,c)).
Definition step (p:row) (s:nat*nat) := snd p (fst p (fst s), snd s).
Definition compiled (p:row) (s:nat*nat) := snd p (block m h (fst p) (fst s) (snd s)).
Theorem repeated rows : Forall allowed rows -> forall s, legal s ->
  fold_left (fun a p => compiled p a) rows s =
  fold_left (fun a p => step p a) rows s.
Proof.
  intro A. induction A as [|p rows [P L] A IH]; intros [x c] [X C]; auto.
  cbn in X,C. simpl fold_left. unfold compiled at 2. cbn [fst snd].
  rewrite returned by auto. apply IH. exact (L x c X C).
Qed.
End Composition.

Print Assumptions high_bit.
Print Assumptions all_counters.
Print Assumptions crossed.
Print Assumptions exchange.
Print Assumptions fixed_length.
Print Assumptions arbitrary_permutation.
Print Assumptions returned.
Print Assumptions repeated.
