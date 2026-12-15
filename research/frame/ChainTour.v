(* SCOPE NOTE: standalone proof scope. This file proves the algebra of
   Chapter 22 tour updates and borrowed Boolean gates. The event word
   and the inverse turns are premises. No pricing or hardware axioms. *)
(* The two sides, the two readings and the two borrowed bits.
   Work over integers and reduce at the end: addition and multiplication
   respect congruence. In particular no assumption on initial contents. *)
From Coq Require Import List Bool ZArith Lia Ring.
Import ListNotations.

Section Direction.
Variable D : Type.
Variables J R I : D -> D.
Hypotheses (jj : forall x, J (J x) = x)
           (ri : forall x, R (I x) = x)
           (ir : forall x, I (R x) = x).
Definition tour x := R (J x).
Definition back x := J (I x).
Definition walk x p :=
  let z := if p : bool then I x else x in
  let q := negb p in
  ((if q then R (J z) else J z), negb q).
Theorem directions x p :
  walk x p = ((if p then back x else tour x),p) /\
  tour (back x) = x /\ back (tour x) = x.
Proof.
  unfold walk, tour, back. rewrite jj, ri, ir, jj. destruct p; auto.
Qed.
End Direction.

Open Scope Z_scope.
(* An event (a,b) adds b times the OLD counter to output, then
   adds a to the counter. A word acts by a triangular affine map. *)
Definition event := (Z*Z)%type.
Fixpoint total (w:list event) : Z :=
  match w with [] => 0 | e::u => fst e + total u end.
Fixpoint weight (w:list event) : Z :=
  match w with [] => 0 | e::u => snd e + weight u end.
Fixpoint diagonal (w:list event) : Z :=
  match w with [] => 0 | e::u => fst e*snd e + diagonal u end.
Fixpoint offset (w:list event) : Z :=
  match w with [] => 0 | e::u => fst e*weight u + offset u end.
Fixpoint run (w:list event) (sign c o:Z) : Z*Z :=
  match w with
  | [] => (c,o)
  | (a,b)::u => run u sign (c+a) (o+sign*b*c)
  end.
Lemma affine w s c o :
  run w s c o = (c+total w,o+s*(weight w*c+offset w)).
Proof.
  revert c o. induction w as [|[a b] w IH]; intros; cbn [run total offset weight fst snd].
  - f_equal; ring.
  - rewrite IH. f_equal; ring.
Qed.
Lemma join u v :
  total (u++v) = total u + total v /\
  weight (u++v) = weight u + weight v /\
  diagonal (u++v) = diagonal u + diagonal v /\
  offset (u++v) = offset u + offset v + total u * weight v.
Proof.
  induction u as [|e u IH]; cbn [app total weight diagonal offset].
  - repeat split; ring.
  - destruct IH as [A [B [C D]]]. rewrite A,B,C,D. repeat split; ring.
Qed.
Theorem reverse_readings w :
  total (rev w) = total w /\ weight (rev w) = weight w /\
  offset (rev w) + offset w = total w * weight w - diagonal w.
Proof.
  induction w as [|e w IH]; cbn [rev].
  - repeat split; reflexivity.
  - destruct IH as [A [B C]]. destruct (join (rev w) [e]) as [U [V [_ X]]].
    rewrite U,V,X,A,B. cbn [total weight offset diagonal]. repeat split; nia.
Qed.
(* Moving the starting point past an arbitrary prefix changes the
   integer offset only by a multiple of the modulus. *)
Lemma rotate u v K s c o :
  total (u++v) = K -> weight (u++v) = 0 ->
  exists z, run (v++u) s c o = (c+K, o+s*offset (u++v)+z*K).
Proof.
  destruct (join u v) as [A [B [_ D]]].
  destruct (join v u) as [E [F [_ H]]].
  intros X Y. exists (s*weight u). rewrite affine,E,F,H,D.
  replace K with (total u + total v) by lia.
  replace (weight v) with (-weight u) by lia. f_equal; ring.
Qed.

Definition circuit (u v:list event) : list event := ((1,-1):event)::(u++((0,1):event)::v).
Definition readback (p:bool) (c o:Z) w :=
  let '(f,g) := run w (if p then -1 else 1) c o in
  (f, g+(if p then 1 else 0)).
Definition quiet w := Forall (fun e:event => snd e = 0) w.
Lemma quiet_counts w : quiet w -> weight w = 0 /\ diagonal w = 0 /\ offset w = 0.
Proof.
  intros H. induction H; cbn [weight diagonal offset]; [auto|].
  destruct IHForall as [A [B C]]. rewrite A,B,C,H. repeat split; ring.
Qed.
Theorem any_start u v K x z p (prefix suffix:list event) c o :
  quiet u -> quiet v ->
  1+total u+total v = K -> 1+total u = x+z*K ->
  prefix++suffix = (if p : bool then rev (circuit u v) else circuit u v) ->
  exists q, readback p c o (suffix++prefix) = (c+K,o+x+q*K).
Proof.
  intros U V E F G.
  destruct (quiet_counts _ U) as [A [C M]].
  destruct (quiet_counts _ V) as [B [D N]].
  assert (facts : total (circuit u v) = K /\ weight (circuit u v) = 0 /\
     diagonal (circuit u v) = -1 /\ offset (circuit u v) = x+z*K+offset u+offset v).
  { destruct (join u (((0,1):event)::v)) as [P [Q [S T]]].
    unfold circuit. cbn [total weight diagonal offset fst snd].
    rewrite P,Q,S,T. cbn [total weight diagonal offset fst snd]. rewrite A,B,C,D.
    repeat split; nia. }
  destruct facts as [P [Q [S T]]].
  rewrite M,N in T.
  destruct (reverse_readings (circuit u v)) as [I [J H]].
  destruct p; unfold readback; cbv beta iota zeta in G |- *.
  - destruct (rotate prefix suffix K (-1) c o) as [q R].
    + rewrite G,I,P. reflexivity.
    + rewrite G,J,Q. reflexivity.
    + rewrite R,G. exists (q+z). f_equal. rewrite P,Q,S,T in H. nia.
  - destruct (rotate prefix suffix K 1 c o) as [q R].
    + rewrite G,P. reflexivity.
    + rewrite G,Q. reflexivity.
    + rewrite R,G,T. exists (q+z). f_equal. ring.
Qed.
Close Scope Z_scope.

(* A smaller call targets its first argument. Both other arguments
   are arbitrary, including intermediate values of a larger call. *)
Inductive guard := leaf (bit:bool) | both (u v:guard).
Fixpoint holds g := match g with
  | leaf b => b | both u v => andb (holds u) (holds v) end.
Definition product t a b := xorb t (andb a b).
Definition frame (f g:bool->bool->bool->bool*bool*bool) t a b :=
  let '(a1,b1,t1) := f a b (product t a b) in
  let '(b2,t2,a2) := g b1 (product t1 a1 b1) a1 in
  let '(a3,b3,t3) := f a2 b2 (product t2 a2 b2) in
  let '(b4,t4,a4) := g b3 (product t3 a3 b3) a3 in (t4,a4,b4).
Fixpoint emit g t a b := match g with
  | leaf x => (xorb t x,a,b)
  | both u v => frame (emit u) (emit v) t a b end.
Theorem conjunction g t a b : emit g t a b = (xorb t (holds g), a, b).
Proof.
  revert t a b. induction g; intros; [reflexivity|].
  cbn [emit holds frame]. unfold frame. rewrite IHg1, IHg2, IHg1, IHg2.
  destruct (holds g1),(holds g2),t,a,b; reflexivity.
Qed.
Fixpoint cost g := match g with
  | leaf _ => 1 | both u v => 4 + 2 * (cost u + cost v) end.
Fixpoint depth g := match g with
  | leaf _ => 0 | both u v => S (Nat.max (depth u) (depth v)) end.
Theorem bound g d : depth g <= d -> 3 * cost g + 4 <= 7 * 4^d.
Proof.
  revert g. induction d; intros [b|u v] H; cbn [depth cost] in *; try lia.
  - reflexivity.
  - assert (4 ^ d <> 0) by (apply Nat.pow_nonzero; lia).
    rewrite Nat.pow_succ_r by lia. lia.
  - specialize (IHd u ltac:(lia)) as U. specialize (IHd v ltac:(lia)) as V.
    rewrite Nat.pow_succ_r by lia. lia.
Qed.
Print Assumptions directions.
Print Assumptions affine.
Print Assumptions reverse_readings.
Print Assumptions any_start.
Print Assumptions conjunction.
Print Assumptions bound.
