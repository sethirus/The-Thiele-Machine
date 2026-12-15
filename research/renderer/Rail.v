(* SCOPE NOTE: standalone proof scope. Static opaque cards on the five-stop
   rail, integer projected edges and center sampling. For the recorder the
   position and tick are public and the sharing bound applies to one press. *)
From Coq Require Import ZArith List Lia.
Import ListNotations.
Open Scope Z_scope.

Definition stops := [-2;-1;0;1;2].
(* Number of screen columns covered by a half-open horizontal interval. *)
Definition width l r := Z.max 0 (Z.min 24 r - Z.max (-24) l).
Definition green x := -8-4*x.
Definition showing x a b :=
  let l := a-2*x in let r := b-2*x in
  width l r - width (Z.max l (green x)) (Z.min r (green x+16)).
Definition sides x := (showing x (-8) (-2), showing x 2 6).

Theorem columns :
  map green stops = [0;-4;-8;-12;-16] /\
  map sides stops = [(4,0);(2,0);(0,0);(0,0);(0,2)] /\
  map (fun x => (showing x (-1) 1, showing x 60 66)) stops =
    repeat (0,0) 5 /\
  map (fun x => width (green x) (green x + 16)) stops = repeat 16 5.
Proof. vm_compute. repeat split. Qed.

(* At the same height all columns of green overlap in the two pictures
   except the two edge strips. *)
Definition changed x :=
  let l := green x in let r := -8-2*x in
  32 * (16 - width (Z.max l r) (Z.min l r + 16)).
Theorem depth : map changed stops = [128;64;0;64;128].
Proof. reflexivity. Qed.

(* Each comma separates the settings at different visible stops. *)
Definition row := (Z * Z * Z * Z * Z)%type.
Definition home : row := (0,0,1,0,0).
Definition size (v:row) := let '(a,b,c,d,e) := v in a+b+c+d+e.
Definition pile (v:row) := let '(a,b,c,d,e) := v in
  (2*a+b,a+b+c,b+c+d,c+d+e,d+2*e).
Definition fit (x y:row) :=
  let '(a,b,c,d,e) := x in let '(f,g,h,i,j) := y in
  a<=f /\ b<=g /\ c<=h /\ d<=i /\ e<=j.
Definition each (f:Z->Z) (x:row) :=
  let '(a,b,c,d,e) := x in (f a,f b,f c,f d,f e).
Definition up k x := (x+k-1)/k.
Definition step k v := each (up k) (pile v).
Fixpoint after k (n:nat) := match n with
  | O => home | S m => step k (after k m) end.

Lemma rounded k a w : 0<k -> (up k a <= w <-> a <= k*w).
Proof.
  intro K. unfold up. pose proof (Z.div_mod (a+k-1) k ltac:(lia)).
  pose proof (Z.mod_pos_bound (a+k-1) k K). split; nia.
Qed.

Theorem groups k a i : 0<k -> 0<=i<a ->
  0<=i/k<up k a /\ 0<=i mod k<k /\ i=k*(i/k)+i mod k.
Proof.
  intros K I. pose proof (Z.div_mod i k ltac:(lia)).
  pose proof (Z.mod_pos_bound i k K).
  pose proof (proj1 (rounded k a _ K) (Z.le_refl _)). nia.
Qed.

Theorem exact_step k v w : 0<k ->
  (fit (step k v) w <-> fit (pile v) (each (Z.mul k) w)).
Proof.
  intros K. destruct v as [[[[a b] c] d] e], w as [[[[f g] h] i] j].
  unfold step, each, pile, fit. repeat rewrite (rounded k _ _ K). tauto.
Qed.

Theorem optimum k (run:nat->row) : 0<k -> fit home (run O) ->
  (forall n, fit (pile (run n)) (each (Z.mul k) (run (S n)))) ->
  forall n, fit (after k n) (run n).
Proof.
  intros K Start H n. induction n as [|n IH]; [exact Start|].
  apply (proj2 (exact_step k (after k n) (run (S n)) K)).
  specialize (H n). destruct (after k n) as [[[[a b] c] d] e],
    (run n) as [[[[f g] h] i] j], (run (S n)) as [[[[l m] p] q] r].
  unfold each, pile, fit in *. lia.
Qed.

Theorem tenth :
  after 1 10 = (11770,11825,11859,11825,11770) /\
  after 2 10 = (41,41,41,41,41) /\ after 3 10 = (1,1,1,1,1).
Proof. vm_compute. repeat split. Qed.

Lemma capacity k v : 0<k -> 3*size v <= k*size (step k v).
Proof.
  intro K. pose proof (proj1 (exact_step k v (step k v) K)) as H.
  assert (H0:fit (step k v) (step k v)).
  { destruct (step k v) as [[[[a b] c] d] e]. unfold fit. lia. }
  specialize (H H0). destruct (step k v) as [[[[f g] h] i] j],
    v as [[[[a b] c] d] e]. unfold pile, fit, each, size in *. nia.
Qed.

Theorem overflow k : 1<=k<=2 -> forall n, Z.of_nat n + 1 <= size (after k n).
Proof.
  intros K n. induction n as [|n IH]; [easy|].
  rewrite Nat2Z.inj_succ. change (Z.succ (Z.of_nat n)+1 <= size (step k (after k n))).
  pose proof (capacity k (after k n) ltac:(lia)). nia.
Qed.

Theorem lasts n : fit (after 3 n) (1,1,1,1,1).
Proof.
  apply (optimum 3 (fun _ => (1,1,1,1,1)) ltac:(lia)); unfold fit, home, each, pile; intros; lia.
Qed.

(* 0 is the home stop. The stop following a button is independent of
   the scene, so checking the visible slips at each reachable stop suffices. *)
Definition press x d := Z.max (-2) (Z.min 2 (x+d)).
Theorem stays x d : In x stops -> In (press x d) stops.
Proof.
  intros _. pose proof (Z.le_max_l (-2) (Z.min 2 (x+d))).
  unfold press, stops. simpl In. lia.
Qed.

Definition lit (pair:bool*bool) x :=
  (andb (fst pair) (0 <? fst (sides x)), andb (snd pair) (0 <? snd (sides x))).
Theorem recover (r y:bool) :
  (fst (lit (r,y) (press 0 (-1))), snd (lit (r,y) (press (press 0 1) 1))) = (r,y).
Proof. destruct r,y; reflexivity. Qed.

Theorem too_few (encode:bool*bool->bool) (decode:bool->bool*bool) :
  (forall p, decode (encode p) = p) -> False.
Proof.
  intro H. assert (inj:forall p q, encode p = encode q -> p=q)
    by (intros p q E; rewrite <- (H p), <- (H q), E; reflexivity).
  specialize (inj (true,true)) as A.
  pose proof (A (true,false)). pose proof (A (false,true)).
  pose proof (inj (true,false) (false,true)).
  destruct (encode (true,true)), (encode (true,false)), (encode (false,true)); exfalso; intuition congruence.
Qed.
