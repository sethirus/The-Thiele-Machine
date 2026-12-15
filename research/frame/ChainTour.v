(* SCOPE NOTE: standalone proof scope. This file proves the algebra of
   Chapter 22 tour updates and borrowed Boolean gates. The event word
   follows from ordered visits. The sweep assumes inverse turns. No pricing or hardware axioms. *)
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

(* Derive the observations for any nonempty list of in-range tables. *)
Module OrderedVisits.
Local Open Scope nat_scope.
Definition blank : event := (0,0)%Z.
Definition star : event := (0,1)%Z.
Definition count_ascent : event := (1,0)%Z.
Definition first : event := (1,-1)%Z.
Definition audible (e : event) := negb ((fst e =? 0)%Z && (snd e =? 0)%Z).
Definition signals := filter audible.

Lemma signal_run w s c o : run w s c o = run (signals w) s c o.
Proof.
  revert c o. induction w as [|[a b] w ih]; intros; [reflexivity|].
  unfold signals in *. cbn [filter]. destruct (audible (a,b)) eqn:E.
  - cbn [run]. apply ih.
  - unfold audible in E. apply negb_false_iff, andb_true_iff in E.
    destruct E as [A B]. apply Z.eqb_eq in A,B. simpl in A,B. subst.
    cbn [run]. rewrite !Z.mul_0_r, Z.mul_0_l, !Z.add_0_r. apply ih.
Qed.

Lemma backwards w : signals (rev w) = rev (signals w).
Proof.
  unfold signals. induction w; [reflexivity|].
  simpl. rewrite filter_app, IHw. simpl. destruct (audible a); simpl; auto using app_nil_r.
Qed.

Section T.
Variables K x0 : nat.
Hypothesis start : x0 < K.
(* Last table first. Each edge is traversed down, then up. The parent
   places the up event, since it knows whether the edge is a bell. *)
Fixpoint answer (fs:list (nat -> nat)) :=
  match fs with [] => x0 | f::gs => f (answer gs) end.
Definition legal (fs:list (nat -> nat)) :=
  Forall (fun f => forall x, x<K -> f x<K) fs.
Definition children (f:nat->nat) y := filter (fun x => Nat.eqb (f x) y) (seq 0 K).
Fixpoint visit (fs:list (nat -> nat)) (y:nat) (up:event) :=
  match fs with
  | [] => [blank; if Nat.eqb y x0 then star else up]
  | f::gs => blank :: flat_map (fun x => visit gs x blank) (children f y) ++ [up]
  end.

Lemma in_range fs : legal fs -> answer fs < K.
Proof. intros law. induction law; simpl; auto. Qed.

Lemma gather (r:nat) (w:nat -> list event) xs :
  (forall x, signals (w x) = if Nat.eqb x r then [star] else []) ->
  NoDup xs ->
  signals (flat_map w xs) = if in_dec Nat.eq_dec r xs then [star] else [].
Proof.
  intros value uniq. induction uniq as [|a l skip uniq ih]; [reflexivity|].
  cbn [flat_map]. unfold signals at 1. rewrite filter_app.
  fold signals.
  rewrite value, ih. destruct (Nat.eqb_spec a r);
    destruct (in_dec Nat.eq_dec r l); destruct (in_dec Nat.eq_dec r (a::l));
    simpl in *; try reflexivity; intuition congruence.
Qed.

Lemma below fs : legal fs -> forall y,
  signals (visit fs y blank) = if Nat.eqb y (answer fs) then [star] else [].
Proof.
  intro law. induction law as [|f gs bound valid ih]; intro y.
  - simpl. destruct (Nat.eqb y x0); reflexivity.
  - cbn [visit answer]. unfold signals at 1. cbn [filter]. rewrite filter_app. fold signals.
    change (signals [blank]) with (@nil event).
    rewrite app_nil_r, (gather (answer gs) _ _ ih).
    + destruct (in_dec Nat.eq_dec (answer gs) (children f y)) as [h|h];
        destruct (Nat.eqb_spec y (f (answer gs))); try reflexivity.
      * apply filter_In in h. destruct h as [_ h]. apply Nat.eqb_eq in h. congruence.
      * exfalso. apply h, filter_In. split.
        -- apply in_seq. pose proof (in_range gs valid). lia.
        -- now apply Nat.eqb_eq.
    + apply NoDup_filter, seq_NoDup.
Qed.

(* Cut at the ascent A0. After it, visit trees 1 through K-1,
   each followed by its bell, then the spares, then tree 0 up to A0. *)
Definition body fs y := removelast (visit fs y blank).
Lemma body_signal fs y : fs <> [] -> legal fs ->
    signals (body fs y) = if Nat.eqb y (answer fs) then [star] else [].
Proof.
  intros pos law. rewrite <- (below fs law y).
  assert (endmark : visit fs y blank = body fs y ++ [blank]).
  { destruct fs; [contradiction|]. unfold body. cbn [visit].
    rewrite app_comm_cons, removelast_last. reflexivity. }
  rewrite endmark. unfold signals. rewrite filter_app.
  change (filter audible [blank]) with (@nil event). now rewrite app_nil_r.
Qed.

Fixpoint range_visits fs a n :=
  match n with
  | 0 => []
  | S m => body fs a ++ count_ascent :: range_visits fs (S a) m
  end.
Lemma range_signal fs : fs <> [] -> legal fs -> forall n a,
    signals (range_visits fs a n) =
      if (a <=? answer fs) && (answer fs <? a+n)
      then repeat count_ascent (answer fs-a) ++ star :: repeat count_ascent (a+n-answer fs)
      else repeat count_ascent n.
Proof.
  intros pos law n. induction n as [|n ih]; intro a.
  - destruct (Nat.leb_spec0 a (answer fs)); destruct (Nat.ltb_spec0 (answer fs) (a+0));
    simpl; auto; lia.
  - cbn [range_visits]. unfold signals at 1. rewrite filter_app. cbn [filter]. fold signals.
    rewrite body_signal by assumption. rewrite ih.
    replace (a+S n) with (S a+n) by lia.
    destruct (Nat.eqb_spec a (answer fs));
      destruct (Nat.leb_spec0 (S a) (answer fs));
      destruct (Nat.leb_spec0 a (answer fs));
      destruct (Nat.ltb_spec0 (answer fs) (S a+n)); try lia; cbn [andb].
    + subst a. rewrite Nat.sub_diag. replace (S (answer fs)+n-answer fs) with (S n) by lia.
      reflexivity.
    + replace (answer fs-a) with (S (answer fs-S a)) by lia. reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

Definition around fs spare :=
  first :: range_visits fs 1 (K-1) ++ repeat blank (2*spare) ++ body fs 0.

Lemma no_spare n : signals (repeat blank n) = [].
Proof. induction n; [reflexivity|exact IHn]. Qed.
Lemma bells n : quiet (repeat count_ascent n) /\ total (repeat count_ascent n) = Z.of_nat n.
Proof.
  induction n; simpl.
  - split; [constructor|reflexivity].
  - destruct IHn as [A B]. split; [constructor; auto|].
    change (1+total (repeat count_ascent n) = Z.of_nat (S n))%Z. lia.
Qed.

Theorem order_from_tables fs spare : fs <> [] -> legal fs ->
  exists u v z, signals (around fs spare) = circuit u v /\ quiet u /\ quiet v /\
    (1+total u+total v = Z.of_nat K /\
     1+total u = Z.of_nat (answer fs)+z*Z.of_nat K)%Z.
Proof.
  intros pos law. pose proof (in_range fs law) as bound.
  unfold around, signals. cbn [filter]. rewrite !filter_app. fold signals.
  rewrite no_spare, range_signal, body_signal by assumption.
  replace (1+(K-1)) with K by lia.
  destruct (Nat.leb_spec0 1 (answer fs)); destruct (Nat.ltb_spec0 (answer fs) K);
     destruct (Nat.eqb_spec 0 (answer fs)); try lia; cbn [andb app].
  - exists (repeat count_ascent (answer fs-1)), (repeat count_ascent (K-answer fs)), 0%Z.
    rewrite app_nil_r. destruct (bells (answer fs-1)), (bells (K-answer fs)).
    unfold circuit, first, star. repeat split; auto; lia.
  - exists (repeat count_ascent (K-1)), [], 1%Z.
    destruct (bells (K-1)). split; [reflexivity|]. split; [assumption|].
    split; [constructor|]. cbn [total]. lia.
Qed.

Theorem table_readback fs spare p c o left right :
  fs <> [] -> legal fs ->
  left ++ right = (if p : bool then rev (around fs spare) else around fs spare) ->
  exists q, readback p c o (right ++ left) =
    (c + Z.of_nat K, o + Z.of_nat (answer fs) + q * Z.of_nat K)%Z.
Proof.
  intros pos law cut.
  destruct (order_from_tables fs spare pos law) as [u [v [z [order [U [V [A B]]]]]]].
  apply (f_equal signals) in cut.
  unfold signals at 1 in cut. rewrite filter_app in cut. fold signals in cut.
  assert (H : signals left ++ signals right =
        if p then rev (circuit u v) else circuit u v).
  { rewrite cut. destruct p; [rewrite backwards|]; now rewrite order. }
  destruct (any_start _ _ _ _ _ p _ _ c o U V A B H) as [q E].
  exists q. unfold readback. rewrite signal_run. unfold signals. rewrite filter_app. exact E.
Qed.

(* Count visits before deleting any quiet steps. Inserting one input into
   a row charges one parent, even when other inputs share that parent. *)
Definition visits fs xs := length (flat_map (fun x => visit fs x blank) xs).
Definition slice fs f xs y :=
  flat_map (fun x => visit fs x blank) (filter (fun x => Nat.eqb (f x) y) xs).
Definition mass fs f xs ys := length (flat_map (slice fs f xs) ys).

Lemma add_input fs f xs x ys : NoDup ys ->
  mass fs f (x::xs) ys = mass fs f xs ys +
    if in_dec Nat.eq_dec (f x) ys then length (visit fs x blank) else 0.
Proof.
  intro uniq. unfold mass. induction uniq as [|y ys notin nd ih]; [reflexivity|].
  cbn [flat_map]. rewrite !app_length, ih. unfold slice at 1. cbn [filter].
  destruct (Nat.eqb_spec (f x) y) as [e|e].
  - cbn [flat_map]. rewrite app_length. unfold slice. destruct (in_dec Nat.eq_dec (f x) ys);
    destruct (in_dec Nat.eq_dec (f x) (y::ys)); subst; simpl in *; try contradiction; try lia; tauto.
  - unfold slice. destruct (in_dec Nat.eq_dec (f x) ys);
    destruct (in_dec Nat.eq_dec (f x) (y::ys)); simpl in *; try lia; intuition congruence.
Qed.

Lemma repartition fs f xs : (forall x, In x xs -> f x < K) ->
    mass fs f xs (seq 0 K) = visits fs xs.
Proof.
  induction xs as [|x xs ih]; intro valid.
  - unfold mass, visits, slice. generalize (seq 0 K). intro l. induction l; auto.
  - rewrite add_input by apply seq_NoDup.
    destruct (in_dec Nat.eq_dec (f x) (seq 0 K)) as [yes|no].
    + rewrite ih by (intros; apply valid; now right).
      unfold visits. cbn [flat_map]. rewrite app_length. lia.
    + exfalso. apply no, in_seq. specialize (valid x (or_introl eq_refl)). lia.
Qed.

Lemma level fs f ys : visits (f::fs) ys =
   2 * length ys + mass fs f (seq 0 K) ys.
Proof.
  unfold visits, mass, slice, children. induction ys; [reflexivity|].
  cbn [flat_map visit length children]. rewrite !app_length. cbn [length].
  cbn [visit] in IHys. unfold children in *. rewrite !app_length. cbn [length]. lia.
Qed.

Lemma rows fs : legal fs -> visits fs (seq 0 K) = 2 * K * (S (length fs)).
Proof.
  intro law. induction law as [|f fs bound valid ih].
  - rewrite <- (seq_length K 0) at 2. generalize (seq 0 K). intro l.
    unfold visits. induction l; cbn [flat_map visit length app] in *; lia.
  - rewrite level, seq_length, repartition, ih; [simpl; nia|].
    intros x h. apply bound. apply in_seq in h. lia.
Qed.

Lemma body_length fs y : fs <> [] ->
    length (visit fs y blank) = S (length (body fs y)).
Proof.
  intro pos. destruct fs; [contradiction|]. unfold body. cbn [visit].
  rewrite app_comm_cons, removelast_last, app_length. simpl. lia.
Qed.

Lemma range_length fs a n : fs <> [] ->
    length (range_visits fs a n) = visits fs (seq a n).
Proof.
  intro pos. revert a. induction n; intro a; [reflexivity|].
  cbn [range_visits seq]. rewrite app_length. cbn [length]. rewrite IHn.
  unfold visits. cbn [flat_map]. rewrite app_length, body_length by assumption. lia.
Qed.

Theorem circuit_length fs spare : fs <> [] -> legal fs ->
    length (around fs spare) = 2 * (K * S (length fs) + spare).
Proof.
  intros pos law. unfold around. cbn [length]. rewrite !app_length, repeat_length.
  rewrite range_length by assumption. pose proof (rows fs law) as count.
  replace (seq 0 K) with (0::seq 1 (K-1)) in count.
  - unfold visits in *. cbn [flat_map] in count.
    rewrite app_length, body_length in count by assumption. lia.
  - destruct K; [lia|]. now rewrite Nat.sub_1_r.
Qed.
End T.

Print Assumptions order_from_tables.
Print Assumptions table_readback.
Print Assumptions circuit_length.

(* A fixed pass over turn groups. Both ends of an exchange must use
   the same group: tag the reverse end by its predecessor. *)
Section Sweep.
Context {D : Type} (T B : D -> D).
Hypotheses (backward : forall d, B (T d) = d) (forward : forall d, T (B d) = d).
Variable group : D -> nat.
Definition owner (d:D) (p:bool) := group (if p then B d else d).
Definition exchange (d:D) (p:bool) := ((if p then B d else T d), negb p).
Definition turn j d p :=
  if Nat.eqb j (owner d p) then exchange d p else (d,p).
Fixpoint sweep js d p :=
  match js with
  | [] => (d,p)
  | j::rest => let '(x,q) := turn j d p in sweep rest x q
  end.

Lemma exchange_preserves_owner d p :
  owner (fst (exchange d p)) (snd (exchange d p)) = owner d p.
Proof.
  unfold owner, exchange. destruct p; simpl; [reflexivity|now rewrite backward].
Qed.

Theorem turn_involution j d p :
   let '(x,q) := turn j d p in turn j x q = (d,p).
Proof.
  unfold turn. destruct (Nat.eqb j (owner d p)) eqn:e.
  - unfold exchange, owner in *. destruct p; simpl in *.
    + now rewrite e, forward.
    + now rewrite backward, e.
  - now rewrite e.
Qed.

Lemma sweep_once js : NoDup js -> forall d p,
  sweep js d p = if in_dec Nat.eq_dec (owner d p) js then exchange d p else (d,p).
Proof.
  induction 1 as [|j js fresh nd ih]; intros; [reflexivity|].
  cbn [sweep]. unfold turn. destruct (Nat.eqb_spec j (owner d p)).
  - subst j. destruct (in_dec Nat.eq_dec (owner d p) (owner d p::js)) as [_|h];
      [|exfalso; apply h; now left].
    destruct (exchange d p) as [x q] eqn:E. rewrite ih.
    pose proof (exchange_preserves_owner d p) as same. rewrite E in same.
    cbn [fst snd] in same. rewrite same.
    destruct (in_dec Nat.eq_dec (owner d p) js); [contradiction|reflexivity].
  - rewrite ih. destruct (in_dec Nat.eq_dec (owner d p) js);
      destruct (in_dec Nat.eq_dec (owner d p) (j::js)); simpl in *; intuition congruence.
Qed.

Theorem fixed_sweep n d p : (forall x, group x < n) ->
  (let '(x,q) := sweep (seq 0 n) d p in (x,negb q)) =
     ((if p then B d else T d),p).
Proof.
  intro cap. rewrite sweep_once by apply seq_NoDup.
  destruct (in_dec Nat.eq_dec (owner d p) (seq 0 n)) as [yes|no].
  - unfold exchange. now rewrite Bool.negb_involutive.
  - exfalso. apply no, in_seq. unfold owner. specialize (cap (if p then B d else d)). lia.
Qed.
End Sweep.

Print Assumptions turn_involution.
Print Assumptions fixed_sweep.
End OrderedVisits.
