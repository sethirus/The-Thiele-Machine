(* SCOPE NOTE: standalone proof scope. For Claim 63f the board supplies the
   incoming arrows and a positive cap on arrivals per drawer setting. The
   room bounds follow by counting those arrivals at each tick. *)
(* The minimum persistent room at a visible stop with a supplied tick, the
   ringed stops, and the decision by rational elimination. *)
From Coq Require Import List Arith Lia QArith Lqa.
Import ListNotations.
Local Close Scope Q_scope.

Module ReusableDrawer.
Definition rounded_room arrivals k := (arrivals + (k - 1)) / k.

Theorem rounded_room_spec a k w : 0 < k ->
  (rounded_room a k <= w <-> a <= k * w).
Proof.
  intros H. unfold rounded_room.
  pose proof (Nat.div_mod (a+(k-1)) k ltac:(lia)).
  pose proof (Nat.mod_upper_bound (a+(k-1)) k ltac:(lia)). split; nia.
Qed.

(* Consecutive arrival ranks in one bucket have distinct offsets below k.
   This realizes the minimum, including a partially filled last bucket. *)
Theorem numbered_arrival_fits a k i : 0 < k -> i < a ->
  i / k < rounded_room a k /\ i mod k < k /\
  k * (i / k) + i mod k = i.
Proof.
  intros Hk Hi.
  pose proof (proj1 (rounded_room_spec a k _ Hk) (Nat.le_refl _)) as fit.
  pose proof (Nat.div_mod i k ltac:(lia)).
  pose proof (Nat.mod_upper_bound i k ltac:(lia)).
  repeat split; nia.
Qed.

Lemma one_extra_arrow k x : 0 < k -> 0 < x ->
  x < rounded_room ((k+1)*x) k.
Proof.
  intros K X. destruct (Nat.lt_ge_cases x (rounded_room ((k+1)*x) k)); auto.
  assert (B : rounded_room ((k+1)*x) k <= x) by lia.
  apply (proj1 (rounded_room_spec _ _ _ K)) in B. nia.
Qed.

Fixpoint shut (k n : nat) := match n with
  | 0 => 0 | S t => rounded_room (2 * shut k t + 1) k end.

Theorem latch_lossless n : S (shut 1 n) = 2 ^ n.
Proof. induction n; [reflexivity|].
  change (S (rounded_room (2*shut 1 n+1) 1) = 2^(S n)).
  unfold rounded_room. rewrite Nat.div_1_r, Nat.pow_succ_r'. simpl Nat.sub. lia.
Qed.

Theorem latch_pairs n : shut 2 n = n.
Proof. induction n; [reflexivity|].
  change (rounded_room (2*shut 2 n+1) 2 = S n). rewrite IHn.
  pose proof (proj1 (rounded_room_spec (2*n+1) 2 _ ltac:(lia)) (Nat.le_refl _)).
  pose proof (proj2 (rounded_room_spec (2*n+1) 2 (S n) ltac:(lia)) ltac:(lia)). lia.
Qed.

Theorem latch_triples k n : 3 <= k -> shut k (S n) = 1.
Proof.
  intros K. induction n as [|n IH].
  - change (rounded_room 1 k = 1).
    pose proof (proj1 (rounded_room_spec 1 k _ ltac:(lia)) (Nat.le_refl _)).
    pose proof (proj2 (rounded_room_spec 1 k 1 ltac:(lia)) ltac:(lia)). nia.
  - change (rounded_room (2*shut k (S n)+1) k = 1).
    rewrite IH. change (rounded_room 3 k = 1).
    pose proof (proj1 (rounded_room_spec 3 k _ ltac:(lia)) (Nat.le_refl _)).
    pose proof (proj2 (rounded_room_spec 3 k 1 ltac:(lia)) ltac:(lia)). nia.
Qed.
(* Fourier-Motzkin elimination over the rationals. A row (c, d) asks for
   0 <= sum of c u * x u over the listed unknowns u, plus d. Removing the
   first unknown keeps the rows without it and adds every positive
   combination of a lower and an upper bound that cancels it. *)
Section Elimination.
Local Open Scope Q_scope.
Context {V : Type}.
Variable V_dec : forall x y : V, {x = y} + {x <> y}.

Definition row := ((V -> Q) * Q)%type.

Fixpoint sumQ (l : list V) (f : V -> Q) : Q :=
  match l with [] => 0 | u :: l => f u + sumQ l f end.

Definition holds (vars : list V) (x : V -> Q) (r : row) :=
  0 <= sumQ vars (fun u => fst r u * x u) + snd r.

Definition is_lower h (r : row) := if Qlt_le_dec 0 (fst r h) then true else false.
Definition is_upper h (r : row) := if Qlt_le_dec (fst r h) 0 then true else false.
Definition is_free h (r : row) := Qeq_bool (fst r h) 0.
Definition combine h (L U : row) : row :=
  (fun u => - fst U h * fst L u + fst L h * fst U u,
   - fst U h * snd L + fst L h * snd U).
Definition eliminate h (rows : list row) :=
  filter (is_free h) rows ++
  flat_map (fun L => map (combine h L) (filter (is_upper h) rows))
           (filter (is_lower h) rows).

Fixpoint feasible (vars : list V) (rows : list row) : bool :=
  match vars with
  | [] => forallb (fun r => Qle_bool 0 (snd r)) rows
  | h :: vs => feasible vs (eliminate h rows)
  end.

Lemma sumQ_ext l f g : (forall u, In u l -> f u == g u) -> sumQ l f == sumQ l g.
Proof.
  induction l as [|a l IH]; simpl; intros H; [reflexivity|].
  rewrite (H a (or_introl eq_refl)), IH; [reflexivity|auto].
Qed.

Lemma sumQ_zero l f : (forall u, In u l -> f u == 0) -> sumQ l f == 0.
Proof.
  intros H. rewrite (sumQ_ext l f (fun _ => 0)) by exact H. clear H.
  induction l; simpl; [reflexivity|rewrite IHl; ring].
Qed.

Lemma sumQ_plus l f g : sumQ l (fun u => f u + g u) == sumQ l f + sumQ l g.
Proof. induction l; simpl; [ring|rewrite IHl; ring]. Qed.

Lemma sumQ_scale l c f : sumQ l (fun u => c * f u) == c * sumQ l f.
Proof. induction l; simpl; [ring|rewrite IHl; ring]. Qed.

Lemma sumQ_lin l p q a b x :
  sumQ l (fun u => (p * a u + q * b u) * x u) ==
  p * sumQ l (fun u => a u * x u) + q * sumQ l (fun u => b u * x u).
Proof. induction l; simpl; [ring|rewrite IHl; ring]. Qed.

Definition rest vs x (r : row) := sumQ vs (fun u => fst r u * x u) + snd r.

Lemma holds_cons h vs x r :
  holds (h :: vs) x r <-> 0 <= fst r h * x h + rest vs x r.
Proof. unfold holds, rest; simpl. split; intro H; lra. Qed.

Lemma holds_combine vs x h L U :
  holds vs x (combine h L U) <->
  0 <= - fst U h * rest vs x L + fst L h * rest vs x U.
Proof. unfold holds, rest, combine; simpl. rewrite sumQ_lin. split; intro H; lra. Qed.

(* Every row of the reduced system follows from the original rows. *)
Lemma eliminate_sound h vs x rows :
  (forall r, In r rows -> holds (h :: vs) x r) ->
  forall r, In r (eliminate h rows) -> holds vs x r.
Proof.
  intros H r R. unfold eliminate in R. apply in_app_or in R as [R|R].
  - apply filter_In in R as [R Z]. unfold is_free in Z. apply Qeq_bool_iff in Z.
    specialize (H r R). apply holds_cons in H. unfold holds. fold (rest vs x r).
    assert (E : fst r h * x h == 0) by (rewrite Z; ring). lra.
  - apply in_flat_map in R as [L [LI R]]. apply in_map_iff in R as [U [<- UI]].
    apply filter_In in LI as [LI LL]. apply filter_In in UI as [UI UU].
    unfold is_lower in LL. unfold is_upper in UU.
    destruct (Qlt_le_dec 0 (fst L h)) as [a|]; [|discriminate].
    destruct (Qlt_le_dec (fst U h) 0) as [b|]; [|discriminate].
    apply holds_combine.
    pose proof (proj1 (holds_cons _ _ _ _) (H L LI)) as HL.
    pose proof (proj1 (holds_cons _ _ _ _) (H U UI)) as HU.
    assert (P1 : 0 <= - fst U h * (fst L h * x h + rest vs x L))
      by (apply Qmult_le_0_compat; lra).
    assert (P2 : 0 <= fst L h * (fst U h * x h + rest vs x U))
      by (apply Qmult_le_0_compat; lra).
    lra.
Qed.

Definition qmax a b := if Qle_bool a b then b else a.
Definition qmin a b := if Qle_bool a b then a else b.

Lemma qle_bool_false a b : Qle_bool a b = false -> b <= a.
Proof.
  intros E. destruct (Qlt_le_dec b a) as [l|l]; [lra|].
  apply Qle_bool_iff in l. congruence.
Qed.

Fixpoint top (g : row -> Q) (z : Q) (l : list row) : Q :=
  match l with [] => z | L :: l => qmax (g L) (top g z l) end.
Fixpoint bottom (g : row -> Q) (z : Q) (l : list row) : Q :=
  match l with [] => z | L :: l => qmin (g L) (bottom g z l) end.

Lemma top_above g z l : z <= top g z l /\ forall L, In L l -> g L <= top g z l.
Proof.
  induction l as [|a l [IZ IL]]; simpl; [split; [lra|tauto]|].
  unfold qmax. destruct (Qle_bool (g a) (top g z l)) eqn:E;
    [apply Qle_bool_iff in E|apply qle_bool_false in E];
    split; try intros L [<-|I]; try specialize (IL L I); lra.
Qed.

Lemma top_below g z l c : z <= c -> (forall L, In L l -> g L <= c) -> top g z l <= c.
Proof.
  induction l as [|a l IH]; simpl; intros Z H; [exact Z|].
  unfold qmax. destruct (Qle_bool (g a) (top g z l)); [apply IH; auto|apply H; auto].
Qed.

Lemma bottom_below g z l : bottom g z l <= z /\ forall L, In L l -> bottom g z l <= g L.
Proof.
  induction l as [|a l [IZ IL]]; simpl; [split; [lra|tauto]|].
  unfold qmin. destruct (Qle_bool (g a) (bottom g z l)) eqn:E;
    [apply Qle_bool_iff in E|apply qle_bool_false in E];
    split; try intros L [<-|I]; try specialize (IL L I); lra.
Qed.

Lemma nonzero_pos a : 0 < a -> ~ a == 0.
Proof. intros H. lra. Qed.

Lemma lower_ok a A x0 : 0 < a -> - A / a <= x0 -> 0 <= a * x0 + A.
Proof.
  intros Ha H. assert (E : a * (- A / a) == - A) by (field; lra).
  apply (Qmult_le_l _ _ a Ha) in H. lra.
Qed.

Lemma upper_ok b B x0 : b < 0 -> x0 <= - B / b -> 0 <= b * x0 + B.
Proof.
  intros Hb H. assert (E : b * (- B / b) == - B) by (field; lra).
  assert (P : 0 <= - b * (- B / b - x0)) by (apply Qmult_le_0_compat; lra). lra.
Qed.

Lemma bounds_meet a b A B :
  0 < a -> b < 0 -> 0 <= - b * A + a * B -> - A / a <= - B / b.
Proof.
  intros Ha Hb H.
  assert (EA : a * (- A / a) == - A) by (field; lra).
  assert (EB : b * (- B / b) == - B) by (field; lra).
  assert (EA' : b * (a * (- A / a)) == b * - A) by (rewrite EA; reflexivity).
  assert (EB' : a * (b * (- B / b)) == a * - B) by (rewrite EB; reflexivity).
  destruct (Qlt_le_dec (- B / b) (- A / a)) as [L|L]; [exfalso|exact L].
  assert (P : 0 < - b * (a * (- A / a - - B / b)))
    by (apply Qmult_lt_0_compat; [lra|apply Qmult_lt_0_compat; lra]).
  lra.
Qed.

Definition update (x : V -> Q) h x0 : V -> Q := fun u => if V_dec u h then x0 else x u.

Lemma holds_update h vs x x0 r : ~ In h vs ->
  holds (h :: vs) (update x h x0) r <-> 0 <= fst r h * x0 + rest vs x r.
Proof.
  intros Nh. rewrite holds_cons.
  assert (E1 : update x h x0 h = x0) by (unfold update; destruct (V_dec h h); congruence).
  rewrite E1. unfold rest.
  rewrite (sumQ_ext vs (fun u => fst r u * update x h x0 u) (fun u => fst r u * x u));
    [reflexivity|].
  intros u U. unfold update. destruct (V_dec u h); [subst; contradiction|reflexivity].
Qed.

Definition bound h vs x (r : row) := - rest vs x r / fst r h.

Lemma lower_in h rows r : In r rows -> 0 < fst r h -> In r (filter (is_lower h) rows).
Proof.
  intros R P. apply filter_In. split; [exact R|]. unfold is_lower.
  destruct (Qlt_le_dec 0 (fst r h)); [reflexivity|lra].
Qed.

Lemma upper_in h rows r : In r rows -> fst r h < 0 -> In r (filter (is_upper h) rows).
Proof.
  intros R P. apply filter_In. split; [exact R|]. unfold is_upper.
  destruct (Qlt_le_dec (fst r h) 0); [reflexivity|lra].
Qed.

Lemma lower_out h rows r : In r (filter (is_lower h) rows) -> In r rows /\ 0 < fst r h.
Proof.
  intros I. apply filter_In in I as [I T]. unfold is_lower in T.
  destruct (Qlt_le_dec 0 (fst r h)); [auto|discriminate].
Qed.

(* A solution of the reduced system extends by one rational value. *)
Lemma eliminate_complete h vs x rows : ~ In h vs ->
  (forall r, In r (eliminate h rows) -> holds vs x r) ->
  exists x0, forall r, In r rows -> holds (h :: vs) (update x h x0) r.
Proof.
  intros Nh H.
  assert (Free : forall r, In r rows -> fst r h == 0 -> 0 <= rest vs x r).
  { intros r R Z. apply H. unfold eliminate. apply in_or_app. left.
    apply filter_In. split; [exact R|]. unfold is_free. now apply Qeq_bool_iff. }
  assert (Meet : forall L U, In L rows -> In U rows -> 0 < fst L h -> fst U h < 0 ->
             bound h vs x L <= bound h vs x U).
  { intros L U LI UI a b. unfold bound. apply bounds_meet; [exact a|exact b|].
    apply holds_combine. apply H. unfold eliminate. apply in_or_app. right.
    apply in_flat_map. exists L. split; [now apply lower_in|].
    apply in_map. now apply upper_in. }
  assert (Classify : forall r : row, 0 < fst r h \/ fst r h < 0 \/ fst r h == 0).
  { intros r. destruct (Qlt_le_dec 0 (fst r h)); [auto|].
    destruct (Qlt_le_dec (fst r h) 0); [auto|]. right; right; lra. }
  assert (FreeOk : forall (r : row) x0, In r rows -> fst r h == 0 -> 0 <= fst r h * x0 + rest vs x r).
  { intros r x0 R Z. pose proof (Free r R Z). rewrite Z. lra. }
  destruct (filter (is_lower h) rows) as [|L0 Ls] eqn:EL.
  - destruct (filter (is_upper h) rows) as [|U0 Us] eqn:EU.
    + exists 0. intros r R. apply holds_update; [exact Nh|].
      destruct (Classify r) as [P|[P|P]]; [| |now apply FreeOk].
      * pose proof (lower_in h rows r R P) as I. rewrite EL in I. destruct I.
      * pose proof (upper_in h rows r R P) as I. rewrite EU in I. destruct I.
    + exists (bottom (bound h vs x) (bound h vs x U0) Us). intros r R.
      apply holds_update; [exact Nh|].
      destruct (Classify r) as [P|[P|P]]; [| |now apply FreeOk].
      * pose proof (lower_in h rows r R P) as I. rewrite EL in I. destruct I.
      * apply upper_ok; [exact P|]. fold (bound h vs x r).
        pose proof (upper_in h rows r R P) as I. rewrite EU in I.
        destruct (bottom_below (bound h vs x) (bound h vs x U0) Us) as [B1 B2].
        destruct I as [<-|I]; [exact B1|exact (B2 r I)].
  - exists (top (bound h vs x) (bound h vs x L0) Ls). intros r R.
    apply holds_update; [exact Nh|].
    destruct (top_above (bound h vs x) (bound h vs x L0) Ls) as [T1 T2].
    assert (L0in : In L0 rows /\ 0 < fst L0 h) by (apply (lower_out h); rewrite EL; left; auto).
    destruct (Classify r) as [P|[P|P]]; [| |now apply FreeOk].
    + apply lower_ok; [exact P|]. fold (bound h vs x r).
      pose proof (lower_in h rows r R P) as I. rewrite EL in I.
      destruct I as [<-|I]; [exact T1|exact (T2 r I)].
    + apply upper_ok; [exact P|]. fold (bound h vs x r).
      apply top_below.
      * apply Meet; tauto.
      * intros L I. assert (LI : In L (filter (is_lower h) rows)) by (rewrite EL; right; exact I).
        apply lower_out in LI. apply Meet; tauto.
Qed.

Theorem feasible_correct vars rows : NoDup vars ->
  (feasible vars rows = true <-> exists x, forall r, In r rows -> holds vars x r).
Proof.
  revert rows. induction vars as [|h vs IH]; intros rows ND; simpl.
  - rewrite forallb_forall. split.
    (* SAFE: with no unknowns left every row reads 0 <= its constant,
       whatever the assignment, so any assignment is a witness. *)
    + intros H. exists (fun _ => 0). intros r R. unfold holds; simpl.
      specialize (H r R). apply Qle_bool_iff in H. lra.
    + intros [x H] r R. apply Qle_bool_iff. specialize (H r R).
      unfold holds in H; simpl in H. lra.
  - inversion ND as [|? ? Nh ND']; subst. rewrite IH by exact ND'. split.
    + intros [x H]. destruct (eliminate_complete h vs x rows Nh H) as [x0 H0]. eauto.
    + intros [x H]. exists x. apply eliminate_sound. exact H.
Qed.
End Elimination.

Section Board.
Context {Stop : Type}.
Variable into : Stop -> list Stop. (* A repeated predecessor is a separate arrow. *)
Variable k : nat.
Hypothesis positive : 0 < k.
Definition counts := Stop -> nat.
Fixpoint arrivals (r : counts) (preds : list Stop) : nat :=
  match preds with [] => 0 | x :: xs => r x + arrivals r xs end.
Definition step (r : counts) v := rounded_room (arrivals r (into v)) k.

Lemma arrivals_monotone a b : (forall v, a v <= b v) ->
  forall p, arrivals a p <= arrivals b p.
Proof. intros H p. induction p as [|v p IH]; simpl; [lia|specialize (H v); lia]. Qed.

Lemma step_fits r v : arrivals r (into v) <= k * step r v.
Proof. apply (proj1 (rounded_room_spec _ _ _ positive)). reflexivity. Qed.

Fixpoint run (r : counts) n : counts :=
  match n with 0 => r | S t => step (run r t) end.

Theorem least_room_at_each_tick r (actual : nat -> counts) :
  (forall v, r v <= actual 0 v) ->
  (forall t v, arrivals (actual t) (into v) <= k * actual (S t) v) ->
  forall t v, run r t v <= actual t v.
Proof.
  intros Hstart Hcap t. induction t as [|t IH]; [exact Hstart|].
  intro v. apply (proj2 (rounded_room_spec _ _ _ positive)).
  eapply Nat.le_trans; [apply arrivals_monotone; exact IH|apply Hcap].
Qed.

Theorem covers_every_tick r cover :
  (forall v, r v <= cover v) ->
  (forall v, arrivals cover (into v) <= k * cover v) ->
  forall t v, run r t v <= cover v.
Proof. intros H C. apply (least_room_at_each_tick r (fun _ => cover)); auto. Qed.

Fixpoint total (f : nat -> nat) n :=
  match n with 0 => 0 | S t => total f t + f t end.

Lemma arrivals_add a b p :
  arrivals (fun v => a v + b v) p = arrivals a p + arrivals b p.
Proof. induction p; simpl; lia. Qed.

Lemma total_arrivals (r : nat -> counts) n p :
  arrivals (fun v => total (fun t => r t v) n) p =
  total (fun t => arrivals (r t) p) n.
Proof.
  induction n as [|n IH]; simpl.
  - induction p; simpl; auto.
  - rewrite arrivals_add, IH. reflexivity.
Qed.

Lemma shift_total f n :
  total (fun t => f (S t)) n + f 0 = total f n + f n.
Proof. induction n; simpl; lia. Qed.

Theorem cycle_totals_cover (r : nat -> counts) n :
  (forall t v, arrivals (r t) (into v) <= k * r (S t) v) ->
  (forall v, r n v = r 0 v) ->
  forall v, arrivals (fun u => total (fun t => r t u) n) (into v)
            <= k * total (fun t => r t v) n.
Proof.
  intros Hcap Hreturns v. rewrite total_arrivals.
  assert (H : forall m, total (fun t => arrivals (r t) (into v)) m
                        <= k * total (fun t => r (S t) v) m).
  { intro m. induction m as [|m IH]; simpl; [lia|].
    specialize (Hcap m v). rewrite Nat.mul_add_distr_l. lia. }
  specialize (H n). pose proof (shift_total (fun t => r t v) n) as T.
  specialize (Hreturns v).
  assert (total (fun t => r (S t) v) n = total (fun t => r t v) n) by lia.
  now rewrite H0 in H.
Qed.
(* Constructive pigeonhole on finite snapshots. The bound is on drawer
   settings in addition to the visible stop and the supplied clock. *)
Fixpoint snapshots (width places : nat) : list (list nat) :=
  match places with
  | 0 => [[]]
  | S n => flat_map (fun x => map (cons x) (snapshots width n)) (seq 0 (S width))
  end.

Lemma listed_snapshot (w : nat) f : (forall v : Stop, f v <= w) ->
  forall places, In (map f places) (snapshots w (length places)).
Proof.
  intros H places. induction places as [|v rest IH]; simpl; [auto|].
  change (In (f v :: map f rest)
    (flat_map (fun x => map (cons x) (snapshots w (length rest))) (seq 0 (S w)))).
  apply in_flat_map. exists (f v). split; [apply in_seq; specialize (H v); lia|].
  now apply in_map.
Qed.

Lemma scan_snapshots (f : nat -> list nat) n : forall a,
  NoDup (map f (seq a n)) \/ exists i j, i < j /\ f i = f j.
Proof.
  induction n as [|n IH]; intro a; simpl; [left; constructor|].
  destruct (in_dec (list_eq_dec Nat.eq_dec) (f a) (map f (seq (S a) n))) as [E|E].
  - apply in_map_iff in E as [j [J H]]. apply in_seq in H. right.
    exists a, j. split; [lia|symmetry; exact J].
  - destruct (IH (S a)) as [N|D]; [left; constructor; assumption|now right].
Qed.

Lemma same_snapshot (f g : counts) places :
  map f places = map g places -> forall v, In v places -> f v = g v.
Proof.
  induction places as [|x xs IH]; simpl; intros E v V; [contradiction|].
  inversion E. destruct V as [<-|V]; [congruence|eapply IH; eauto].
Qed.

Lemma summand_below_total f : forall n t, t < n -> f t <= total f n.
Proof.
  induction n; intros t H; [lia|]. simpl. destruct (Nat.eq_dec t n) as [->|D];
    [lia|specialize (IHn t ltac:(lia)); lia].
Qed.

Lemma listed_below_sum f v : forall places, In v places -> f v <= arrivals f places.
Proof.
  induction places as [|x xs IH]; simpl; [tauto|].
  intros [<-|H]; [lia|specialize (IH H); lia].
Qed.

Theorem bounded_exactly_when_eventually_covered r (places : list Stop)
    (all_listed : forall v, In v places) :
  (exists w, forall t v, run r t v <= w) <->
  (exists a (cover : counts), (forall v, run r a v <= cover v) /\
    (forall v, arrivals cover (into v) <= k * cover v)).
Proof.
  split.
  - intros [w H]. set (f := fun t => map (run r t) places).
    set (options := snapshots w (length places)).
    destruct (scan_snapshots f (S (length options)) 0) as [N|[i [j [IJ E]]]].
    + exfalso. assert (L : incl (map f (seq 0 (S (length options)))) options).
      { intros x IN. apply in_map_iff in IN as [t [<- _]]. apply listed_snapshot, H. }
      pose proof (NoDup_incl_length N L). rewrite map_length, seq_length in H0. lia.
    + set (states := fun t => run r (i+t)).
      exists i, (fun v => total (fun t => states t v) (j-i)). split.
      * intro v. pose proof (summand_below_total (fun t => states t v)
                             (j-i) 0 ltac:(lia)) as M.
        unfold states in *. now rewrite Nat.add_0_r in M.
      * apply cycle_totals_cover.
        -- intros t v. unfold states. rewrite Nat.add_succ_r. apply step_fits.
        -- intro v. unfold states. replace (i+(j-i)) with j by lia.
           rewrite Nat.add_0_r. symmetry. eapply same_snapshot; [exact E|apply all_listed].
  - intros [a [c [H C]]].
    exists (arrivals c places + total (fun t => arrivals (run r t) places) a).
    intros t v. destruct (Nat.lt_ge_cases t a) as [early|late].
    + pose proof (summand_below_total _ _ _ early :
          arrivals (run r t) places <= total (fun i => arrivals (run r i) places) a).
      pose proof (listed_below_sum (run r t) v places (all_listed v)). lia.
    + assert (L : forall d u, run r (a+d) u <= c u).
      { induction d as [|d IH]; intro u; [now rewrite Nat.add_0_r|].
        rewrite Nat.add_succ_r. apply (proj2 (rounded_room_spec _ _ _ positive)).
        eapply Nat.le_trans; [apply arrivals_monotone; exact IH|apply C]. }
      replace t with (a+(t-a)) by lia. specialize (L (t-a) v).
      pose proof (listed_below_sum c v places (all_listed v)). lia.
Qed.

Lemma suffix_cover r a c :
  (forall v, run r a v <= c v) ->
  (forall v, arrivals c (into v) <= k * c v) ->
  forall d v, run r (a+d) v <= c v.
Proof.
  intros H C d. induction d as [|d IH]; intro v; [now rewrite Nat.add_0_r|].
  rewrite Nat.add_succ_r. apply (proj2 (rounded_room_spec _ _ _ positive)).
  eapply Nat.le_trans; [apply arrivals_monotone; exact IH|apply C].
Qed.

Lemma arrivals_scale c m p :
  arrivals (fun v => m * c v) p = m * arrivals c p.
Proof. induction p; simpl; [lia|rewrite IHp; nia]. Qed.

Lemma arrivals_zero c p : (forall v, In v p -> c v = 0) -> arrivals c p = 0.
Proof. induction p as [|v p IH]; simpl; intros H; auto.
  rewrite H by auto. apply IH; auto. Qed.

(* Here the live stops enter through three support properties. Below,
   ringed_weights_test proves them for the stops reachable from reachable
   cycles, the ringed stops of the page. *)
Theorem persistent_weights_test r (places : list Stop) (all_listed : forall v, In v places)
    (live : Stop -> bool)
    (after_transient : exists n, forall v, live v = false -> run r n v = 0)
    (can_arrive_late : forall v, live v = true ->
       forall a, exists t, a <= t /\ 0 < run r t v)
    (closed_live : forall v u, In u (into v) -> live u = true -> live v = true) :
    (exists w, forall t v, run r t v <= w) <->
    (exists weights : counts, (forall v, live v = true <-> 0 < weights v) /\
       (forall v, arrivals weights (into v) <= k * weights v)).
Proof.
  rewrite (bounded_exactly_when_eventually_covered r places all_listed). split.
  - intros [a [c [H C]]]. set (weights := fun v => if live v then c v else 0).
    exists weights. split.
    + intro v. unfold weights. destruct (live v) eqn:E; [|split; [discriminate|lia]].
      split; [|auto]. intros _. destruct (can_arrive_late v E a) as [t [T P]].
      pose proof (suffix_cover r a c H C (t-a) v) as B.
      replace (a+(t-a)) with t in B by lia. lia.
    + intro v. unfold weights at 2. destruct (live v) eqn:E.
      * eapply Nat.le_trans; [apply arrivals_monotone|apply C].
        intro u. unfold weights. destruct (live u); lia.
      * rewrite arrivals_zero; [lia|]. intros u U. unfold weights.
        destruct (live u) eqn:L; auto. pose proof (closed_live v u U L). congruence.
  - intros [w [L C]]. destruct after_transient as [n H].
    set (m := arrivals (run r n) places).
    exists n, (fun v => m * w v). split.
    + intro v. destruct (live v) eqn:E.
      * pose proof (proj1 (L v) E). pose proof (listed_below_sum (run r n) v places
          (all_listed v)). unfold m; nia.
      * rewrite H by assumption. lia.
    + intro v. rewrite arrivals_scale. specialize (C v). nia.
Qed.

(* The ringed stops. Cross out the stops the start cannot reach, then ring
   every stop reachable from a directed cycle, the cycle's own stops included.
   Here they are defined by walks on the board and shown to have the three
   support properties used above. *)
Variable eq_dec : forall x y : Stop, {x = y} + {x <> y}.
Variable board : list Stop.
Hypothesis listed : forall v, In v board.
Definition stop_count := length board.

Definition arrow u v := In u (into v).
Definition walk x y n := exists f : nat -> Stop,
  f 0 = x /\ f n = y /\ forall i, i < n -> arrow (f i) (f (S i)).
Definition reach x y := exists n, walk x y n.
Definition on_cycle c := exists n, walk c c (S n).
Definition reached (r : counts) c := exists s, 0 < r s /\ reach s c.
Definition ringed (r : counts) v := exists c, reached r c /\ on_cycle c /\ reach c v.

Lemma walk_refl x : walk x x 0.
Proof. exists (fun _ => x). repeat split. intros i I. lia. Qed.

Lemma walk_one x y : arrow x y -> walk x y 1.
Proof.
  intros A. exists (fun i => if i =? 0 then x else y). repeat split.
  intros i I. replace i with 0 by lia. exact A.
Qed.

Lemma walk_segment f n i j : (forall m, m < n -> arrow (f m) (f (S m))) ->
  i <= j -> j <= n -> walk (f i) (f j) (j - i).
Proof.
  intros A Hij Hjn. exists (fun m => f (i + m)). repeat split.
  - now rewrite Nat.add_0_r.
  - f_equal; lia.
  - intros m M. replace (i + S m) with (S (i + m)) by lia. apply A; lia.
Qed.

Lemma walk_app x y z m n : walk x y m -> walk y z n -> walk x z (m + n).
Proof.
  intros [f [F0 [Fm Fa]]] [g [G0 [Gn Ga]]].
  exists (fun i => if i <=? m then f i else g (i - m)). repeat split.
  - exact F0.
  - destruct (Nat.leb_spec (m + n) m).
    + assert (n = 0) by lia. subst n. rewrite Nat.add_0_r, Fm, <- G0. exact Gn.
    + replace (m + n - m) with n by lia. exact Gn.
  - intros i I. destruct (Nat.leb_spec i m), (Nat.leb_spec (S i) m).
    + apply Fa; lia.
    + assert (i = m) by lia. subst i. rewrite Fm, <- G0.
      replace (S m - m) with 1 by lia. apply (Ga 0). lia.
    + lia.
    + replace (S i - m) with (S (i - m)) by lia. apply Ga; lia.
Qed.

Lemma walk_snoc x y z n : walk x y n -> arrow y z -> walk x z (S n).
Proof. intros W A. rewrite <- Nat.add_1_r. eapply walk_app; [exact W|now apply walk_one]. Qed.

Lemma walk_last x z n : walk x z (S n) -> exists y, walk x y n /\ arrow y z.
Proof.
  intros [f [F0 [Fn A]]]. exists (f n). split.
  - pose proof (walk_segment f (S n) 0 n A ltac:(lia) ltac:(lia)) as W.
    now rewrite F0, Nat.sub_0_r in W.
  - rewrite <- Fn. apply A. lia.
Qed.

Lemma walk_first x z n : walk x z (S n) -> exists y, arrow x y /\ walk y z n.
Proof.
  intros [f [F0 [Fn A]]]. exists (f 1). split.
  - rewrite <- F0. apply A. lia.
  - pose proof (walk_segment f (S n) 1 (S n) A ltac:(lia) ltac:(lia)) as W.
    rewrite Fn in W. now replace (S n - 1) with n in W by lia.
Qed.

Lemma loop_walk c n m : walk c c n -> walk c c (m * n).
Proof. intros W. induction m; simpl; [apply walk_refl|]. exact (walk_app c c c n (m * n) W IHm). Qed.

Lemma rounded_pos a : 0 < rounded_room a k <-> 0 < a.
Proof. pose proof (rounded_room_spec a k 0 positive). lia. Qed.

Lemma arrivals_pos c p : 0 < arrivals c p <-> exists u, In u p /\ 0 < c u.
Proof.
  induction p as [|x p IH]; simpl.
  - split; [lia|intros [u [[] _]]].
  - split.
    + intros H. destruct (Nat.eq_dec (c x) 0).
      * destruct (proj1 IH ltac:(lia)) as [u [U P]]. eauto.
      * exists x. split; [auto|lia].
    + intros [u [[<-|U] P]]; [lia|].
      assert (0 < arrivals c p) by (apply IH; eauto). lia.
Qed.

(* The occupied stops at tick t are exactly the ends of t-step walks from
   occupied starting stops; the merge cap K changes counts, not supports. *)
Theorem support_is_walks r t v : 0 < run r t v <-> exists s, 0 < r s /\ walk s v t.
Proof.
  revert v. induction t as [|t IH]; intro v; simpl.
  - split.
    + intros P. exists v. split; [exact P|apply walk_refl].
    + intros [s [P [f [F0 [F1 _]]]]]. rewrite <- F1, F0. exact P.
  - unfold step. rewrite rounded_pos, arrivals_pos. split.
    + intros [u [U P]]. apply IH in P as [s [Ps W]]. exists s. split; [exact Ps|].
      eapply walk_snoc; eauto.
    + intros [s [Ps W]]. apply walk_last in W as [u [W A]]. exists u.
      split; [exact A|]. apply IH. eauto.
Qed.

Lemma scan_repeat (f : nat -> Stop) n : forall a,
  NoDup (map f (seq a n)) \/ exists i j, a <= i /\ i < j /\ j < a + n /\ f i = f j.
Proof.
  induction n as [|n IH]; intro a; simpl; [left; constructor|].
  destruct (in_dec eq_dec (f a) (map f (seq (S a) n))) as [E|E].
  - apply in_map_iff in E as [j [J H]]. apply in_seq in H. right.
    exists a, j. repeat split; try lia. symmetry; exact J.
  - destruct (IH (S a)) as [D|[i [j (H1 & H2 & H3 & H4)]]].
    + left. constructor; assumption.
    + right. exists i, j. repeat split; try lia. exact H4.
Qed.

(* Among the positions 0, ..., (number of stops) some stop repeats. *)
Lemma repeat_within (f : nat -> Stop) : exists i j, i < j <= stop_count /\ f i = f j.
Proof.
  destruct (scan_repeat f (S stop_count) 0) as [D|[i [j (H1 & H2 & H3 & H4)]]].
  - exfalso. assert (L : incl (map f (seq 0 (S stop_count))) board)
      by (intros x _; apply listed).
    pose proof (NoDup_incl_length D L) as H.
    rewrite map_length, seq_length in H. unfold stop_count in H. lia.
  - exists i, j. split; [lia|exact H4].
Qed.

(* A lamp lit at a tick no earlier than the number of stops is ringed: its
   walk from the start repeats a stop, and the repeat is a reachable cycle. *)
Lemma late_light_ringed r v t : stop_count <= t -> 0 < run r t v -> ringed r v.
Proof.
  intros T P.
  destruct (proj1 (support_is_walks r t v) P) as [s [Ps [f [F0 [Ft A]]]]].
  destruct (repeat_within f) as [i [j [[IJ JN] E]]].
  exists (f i). split; [|split].
  - exists s. split; [exact Ps|]. exists i.
    pose proof (walk_segment f t 0 i A ltac:(lia) ltac:(lia)) as W.
    now rewrite F0, Nat.sub_0_r in W.
  - exists (j - i - 1).
    pose proof (walk_segment f t i j A ltac:(lia) ltac:(lia)) as W.
    rewrite <- E in W. now replace (S (j - i - 1)) with (j - i) by lia.
  - exists (t - j).
    pose proof (walk_segment f t j t A ltac:(lia) ltac:(lia)) as W.
    now rewrite <- E, Ft in W.
Qed.

Theorem off_ring_empty r v t : stop_count <= t -> ~ ringed r v -> run r t v = 0.
Proof.
  intros T NR. destruct (Nat.eq_dec (run r t v) 0) as [Z|P]; [exact Z|].
  exfalso. apply NR. apply (late_light_ringed r v t T). lia.
Qed.

Theorem ring_lights_late r v : ringed r v -> forall a, exists t, a <= t /\ 0 < run r t v.
Proof.
  intros [c [[s [Ps [m Wm]]] [[p Wp] [q Wq]]]] a.
  exists (m + a * S p + q). split; [nia|].
  apply support_is_walks. exists s. split; [exact Ps|].
  apply (walk_app s c v); [apply (walk_app s c c)|]; [exact Wm|apply loop_walk; exact Wp|exact Wq].
Qed.

Theorem ring_closed r v u : In u (into v) -> ringed r u -> ringed r v.
Proof.
  intros A [c [R [C [n W]]]]. exists c. split; [exact R|split; [exact C|]].
  exists (S n). eapply walk_snoc; eauto.
Qed.

(* The ringed lamps are exactly the lamps that can light arbitrarily late. *)
Theorem ringed_iff_lights_late r v :
  ringed r v <-> forall a, exists t, a <= t /\ 0 < run r t v.
Proof.
  split; [apply ring_lights_late|]. intros L.
  destruct (L stop_count) as [t [T P]]. apply (late_light_ringed r v t T P).
Qed.

(* A walk can be shortened below the number of stops. *)
Lemma shorten x y n : walk x y n -> exists m, m < stop_count /\ walk x y m.
Proof.
  induction n as [n IH] using lt_wf_ind. intros W.
  destruct (Nat.lt_ge_cases n stop_count) as [L|G]; [eauto|].
  destruct W as [f [F0 [Fn A]]].
  destruct (repeat_within f) as [i [j [[IJ JN] E]]].
  apply (IH (n - (j - i))); [lia|].
  exists (fun m => if m <=? i then f m else f (m + (j - i))). repeat split.
  - exact F0.
  - destruct (Nat.leb_spec (n - (j - i)) i).
    + replace (n - (j - i)) with i by lia. rewrite E.
      replace j with n by lia. exact Fn.
    + replace (n - (j - i) + (j - i)) with n by lia. exact Fn.
  - intros m M. destruct (Nat.leb_spec m i), (Nat.leb_spec (S m) i).
    + apply A; lia.
    + assert (m = i) by lia. subst m. rewrite E.
      replace (S i + (j - i)) with (S j) by lia. apply A; lia.
    + lia.
    + replace (S m + (j - i)) with (S (m + (j - i))) by lia. apply A; lia.
Qed.

Definition point (x : Stop) : counts := fun u => if eq_dec x u then 1 else 0.

Lemma walk_by_run x y n : walk x y n <-> 0 < run (point x) n y.
Proof.
  rewrite support_is_walks. unfold point. split.
  - intros W. exists x. destruct (eq_dec x x); [split; auto|congruence].
  - intros [s [P W]]. destruct (eq_dec x s); [subst; exact W|lia].
Qed.

Lemma reach_short x y : reach x y <-> exists n, n < stop_count /\ walk x y n.
Proof.
  split; [intros [n W]; now apply (shorten x y n)|intros [n [_ W]]; now exists n].
Qed.

Lemma cycle_short c : on_cycle c <-> exists n, n < stop_count /\ walk c c (S n).
Proof.
  split; [|intros [n [_ W]]; now exists n].
  intros [n W]. apply walk_first in W as [d [A W]].
  destruct (shorten d c n W) as [m [M W']]. exists m. split; [exact M|].
  change (S m) with (1 + m). eapply walk_app; [apply walk_one; exact A|exact W'].
Qed.

Lemma reached_short r c : reached r c <-> exists n, n < stop_count /\ 0 < run r n c.
Proof.
  split.
  - intros [s [P [n W]]]. destruct (shorten s c n W) as [m [M W']].
    exists m. split; [exact M|]. apply support_is_walks. eauto.
  - intros [n [_ P]]. apply support_is_walks in P as [s [Ps W]].
    exists s. split; [exact Ps|]. now exists n.
Qed.

Definition within (test : nat -> bool) := existsb test (seq 0 stop_count).

Lemma within_spec test : within test = true <-> exists n, n < stop_count /\ test n = true.
Proof.
  unfold within. rewrite existsb_exists.
  split; intros [n [H T]]; exists n; split; try exact T; apply in_seq in H || apply in_seq; lia.
Qed.

Definition reach_b x y := within (fun n => 0 <? run (point x) n y).
Definition cycle_b c := within (fun n => 0 <? run (point c) (S n) c).
Definition reached_b (r : counts) c := within (fun n => 0 <? run r n c).
Definition ringed_b (r : counts) v :=
  existsb (fun c => reached_b r c && cycle_b c && reach_b c v) board.

Theorem ringed_b_spec r v : ringed_b r v = true <-> ringed r v.
Proof.
  unfold ringed_b. rewrite existsb_exists. unfold reached_b, cycle_b, reach_b.
  setoid_rewrite andb_true_iff. setoid_rewrite andb_true_iff.
  setoid_rewrite within_spec. setoid_rewrite Nat.ltb_lt.
  setoid_rewrite <- walk_by_run.
  split.
  - intros [c [_ [[R C] Re]]]. exists c.
    split; [now apply reached_short|split; [now apply cycle_short|now apply reach_short]].
  - intros [c [R [C Re]]]. exists c. split; [apply listed|].
    split; [split|]; [now apply reached_short|now apply cycle_short|now apply reach_short].
Qed.

Lemma bounded_iff_live_weights r :
  (exists w, forall t v, run r t v <= w) <->
  (exists weights : counts, (forall v, ringed_b r v = true <-> 0 < weights v) /\
     (forall v, arrivals weights (into v) <= k * weights v)).
Proof.
  apply (persistent_weights_test r board listed (ringed_b r)).
  - exists stop_count. intros v F. apply off_ring_empty; [lia|].
    rewrite <- ringed_b_spec. congruence.
  - intros v T a. apply ring_lights_late. now apply ringed_b_spec.
  - intros v u U L. apply ringed_b_spec. eapply ring_closed; [exact U|].
    now apply ringed_b_spec.
Qed.

(* The page's test with the ringed stops themselves. *)
Theorem ringed_weights_test r :
  (exists w, forall t v, run r t v <= w) <->
  (exists weights : counts, (forall v, ringed r v <-> 0 < weights v) /\
     (forall v, arrivals weights (into v) <= k * weights v)).
Proof.
  rewrite bounded_iff_live_weights.
  split; intros [w [L C]]; exists w; split; auto; intro v;
    [rewrite <- ringed_b_spec|rewrite ringed_b_spec]; apply L.
Qed.

(* The rational system for the ringed stops, and the decision. *)
Section System.
Local Open Scope Q_scope.

Definition natQ (n : nat) : Q := inject_Z (Z.of_nat n).

Lemma natQ_add a b : natQ (a + b) == natQ a + natQ b.
Proof. unfold natQ. rewrite Nat2Z.inj_add, inject_Z_plus. reflexivity. Qed.

Lemma natQ_mul a b : natQ (a * b) == natQ a * natQ b.
Proof. unfold natQ. rewrite Nat2Z.inj_mul, inject_Z_mult. reflexivity. Qed.

Lemma natQ_le a b : (a <= b)%nat <-> natQ a <= natQ b.
Proof. unfold natQ. rewrite <- Zle_Qle. lia. Qed.

Lemma natQ_S n : natQ (S n) == natQ n + 1.
Proof. rewrite <- Nat.add_1_r, natQ_add. reflexivity. Qed.

Definition live_list r := filter (ringed_b r) (nodup eq_dec board).

Lemma live_list_spec r u : In u (live_list r) <-> ringed_b r u = true.
Proof.
  unfold live_list. rewrite filter_In, nodup_In.
  split; [tauto|intro; split; [apply listed|auto]].
Qed.

Lemma live_list_nodup r : NoDup (live_list r).
Proof. apply NoDup_filter, NoDup_nodup. Qed.

Definition rate := natQ k.
Definition at_least_one (v : Stop) : @row Stop :=
  (fun u => if eq_dec v u then 1 else 0, -1).
Definition incoming_bound (v : Stop) : @row Stop :=
  (fun u => (if eq_dec v u then rate else 0) - natQ (count_occ eq_dec (into v) u), 0).
Definition drawer_rows (Ls : list Stop) :=
  map at_least_one Ls ++ map incoming_bound Ls.

Lemma sumQ_point Ls (x : Stop -> Q) a : NoDup Ls -> (~ In a Ls -> x a == 0) ->
  sumQ Ls (fun u => (if eq_dec a u then 1 else 0) * x u) == x a.
Proof.
  induction Ls as [|b Ls IH]; simpl; intros ND Z.
  - symmetry. apply Z. tauto.
  - inversion ND as [|? ? Nb ND']; subst. destruct (eq_dec a b) as [<-|D].
    + rewrite sumQ_zero; [ring|]. intros u U.
      destruct (eq_dec a u); [subst; contradiction|ring].
    + rewrite IH; [ring|exact ND'|]. intros N. apply Z. intros [E|E]; [congruence|tauto].
Qed.

Lemma sumQ_count Ls (x : Stop -> Q) l : NoDup Ls -> (forall u, ~ In u Ls -> x u == 0) ->
  sumQ Ls (fun u => natQ (count_occ eq_dec l u) * x u) == sumQ l x.
Proof.
  intros ND Z. induction l as [|a l IH]; simpl.
  - apply sumQ_zero. intros u _. unfold natQ. simpl. ring.
  - rewrite (sumQ_ext Ls _ (fun u => natQ (count_occ eq_dec l u) * x u +
                                     (if eq_dec a u then 1 else 0) * x u)).
    + rewrite sumQ_plus, IH, sumQ_point; [ring|exact ND|apply Z].
    + intros u _. destruct (eq_dec a u); [rewrite natQ_S; ring|ring].
Qed.

Lemma holds_at_least_one Ls x v : NoDup Ls -> (forall u, ~ In u Ls -> x u == 0) ->
  (holds Ls x (at_least_one v) <-> 1 <= x v).
Proof.
  intros ND Z. unfold holds, at_least_one; simpl.
  rewrite sumQ_point; [|exact ND|apply Z]. split; intro; lra.
Qed.

Lemma holds_incoming Ls x v : NoDup Ls -> (forall u, ~ In u Ls -> x u == 0) ->
  (holds Ls x (incoming_bound v) <-> sumQ (into v) x <= rate * x v).
Proof.
  intros ND Z. unfold holds, incoming_bound; simpl.
  rewrite (sumQ_ext Ls _ (fun u => rate * ((if eq_dec v u then 1 else 0) * x u) +
                                   (-1) * (natQ (count_occ eq_dec (into v) u) * x u))).
  - rewrite sumQ_plus, !sumQ_scale, sumQ_point, sumQ_count; auto. split; intro; lra.
  - intros u _. destruct (eq_dec v u); ring.
Qed.

Lemma natQ_arrivals (w : counts) l : natQ (arrivals w l) == sumQ l (fun u => natQ (w u)).
Proof. induction l; simpl; [reflexivity|rewrite natQ_add, IHl; reflexivity]. Qed.

Definition restrict (Ls : list Stop) (x : Stop -> Q) : Stop -> Q :=
  fun u => if in_dec eq_dec u Ls then x u else 0.

Definition common_den (Ls : list Stop) (y : Stop -> Q) : BinNums.positive :=
  fold_right (fun u p => (Qden (y u) * p)%positive) 1%positive Ls.

Lemma den_divides Ls y u : In u Ls -> (Zpos (Qden (y u)) | Zpos (common_den Ls y))%Z.
Proof.
  induction Ls as [|a Ls IH]; simpl; [tauto|]. intros [<-|I]; rewrite Pos2Z.inj_mul.
  - apply Z.divide_mul_l, Z.divide_refl.
  - apply Z.divide_mul_r, IH, I.
Qed.

Definition scaled Ls (y : Stop -> Q) u : Z :=
  (Qnum (y u) * (Zpos (common_den Ls y) / Zpos (Qden (y u))))%Z.

Lemma scaled_spec Ls y u : In u Ls \/ y u = 0 ->
  inject_Z (scaled Ls y u) == y u * inject_Z (Zpos (common_den Ls y)).
Proof.
  unfold scaled. intros [I|E].
  - destruct (den_divides Ls y u I) as [m E]. rewrite E, Z.div_mul by lia.
    unfold Qeq, Qmult, inject_Z; simpl. rewrite Pos.mul_1_r. ring.
  - rewrite E. unfold Qeq; simpl. reflexivity.
Qed.

Lemma weights_iff_rational r :
  (exists weights : counts, (forall v, ringed_b r v = true <-> (0 < weights v)%nat) /\
      (forall v, (arrivals weights (into v) <= k * weights v)%nat)) <->
  (exists x : Stop -> Q, forall q, In q (drawer_rows (live_list r)) ->
      holds (live_list r) x q).
Proof.
  pose proof (live_list_nodup r) as ND. split.
  - intros [w [L C]]. exists (fun u => natQ (w u)).
    assert (Z : forall u, ~ In u (live_list r) -> natQ (w u) == 0).
    { intros u N. rewrite live_list_spec, L in N. replace (w u) with 0%nat by lia.
      reflexivity. }
    intros q Q. unfold drawer_rows in Q. apply in_app_or in Q as [Q|Q];
      apply in_map_iff in Q as [v [<- V]].
    + apply holds_at_least_one; [exact ND|exact Z|].
      apply live_list_spec, L in V. apply (natQ_le 1). lia.
    + apply holds_incoming; [exact ND|exact Z|].
      unfold rate. rewrite <- natQ_arrivals, <- natQ_mul. apply natQ_le, C.
  - intros [x H]. set (Ls := live_list r) in *. set (y := restrict Ls x).
    assert (Zy : forall u, ~ In u Ls -> y u == 0).
    { intros u N. unfold y, restrict. destruct (in_dec eq_dec u Ls); [contradiction|reflexivity]. }
    assert (Hy : forall q, In q (drawer_rows Ls) -> holds Ls y q).
    { intros q Q. specialize (H q Q). unfold holds in *.
      rewrite (sumQ_ext Ls _ (fun u => fst q u * x u)); [exact H|].
      intros u U. unfold y, restrict. destruct (in_dec eq_dec u Ls); [reflexivity|contradiction]. }
    assert (One : forall v, In v Ls -> 1 <= y v).
    { intros v V. apply (holds_at_least_one Ls y v ND Zy). apply Hy.
      unfold drawer_rows. apply in_or_app. left. now apply in_map. }
    assert (Inc : forall v, In v Ls -> sumQ (into v) y <= rate * y v).
    { intros v V. apply (holds_incoming Ls y v ND Zy). apply Hy.
      unfold drawer_rows. apply in_or_app. right. now apply in_map. }
    set (D := inject_Z (Zpos (common_den Ls y))).
    assert (D1 : 1 <= D) by (unfold D, Qle; simpl; lia).
    assert (Alt : forall u, In u Ls \/ y u = 0).
    { intros u. unfold y, restrict. destruct (in_dec eq_dec u Ls); auto. }
    assert (Sc : forall u, inject_Z (scaled Ls y u) == y u * D)
      by (intro u; apply scaled_spec, Alt).
    assert (Nonneg : forall u, (0 <= scaled Ls y u)%Z).
    { intros u. rewrite Zle_Qle, Sc. change (inject_Z 0) with 0. destruct (Alt u) as [I|E].
      - pose proof (One u I). apply Qmult_le_0_compat; lra.
      - rewrite E. lra. }
    (* SAFE: Nonneg shows every scaled value is at least zero, and
       Z2Nat.id returns it unchanged in Wq. *)
    set (w := fun u => Z.to_nat (scaled Ls y u)).
    assert (Wq : forall u, natQ (w u) == y u * D).
    { intros u. unfold natQ, w. rewrite Z2Nat.id by apply Nonneg. apply Sc. }
    assert (Off : forall u, ~ In u Ls -> w u = 0%nat).
    { intros u N. assert (P : natQ (w u) <= natQ 0)
        by (rewrite Wq, (Zy u N); change (natQ 0) with 0; lra).
      apply natQ_le in P. lia. }
    exists w. split.
    + intros v. rewrite <- live_list_spec. fold Ls. split.
      * intros V. assert (P : 1 <= natQ (w v))
          by (rewrite Wq; pose proof (One v V); nra).
        apply (natQ_le 1) in P. lia.
      * intros P. destruct (in_dec eq_dec v Ls) as [I|N]; [exact I|].
        rewrite Off in P by exact N. lia.
    + intros v. destruct (in_dec eq_dec v Ls) as [V|N].
      * apply natQ_le. rewrite natQ_arrivals, natQ_mul.
        rewrite (sumQ_ext (into v) _ (fun u => D * y u)) by (intros u _; rewrite Wq; ring).
        rewrite sumQ_scale. unfold rate in Inc. specialize (Inc v V). rewrite Wq.
        assert (P : D * sumQ (into v) y <= D * (natQ k * y v))
          by (apply Qmult_le_l; lra).
        lra.
      * rewrite arrivals_zero; [lia|]. intros u U.
        destruct (in_dec eq_dec u Ls) as [I|NI]; [|now apply Off].
        exfalso. apply N. unfold Ls. apply live_list_spec, ringed_b_spec.
        eapply ring_closed; [exact U|]. apply ringed_b_spec, live_list_spec, I.
Qed.
End System.

(* Ring the stops, write the rational system, eliminate its unknowns. *)
Definition lasts_forever (r : counts) : bool :=
  feasible (live_list r) (drawer_rows (live_list r)).

Theorem lasts_forever_decides r :
  lasts_forever r = true <-> exists w, forall t v, run r t v <= w.
Proof.
  unfold lasts_forever. rewrite (feasible_correct eq_dec) by apply live_list_nodup.
  rewrite <- weights_iff_rational. symmetry. apply bounded_iff_live_weights.
Qed.

End Board.

(* The two boards of the page, decided by ringing, writing the rational
   system and eliminating. BEFORE is false and AFTER is true. *)
Definition lamp_dec (x y : bool) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition from_before (b : bool) := if b then 0 else 1.
Definition crossing (b : bool) : list bool := if b then [false; true] else [false].
Definition latch (b : bool) : list bool := if b then [false; true; true] else [false].

Lemma crossing_decided :
  map (fun K => lasts_forever crossing K lamp_dec [false; true] from_before) [1; 2; 3]
  = [false; true; true].
Proof. vm_compute. reflexivity. Qed.

Lemma latch_decided :
  map (fun K => lasts_forever latch K lamp_dec [false; true] from_before) [1; 2; 3; 4]
  = [false; false; true; true].
Proof. vm_compute. reflexivity. Qed.
End ReusableDrawer.
Print Assumptions ReusableDrawer.least_room_at_each_tick.
Print Assumptions ReusableDrawer.covers_every_tick.
Print Assumptions ReusableDrawer.cycle_totals_cover.
Print Assumptions ReusableDrawer.numbered_arrival_fits.
Print Assumptions ReusableDrawer.bounded_exactly_when_eventually_covered.
Print Assumptions ReusableDrawer.persistent_weights_test.
Print Assumptions ReusableDrawer.one_extra_arrow.
Print Assumptions ReusableDrawer.latch_lossless.
Print Assumptions ReusableDrawer.latch_pairs.
Print Assumptions ReusableDrawer.latch_triples.
Print Assumptions ReusableDrawer.feasible_correct.
Print Assumptions ReusableDrawer.support_is_walks.
Print Assumptions ReusableDrawer.off_ring_empty.
Print Assumptions ReusableDrawer.ring_lights_late.
Print Assumptions ReusableDrawer.ring_closed.
Print Assumptions ReusableDrawer.ringed_iff_lights_late.
Print Assumptions ReusableDrawer.ringed_b_spec.
Print Assumptions ReusableDrawer.ringed_weights_test.
Print Assumptions ReusableDrawer.weights_iff_rational.
Print Assumptions ReusableDrawer.lasts_forever_decides.
