(* SCOPE NOTE: standalone proof scope. For Claim 63f a board may be drawn on
   the fly: each stop lists its outgoing arrows when the clerk reaches it.
   The machine below supplies a step rule and a halting test; nothing here
   proves that halting is undecidable, which is Turing's cited theorem. *)
(* The drawer test fails on boards drawn on the fly: a computable board for
   each machine needs a bounded drawer exactly when the machine never halts. *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Module DrawerHalting.
Definition rounded_room arrivals k := (arrivals + (k - 1)) / k.

Lemma rounded_room_spec a k w : 0 < k ->
  (rounded_room a k <= w <-> a <= k * w).
Proof.
  intros H. unfold rounded_room.
  pose proof (Nat.div_mod (a+(k-1)) k ltac:(lia)).
  pose proof (Nat.mod_upper_bound (a+(k-1)) k ltac:(lia)). split; nia.
Qed.

Lemma rounded_zero k : 0 < k -> rounded_room 0 k = 0.
Proof. intros K. pose proof (proj2 (rounded_room_spec 0 k 0 K) ltac:(lia)). lia. Qed.

Lemma rounded_one k : 0 < k -> rounded_room 1 k = 1.
Proof.
  intros K. pose proof (proj2 (rounded_room_spec 1 k 1 K) ltac:(lia)).
  pose proof (proj1 (rounded_room_spec 1 k _ K) (Nat.le_refl _)). nia.
Qed.

Lemma one_more k x : 0 < k -> 0 < x -> x < rounded_room (S k * x) k.
Proof.
  intros K X. destruct (Nat.lt_ge_cases x (rounded_room (S k * x) k)); auto.
  apply (proj1 (rounded_room_spec _ _ _ K)) in H. nia.
Qed.

(* A board drawn on the fly: out lists the arrows leaving a stop, repeated
   arrows included. The occupied stops at a tick are listed once each; the
   count at a stop is the rounded share of its arrivals, as in the finite
   board of ch16_reusable_drawer.v. *)
Section OnTheFly.
Context {Stop : Type}.
Variable eq_dec : forall x y : Stop, {x = y} + {x <> y}.
Variable out : Stop -> list Stop.
Variable start : Stop.
Variable k : nat.
Hypothesis positive : 0 < k.

Fixpoint sumN (l : list Stop) (f : Stop -> nat) : nat :=
  match l with [] => 0 | u :: l => f u + sumN l f end.

Fixpoint fly (t : nat) : list Stop * (Stop -> nat) :=
  match t with
  | 0 => ([start], fun v => if eq_dec start v then 1 else 0)
  | S t => let (occupied, c) := fly t in
      (nodup eq_dec (flat_map out occupied),
       fun v => rounded_room (sumN occupied (fun u => count_occ eq_dec (out u) v * c u)) k)
  end.

Lemma fly_S t : fly (S t) = let (occupied, c) := fly t in
  (nodup eq_dec (flat_map out occupied),
   fun v => rounded_room (sumN occupied (fun u => count_occ eq_dec (out u) v * c u)) k).
Proof. reflexivity. Qed.

Definition drawer t v := snd (fly t) v.
Definition drawer_bounded := exists w, forall t v, drawer t v <= w.

Lemma sumN_zero l f : (forall u, In u l -> f u = 0) -> sumN l f = 0.
Proof. induction l; simpl; intros H; auto. rewrite H, IHl; auto. Qed.

Lemma sumN_pos l f : 0 < sumN l f <-> exists u, In u l /\ 0 < f u.
Proof.
  induction l as [|a l IH]; simpl; [split; [lia|intros [u [[] _]]]|].
  split.
  - intros H. destruct (Nat.eq_dec (f a) 0).
    + destruct (proj1 IH ltac:(lia)) as [u [U P]]. eauto.
    + exists a. split; [auto|lia].
  - intros [u [[<-|U] P]]; [lia|]. assert (0 < sumN l f) by (apply IH; eauto). lia.
Qed.

(* The listed stops are distinct and include every stop with a positive
   count, so each arrival is counted exactly once. *)
Theorem fly_lists_occupied t :
  NoDup (fst (fly t)) /\ forall v, 0 < drawer t v -> In v (fst (fly t)).
Proof.
  unfold drawer. induction t as [|t [ND IN]]; simpl.
  - split; [constructor; [tauto|constructor]|].
    intros v. destruct (eq_dec start v); [auto|lia].
  - destruct (fly t) as [occ c]. simpl in *. split; [apply NoDup_nodup|].
    intros v P. apply nodup_In, in_flat_map.
    assert (A : 0 < sumN occ (fun u => count_occ eq_dec (out u) v * c u)).
    { destruct (Nat.eq_dec (sumN occ (fun u => count_occ eq_dec (out u) v * c u)) 0)
        as [Z|]; [rewrite Z, rounded_zero in P by exact positive; lia|lia]. }
    apply sumN_pos in A as [u [U A]]. exists u. split; [exact U|].
    apply count_occ_In with (eq_dec := eq_dec). nia.
Qed.
End OnTheFly.

(* A deterministic machine: a step rule and a halting test on configurations. *)
Section Machine.
Context {Config : Type}.
Variable next : Config -> Config.
Variable halted : Config -> bool.
Variable init : Config.

Fixpoint config_at n := match n with 0 => init | S n => next (config_at n) end.
Definition halts := exists n, halted (config_at n) = true.

Definition stop_eq_dec : forall x y : option nat, {x = y} + {x <> y}.
Proof. decide equality. apply Nat.eq_dec. Defined.
Arguments stop_eq_dec : simpl never.

(* Stop Some n stands for step n of the run; None is the final lamp, with
   K + 1 differently labeled waiting arrows. *)
Definition machine_out (K : nat) (s : option nat) : list (option nat) :=
  match s with
  | Some n => if halted (config_at n) then [None] else [Some (S n)]
  | None => repeat None (S K)
  end.

Variable K : nat.
Hypothesis K_pos : 0 < K.

Definition board_drawer := drawer stop_eq_dec (machine_out K) (Some 0) K.
Definition board_bounded := drawer_bounded stop_eq_dec (machine_out K) (Some 0) K.

Lemma nodup_repeat a n : nodup stop_eq_dec (repeat a (S n)) = [a].
Proof.
  induction n as [|n IH]; [reflexivity|].
  change (nodup stop_eq_dec (a :: repeat a (S n)) = [a]).
  assert (U : forall l, nodup stop_eq_dec (a :: l) =
    if in_dec stop_eq_dec a l then nodup stop_eq_dec l else a :: nodup stop_eq_dec l)
    by reflexivity.
  rewrite U. destruct (in_dec stop_eq_dec a (repeat a (S n))) as [_|N]; [exact IH|].
  exfalso. apply N. left. reflexivity.
Qed.

Lemma count_repeat n : count_occ stop_eq_dec (repeat (@None nat) n) None = n.
Proof. induction n; simpl; [reflexivity|]. destruct (stop_eq_dec None None); congruence. Qed.

(* Before the halt the run is one path with one history. *)
Lemma single_path t : (forall n, n < t -> halted (config_at n) = false) ->
  fst (fly stop_eq_dec (machine_out K) (Some 0) K t) = [Some t] /\
  forall v, board_drawer t v = if stop_eq_dec (Some t) v then 1 else 0.
Proof.
  unfold board_drawer, drawer. induction t as [|t IH]; intros Before; [split; reflexivity|].
  destruct IH as [Occ Cnt]; [intros n N; apply Before; lia|].
  simpl. destruct (fly stop_eq_dec (machine_out K) (Some 0) K t) as [occ c].
  simpl in Occ, Cnt |- *. subst occ.
  cbn [flat_map sumN machine_out app]. rewrite (Before t ltac:(lia)).
  split; [reflexivity|]. intro v.
  rewrite Cnt. destruct (stop_eq_dec (Some t) (Some t)) as [_|]; [|congruence].
  destruct (stop_eq_dec (Some (S t)) v) as [<-|D].
  - simpl. destruct (stop_eq_dec (Some (S t)) (Some (S t))); [|congruence].
    apply rounded_one, K_pos.
  - simpl. destruct (stop_eq_dec (Some (S t)) v); [congruence|].
    apply rounded_zero, K_pos.
Qed.

Theorem never_halts_one_setting : ~ halts -> forall t v, board_drawer t v <= 1.
Proof.
  intros NH t v.
  assert (B : forall n, n < t -> halted (config_at n) = false).
  { intros n _. destruct (halted (config_at n)) eqn:E; [|reflexivity].
    exfalso. apply NH. now exists n. }
  rewrite (proj2 (single_path t B) v). destruct (stop_eq_dec (Some t) v); lia.
Qed.

Lemma least_halt : halts -> exists h, halted (config_at h) = true /\
  forall n, n < h -> halted (config_at n) = false.
Proof.
  intros [n H]. induction n as [n IH] using lt_wf_ind.
  destruct (existsb (fun m => halted (config_at m)) (seq 0 n)) eqn:E.
  - apply existsb_exists in E as [m [M Hm]]. apply in_seq in M.
    apply (IH m); [lia|exact Hm].
  - exists n. split; [exact H|]. intros m M.
    destruct (halted (config_at m)) eqn:Hm; [|reflexivity].
    assert (T : existsb (fun m => halted (config_at m)) (seq 0 n) = true)
      by (apply existsb_exists; exists m; split; [apply in_seq; lia|exact Hm]).
    congruence.
Qed.

(* After the halt only the final lamp is lit, and its count rises every tick. *)
Lemma after_halt h : halted (config_at h) = true ->
  (forall n, n < h -> halted (config_at n) = false) ->
  forall m, fst (fly stop_eq_dec (machine_out K) (Some 0) K (S h + m)) = [None] /\
            S m <= board_drawer (S h + m) None.
Proof.
  intros Hh Before m. unfold board_drawer, drawer. induction m as [|m [Occ Cnt]].
  - rewrite Nat.add_0_r. destruct (single_path h Before) as [Occ Cnt].
    unfold board_drawer, drawer in Cnt. rewrite fly_S.
    destruct (fly stop_eq_dec (machine_out K) (Some 0) K h) as [occ c].
    simpl in Occ, Cnt |- *. subst occ. cbn [flat_map sumN machine_out app].
    rewrite Hh. split; [reflexivity|]. cbn [count_occ].
    rewrite Cnt. destruct (stop_eq_dec (Some h) (Some h)); [|congruence].
    destruct (stop_eq_dec None None); [|congruence].
    rewrite rounded_one by exact K_pos. lia.
  - rewrite Nat.add_succ_r, fly_S.
    destruct (fly stop_eq_dec (machine_out K) (Some 0) K (S h + m)) as [occ c].
    simpl in Occ, Cnt |- *. subst occ. cbn [flat_map sumN machine_out]. split.
    + rewrite app_nil_r. apply nodup_repeat.
    + rewrite count_repeat, Nat.add_0_r.
      pose proof (one_more K (c None) K_pos ltac:(lia)). lia.
Qed.

Theorem halts_unbounded : halts -> forall w, exists t, w < board_drawer t None.
Proof.
  intros H w. destruct (least_halt H) as [h [Hh Before]].
  exists (S h + w). pose proof (proj2 (after_halt h Hh Before w)). lia.
Qed.

(* The page's reduction: the board's drawer is bounded exactly when the
   machine never halts, and then one setting suffices. *)
Theorem bounded_iff_never_halts : board_bounded <-> ~ halts.
Proof.
  split.
  - intros [w B] H. destruct (halts_unbounded H w) as [t T].
    specialize (B t None). unfold board_drawer in T. lia.
  - intros NH. exists 1. apply never_halts_one_setting, NH.
Qed.

(* Any test that answered the drawer question for every board of this kind
   would answer, for every machine, whether it runs forever. *)
Theorem drawer_test_answers_halting
    (test : (option nat -> list (option nat)) -> bool) :
  (forall out, test out = true <-> drawer_bounded stop_eq_dec out (Some 0) K) ->
  (test (machine_out K) = true <-> ~ halts) /\
  (halts -> test (machine_out K) = false).
Proof.
  intros T. assert (E : test (machine_out K) = true <-> ~ halts)
    by (rewrite T; apply bounded_iff_never_halts).
  split; [exact E|]. intros H. destruct (test (machine_out K)) eqn:F; [|reflexivity].
  exfalso. apply (proj1 E eq_refl), H.
Qed.
End Machine.

(* A Turing machine with a finite table and blank-filled tape. A missing
   table entry is the instruction to halt. Each entry reads
   ((state, symbol), (new state, written symbol, move right?)). *)
Record tape := { state : nat; left : list bool; head : bool; right : list bool }.
Definition table := list ((nat * bool) * (nat * bool * bool)).

Fixpoint lookup (tbl : table) q b : option (nat * bool * bool) :=
  match tbl with
  | [] => None
  | ((q', b'), act) :: tl => if (q =? q') && Bool.eqb b b' then Some act else lookup tl q b
  end.

Definition tm_halted (M : table) (c : tape) : bool :=
  match lookup M (state c) (head c) with None => true | Some _ => false end.

Definition tm_next (M : table) (c : tape) : tape :=
  match lookup M (state c) (head c) with
  | None => c
  | Some (q, w, true) =>
      {| state := q; left := w :: left c; head := hd false (right c); right := tl (right c) |}
  | Some (q, w, false) =>
      {| state := q; left := tl (left c); head := hd false (left c); right := w :: right c |}
  end.

Definition tm_start (input : list bool) : tape :=
  {| state := 0; left := []; head := hd false input; right := tl input |}.

(* The computable map from a machine and its input to a board. *)
Definition tm_board (M : table) (input : list bool) (K : nat) :=
  machine_out (tm_next M) (tm_halted M) (tm_start input) K.

Theorem tm_board_bounded_iff M input K : 0 < K ->
  (drawer_bounded stop_eq_dec (tm_board M input K) (Some 0) K <->
   ~ exists n, tm_halted M (config_at (tm_next M) (tm_start input) n) = true).
Proof. intros KP. apply (bounded_iff_never_halts (tm_next M) (tm_halted M) (tm_start input) K KP). Qed.

(* Two small runs: a machine that halts at once and one that walks right forever. *)
Example halting_machine_overflows :
  exists t, 3 < drawer stop_eq_dec (tm_board [] [] 2) (Some 0) 2 t None.
Proof. exists 5. vm_compute. lia. Qed.

Example walking_machine_one_setting : forall t v,
  drawer stop_eq_dec (tm_board [((0, false), (0, false, true))] [] 2) (Some 0) 2 t v <= 1.
Proof.
  apply (never_halts_one_setting _ _ _ 2 ltac:(lia)).
  intros [n H]. set (M := [((0, false), (0, false, true))]) in H.
  assert (E : forall n, let c := config_at (tm_next M) (tm_start []) n in
              state c = 0 /\ head c = false /\ right c = []).
  { induction n0 as [|n0 IH]; [repeat split|].
    cbv zeta in IH |- *. destruct IH as (S0 & H0 & R0).
    change (config_at (tm_next M) (tm_start []) (S n0))
      with (tm_next M (config_at (tm_next M) (tm_start []) n0)).
    destruct (config_at (tm_next M) (tm_start []) n0) as [q l b rr].
    simpl in S0, H0, R0. subst q b rr. repeat split. }
  destruct (E n) as (S0 & H0 & _). unfold tm_halted in H. rewrite S0, H0 in H.
  discriminate.
Qed.
End DrawerHalting.
Print Assumptions DrawerHalting.fly_lists_occupied.
Print Assumptions DrawerHalting.never_halts_one_setting.
Print Assumptions DrawerHalting.halts_unbounded.
Print Assumptions DrawerHalting.bounded_iff_never_halts.
Print Assumptions DrawerHalting.drawer_test_answers_halting.
Print Assumptions DrawerHalting.tm_board_bounded_iff.
