(* The register game with mixtures, as a Thiele machine.

   ch22_mixexact.v runs the game on a row of registers ([mstep], [run]).
   A register holds a sum of answers.  A step adds answer 1 into a
   register, adds answer k when some other register holds answer k - 1
   alone, adds one register into another, or erases a register for one
   mark.

   Here the row becomes one machine, with a record that is open or kept.
   Each free step names its register, so pressed twice it undoes itself.
   A step the game does not allow leaves the state alone.  Keep copies
   the answer at [target] into the record once a register holds it alone.
   An erasure costs one, Keep costs one and the other steps cost nothing.
   The reading is the record.

     mix_member           a member whenever some run holds the target.
     runs_are_machine_runs, machine_runs_are_runs
                          every run of the game is a run of the machine
                          with the same bill, and every run of the machine
                          is a run of the game with no larger bill.
     mix_keeping_costs    the kernel's floor on this machine.
     mix_ceiling, mix_attained
                          the game's wall bounds every sum of registers by
                          the total price, and a run attains it.
     keep_ceiling, keep_attained
                          the same wall, one mark lower, bounds the answers
                          a run can keep, and a run attains it.
     keep_merges_by_the_root, erase_merges
                          the two priced moves send two states to one.
     free_move_undone, free_keeps_apart
                          a free move pressed twice restores the row, so it
                          sends no two rows to one.
     mix_every_kept_reading_is_paid
                          for any reading of the whole state that never
                          falls, a move that raises it has price at least
                          one.  The free moves are ruled out by
                          Root.no_return.
     timed_runs_are_free_runs, free_runs_are_timed
                          the timed game without register sums is the set
                          of free runs that use the first two kinds of step.
     first_arrival_is_the_shortest_free_run
                          a first arrival time is the least number of
                          instructions of such a run.
     the_89_move_run      five registers hold answer 29 after 89 free
                          instructions.  RootMixFive.v adds that no
                          shorter such run does. *)
From Coq Require Import NArith List Arith Lia Bool PeanoNat.
Require Import ch22_mixexact.
From Kernel Require Import AxCore AxMerge AxThiele.
Require Root.
Import ListNotations.
Local Open Scope nat_scope.

Inductive minstr : Type :=
| First (i : nat) | Next (i k : nat) | Add (i j : nat) | Erase (i : nat) | Keep.

(* Apply [f] to register [i]. *)
Fixpoint upd (i : nat) (f : N -> N) (R : list N) {struct R} : list N :=
  match R with
  | [] => []
  | r :: B => match i with 0 => f r :: B | S i' => r :: upd i' f B end
  end.

(* The registers other than register [i]. *)
Fixpoint others (i : nat) (R : list N) {struct R} : list N :=
  match R with
  | [] => []
  | r :: B => match i with 0 => B | S i' => r :: others i' B end
  end.

Definition holds (v : N) (R : list N) : bool := existsb (N.eqb v) R.

Lemma holds_spec v R : holds v R = true <-> In v R.
Proof.
  unfold holds. rewrite existsb_exists. split.
  - intros (x & hx & ex). apply N.eqb_eq in ex. subst x. exact hx.
  - intro h. exists v. split; [exact h | apply N.eqb_refl].
Qed.

Lemma upd_mid A r B f : upd (length A) f (A ++ r :: B) = A ++ f r :: B.
Proof. induction A as [|a A IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma others_mid A (r : N) B : others (length A) (A ++ r :: B) = A ++ B.
Proof. induction A as [|a A IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma split_at i (R : list N) : i < length R ->
  exists A r B, R = A ++ r :: B /\ length A = i.
Proof.
  revert i. induction R as [|r B IH]; intros i lt; simpl in lt; [lia|].
  destruct i as [|i].
  - exists [], r, B. split; reflexivity.
  - destruct (IH i ltac:(lia)) as (A & r0 & B0 & E1 & E2).
    exists (r :: A), r0, B0. simpl. rewrite <- E1, E2. split; reflexivity.
Qed.

Lemma upd_out i f (R : list N) : length R <= i -> upd i f R = R.
Proof.
  revert i. induction R as [|r B IH]; intros i le; simpl in *; [reflexivity|].
  destruct i; [lia|]. rewrite IH by lia. reflexivity.
Qed.

Lemma upd_upd i f g R : upd i f (upd i g R) = upd i (fun r => f (g r)) R.
Proof.
  revert i. induction R as [|r B IH]; intro i; simpl; [reflexivity|].
  destruct i; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma upd_same i f R : (forall r, f r = r) -> upd i f R = R.
Proof.
  intro id. revert i. induction R as [|r B IH]; intro i; simpl; [reflexivity|].
  destruct i; [rewrite id | rewrite IH]; reflexivity.
Qed.

Lemma others_upd i f R : others i (upd i f R) = others i R.
Proof.
  revert i. induction R as [|r B IH]; intro i; simpl; [reflexivity|].
  destruct i; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma nth_upd_other i j f R d : i <> j -> nth j (upd i f R) d = nth j R d.
Proof.
  revert i j. induction R as [|r B IH]; intros i j ne; simpl; [reflexivity|].
  destruct i, j; simpl; try reflexivity; [lia | apply IH; lia].
Qed.

Lemma nth_upd_same i f R d : i < length R -> nth i (upd i f R) d = f (nth i R d).
Proof.
  revert i. induction R as [|r B IH]; intros i lt; simpl in *; [lia|].
  destruct i; simpl; [reflexivity | apply IH; lia].
Qed.

Lemma nth_others i j (R : list N) d : i <> j -> j < length R ->
  In (nth j R d) (others i R).
Proof.
  revert i j. induction R as [|r B IH]; intros i j ne lt; simpl in *; [lia|].
  destruct i, j; simpl.
  - lia.
  - apply nth_In. lia.
  - left. reflexivity.
  - right. apply IH; lia.
Qed.

Lemma source_index A (r : N) B r' : In r' (A ++ B) ->
  exists j, j <> length A /\ nth j (A ++ r :: B) 0%N = r'.
Proof.
  intro hin. apply in_app_or in hin. destruct hin as [ha|hb].
  - destruct (In_nth A r' 0%N ha) as (p & lt & E). exists p. split; [lia|].
    rewrite app_nth1 by exact lt. exact E.
  - destruct (In_nth B r' 0%N hb) as (q & lt & E). exists (length A + S q). split; [lia|].
    rewrite app_nth2 by lia. replace (length A + S q - length A) with (S q) by lia. exact E.
Qed.

Lemma xor_twice a r : N.lxor (N.lxor r a) a = r.
Proof. rewrite N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_r. reflexivity. Qed.

Lemma kept_not_below_open : ~ bp_le two_pre true false.
Proof. intro le. pose proof (proj1 (two_le _ _) le eq_refl). discriminate. Qed.

Section Mix.
Variable target : nat.

Definition board (R : list N) (x : minstr) : list N :=
  match x with
  | First i => upd i (fun r => N.lxor r (e 1)) R
  | Next i k => if (2 <=? k) && holds (e (k - 1)) (others i R)
                then upd i (fun r => N.lxor r (e k)) R else R
  | Add i j => if i =? j then R else upd i (fun r => N.lxor r (nth j R 0%N)) R
  | Erase i => upd i (fun _ => 0%N) R
  | Keep => R
  end.

Definition mix_step (s : list N * bool) (x : minstr) : list N * bool :=
  match x with
  | Keep => if holds (e target) (fst s) then (fst s, true) else s
  | _ => (board (fst s) x, snd s)
  end.

Definition mix_cost (x : minstr) : nat :=
  match x with Erase _ => 1 | Keep => 1 | _ => 0 end.

Definition mix : AxSys bool two_pre :=
  mk_axsys bool two_pre (list N * bool) minstr mix_step mix_cost snd.

Definition mix_start (n : nat) (s : list N * bool) : Prop := s = (repeat 0%N n, false).

Lemma keep_dec (x : minstr) : {x = Keep} + {x <> Keep}.
Proof. destruct x; (left; reflexivity) || (right; discriminate). Qed.

Lemma board_step R r x : x <> Keep -> mix_step (R, r) x = (board R x, r).
Proof. intro nk. destruct x; try reflexivity. exfalso. apply nk. reflexivity. Qed.

Lemma keep_in R r : In (e target) R -> mix_step (R, r) Keep = (R, true).
Proof.
  intro hin. unfold mix_step. cbn [fst]. rewrite (proj2 (holds_spec _ _) hin). reflexivity.
Qed.

Lemma keep_out R r : holds (e target) R = false -> mix_step (R, r) Keep = (R, r).
Proof. intro no. unfold mix_step. cbn [fst]. rewrite no. reflexivity. Qed.

(* The game's steps and the machine's instructions. *)
Lemma mstep_instr R R' w : mstep R R' w ->
  exists x, x <> Keep /\ board R x = R' /\ mix_cost x = w.
Proof.
  intro h. destruct h as [A r B|A r B k hk hin|A r B r' hin|A r B].
  - exists (First (length A)). split; [discriminate|]. split; [|reflexivity].
    unfold board. exact (upd_mid A r B (fun r0 => N.lxor r0 (e 1))).
  - exists (Next (length A) k). split; [discriminate|]. split; [|reflexivity].
    unfold board.
    rewrite others_mid, (proj2 (Nat.leb_le 2 k) hk), (proj2 (holds_spec _ _) hin).
    exact (upd_mid A r B (fun r0 => N.lxor r0 (e k))).
  - destruct (source_index A r B r' hin) as (j & ne & E).
    exists (Add (length A) j). split; [discriminate|]. split; [|reflexivity].
    unfold board. rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym ne)), E.
    exact (upd_mid A r B (fun r0 => N.lxor r0 r')).
  - exists (Erase (length A)). split; [discriminate|]. split; [|reflexivity].
    unfold board. exact (upd_mid A r B (fun _ => 0%N)).
Qed.

Lemma instr_mstep R x : x <> Keep ->
  board R x = R \/ mstep R (board R x) (mix_cost x).
Proof.
  intro nk. destruct x as [i|i k|i j|i|]; [| | | |congruence]; unfold board, mix_cost.
  - destruct (Nat.lt_ge_cases i (length R)) as [lt|ge]; [|left; apply upd_out; exact ge].
    destruct (split_at i R lt) as (A & r & B & -> & <-). right.
    rewrite upd_mid. apply ms_first.
  - destruct ((2 <=? k) && holds (e (k - 1)) (others i R)) eqn:gate; [|left; reflexivity].
    apply andb_true_iff in gate. destruct gate as [hk hin].
    apply Nat.leb_le in hk. apply holds_spec in hin.
    destruct (Nat.lt_ge_cases i (length R)) as [lt|ge]; [|left; apply upd_out; exact ge].
    destruct (split_at i R lt) as (A & r & B & -> & <-). right.
    rewrite others_mid in hin. rewrite upd_mid. apply ms_next; assumption.
  - destruct (i =? j) eqn:same; [left; reflexivity|]. apply Nat.eqb_neq in same.
    destruct (Nat.lt_ge_cases i (length R)) as [lt|ge]; [|left; apply upd_out; exact ge].
    destruct (Nat.lt_ge_cases j (length R)) as [ltj|gej].
    + pose proof (nth_others i j R 0%N same ltj) as hin.
      destruct (split_at i R lt) as (A & r & B & -> & <-). right.
      rewrite others_mid in hin. rewrite upd_mid. apply ms_add. exact hin.
    + left. rewrite (nth_overflow R 0%N gej). apply upd_same. intro r. apply N.lxor_0_r.
  - destruct (Nat.lt_ge_cases i (length R)) as [lt|ge]; [|left; apply upd_out; exact ge].
    destruct (split_at i R lt) as (A & r & B & -> & <-). right.
    rewrite upd_mid. apply ms_erase.
Qed.

Theorem runs_are_machine_runs n M R : run n M R -> forall r,
  exists tr, ax_run (X:=mix) tr (repeat 0%N n, r) = (R, r) /\ ax_total (X:=mix) tr = M.
Proof.
  intro h. induction h as [|m w R R' hr IH hs]; intro r.
  - exists []. split; reflexivity.
  - destruct (IH r) as (tr & hrun & bill).
    destruct (mstep_instr _ _ _ hs) as (x & nk & hb & hc).
    exists (tr ++ [x]). rewrite ax_run_app, ax_total_app, hrun, bill. split.
    + change (mix_step (R, r) x = (R', r)). rewrite (board_step R r x nk), hb. reflexivity.
    + change (m + (mix_cost x + 0) = m + w). rewrite hc. lia.
Qed.

Theorem machine_runs_are_runs n tr : forall M0 R0 r R r2, run n M0 R0 ->
  ax_run (X:=mix) tr (R0, r) = (R, r2) ->
  exists M, run n M R /\ M <= M0 + ax_total (X:=mix) tr.
Proof.
  induction tr as [|x tr IH]; intros M0 R0 r R r2 hr hrun.
  - simpl in hrun. injection hrun as <- <-. exists M0. split; [exact hr | simpl; lia].
  - change (ax_run (X:=mix) tr (mix_step (R0, r) x) = (R, r2)) in hrun.
    change (ax_total (X:=mix) (x :: tr)) with (mix_cost x + ax_total (X:=mix) tr).
    destruct (keep_dec x) as [->|nk].
    + assert (K : exists r', mix_step (R0, r) Keep = (R0, r')).
      { destruct (holds (e target) R0) eqn:h.
        - exists true. apply keep_in, holds_spec, h.
        - exists r. apply keep_out, h. }
      destruct K as (r' & K). rewrite K in hrun.
      destruct (IH _ _ _ _ _ hr hrun) as (M & hM & le). exists M. split; [exact hM | lia].
    + rewrite (board_step R0 r x nk) in hrun.
      destruct (instr_mstep R0 x nk) as [idle|st].
      * rewrite idle in hrun.
        destruct (IH _ _ _ _ _ hr hrun) as (M & hM & le). exists M. split; [exact hM | lia].
      * destruct (IH _ _ _ _ _ (run_step n M0 (mix_cost x) R0 _ hr st) hrun) as (M & hM & le).
        exists M. split; [exact hM | lia].
Qed.

(* Membership. *)
Lemma mix_toll : ax_a2 (X:=mix).
Proof.
  intros [R r] x ex. change (mix_cost x >= 1).
  destruct (keep_dec x) as [->|nk]; [unfold mix_cost; lia|].
  destruct (mix_cost x) eqn:c; [|lia]. exfalso. apply ex.
  change (bp_le two_pre (snd (mix_step (R, r) x)) r).
  rewrite (board_step R r x nk). apply bp_le_refl.
Qed.

Lemma mix_grows : ax_grows (X:=mix).
Proof.
  intros [R r] x. change (bp_le two_pre r (snd (mix_step (R, r) x))).
  destruct (keep_dec x) as [->|nk]; [|rewrite (board_step R r x nk); apply bp_le_refl].
  destruct (holds (e target) R) eqn:h.
  - rewrite (keep_in R r (proj1 (holds_spec _ _) h)). apply two_le. auto.
  - rewrite (keep_out R r h). apply bp_le_refl.
Qed.

Theorem mix_member n :
  (exists M R, run n M R /\ In (e target) R) -> ax_thiele mix (mix_start n).
Proof.
  intros (M & R & hr & here).
  split; [exact mix_toll|]. split; [exact mix_grows|].
  destruct (runs_are_machine_runs n M R hr false) as (tr & hrun & _).
  exists (repeat 0%N n, false), (tr ++ [Keep]). split; [reflexivity|].
  rewrite ax_run_app, hrun.
  change (~ bp_le two_pre (snd (mix_step (R, false) Keep)) false).
  rewrite (keep_in R false here). exact kept_not_below_open.
Qed.

Theorem mix_keeping_costs tr R R2 :
  ax_run (X:=mix) tr (R, false) = (R2, true) -> ax_total (X:=mix) tr >= 1.
Proof.
  intro hrun.
  apply (proj2 (@ax_floor_iff_a2 bool two_pre mix) mix_toll tr (R, false)).
  rewrite hrun. exact kept_not_below_open.
Qed.

(* The wall, as a bound on the total price. *)
Theorem mix_ceiling s tr R r k :
  ax_run (X:=mix) tr (repeat 0%N (S (S s)), false) = (R, r) -> span R (e k) ->
  k <= wall s (ax_total (X:=mix) tr).
Proof.
  intros hrun hs.
  destruct (machine_runs_are_runs (S (S s)) tr 0 _ false R r (run_start _) hrun)
    as (M & hM & le).
  apply (machine_wall_with_at_most_M_erasures s (ax_total (X:=mix) tr) M R k);
    [lia | exact hM | exact hs].
Qed.

Theorem mix_attained s M : exists tr R,
  ax_run (X:=mix) tr (repeat 0%N (S (S s)), false) = (R, false) /\
  In (e (wall s M)) R /\ ax_total (X:=mix) tr = M.
Proof.
  destruct (the_mixing_wall_is_reached s M) as (R & hr & hin).
  destruct (runs_are_machine_runs _ _ _ hr false) as (tr & hrun & bill).
  exists tr, R. split; [exact hrun|]. split; [exact hin | exact bill].
Qed.

(* Keeping the answer: the toll for the record and the game's marks. *)
Lemma keep_from n tr : forall M0 R0 R2, run n M0 R0 ->
  ax_run (X:=mix) tr (R0, false) = (R2, true) ->
  exists M R, run n M R /\ In (e target) R /\ M + 1 <= M0 + ax_total (X:=mix) tr.
Proof.
  induction tr as [|x tr IH]; intros M0 R0 R2 hr hrun.
  - simpl in hrun. discriminate hrun.
  - change (ax_run (X:=mix) tr (mix_step (R0, false) x) = (R2, true)) in hrun.
    change (ax_total (X:=mix) (x :: tr)) with (mix_cost x + ax_total (X:=mix) tr).
    destruct (keep_dec x) as [->|nk].
    + change (mix_cost Keep) with 1. destruct (holds (e target) R0) eqn:h.
      * exists M0, R0. split; [exact hr|]. split; [apply holds_spec; exact h | lia].
      * rewrite (keep_out R0 false h) in hrun.
        destruct (IH _ _ _ hr hrun) as (M & R & a & b & c).
        exists M, R. split; [exact a|]. split; [exact b | lia].
    + rewrite (board_step R0 false x nk) in hrun.
      destruct (instr_mstep R0 x nk) as [idle|st].
      * rewrite idle in hrun.
        destruct (IH _ _ _ hr hrun) as (M & R & a & b & c).
        exists M, R. split; [exact a|]. split; [exact b | lia].
      * destruct (IH _ _ _ (run_step n M0 (mix_cost x) R0 _ hr st) hrun) as (M & R & a & b & c).
        exists M, R. split; [exact a|]. split; [exact b | lia].
Qed.

Theorem keep_ceiling s tr R :
  ax_run (X:=mix) tr (repeat 0%N (S (S s)), false) = (R, true) ->
  1 <= ax_total (X:=mix) tr /\ target <= wall s (ax_total (X:=mix) tr - 1).
Proof.
  intro hrun.
  destruct (keep_from (S (S s)) tr 0 _ R (run_start _) hrun) as (M & R' & a & b & c).
  split; [lia|].
  apply (machine_wall_with_at_most_M_erasures s (ax_total (X:=mix) tr - 1) M R' target);
    [lia | exact a | apply span_in; exact b].
Qed.

Theorem keep_attained s M : target = wall s M -> exists tr R,
  ax_run (X:=mix) tr (repeat 0%N (S (S s)), false) = (R, true) /\
  ax_total (X:=mix) tr = M + 1.
Proof.
  intro at_wall. destruct (mix_attained s M) as (tr & R & hrun & hin & bill).
  exists (tr ++ [Keep]), R. rewrite ax_run_app, ax_total_app, hrun, bill. split.
  - change (mix_step (R, false) Keep = (R, true)). apply keep_in. rewrite at_wall. exact hin.
  - reflexivity.
Qed.

(* Where the priced moves merge. *)
Theorem keep_merges_by_the_root R : In (e target) R ->
  ~ Root.keeps_apart mix [(R, false); (R, true)] Keep.
Proof.
  intro hin.
  apply (Root.raise_merges mix [(R, false); (R, true)] (R, false) Keep mix_grows).
  - constructor; [simpl; intros [E|[]]; discriminate|].
    constructor; [simpl; tauto | constructor].
  - intros s [<-|[<-|[]]].
    + change (In (mix_step (R, false) Keep) [(R, false); (R, true)]).
      rewrite (keep_in R false hin). right; left; reflexivity.
    + change (In (mix_step (R, true) Keep) [(R, false); (R, true)]).
      rewrite (keep_in R true hin). right; left; reflexivity.
  - left. reflexivity.
  - change (~ bp_le two_pre (snd (mix_step (R, false) Keep)) false).
    rewrite (keep_in R false hin). exact kept_not_below_open.
Qed.

Theorem erase_merges i R : i < length R -> nth i R 0%N <> 0%N ->
  R <> board R (Erase i) /\ board R (Erase i) = board (board R (Erase i)) (Erase i).
Proof.
  intros lt nz. unfold board. split.
  - intro E. apply nz. rewrite E. exact (nth_upd_same i (fun _ => 0%N) R 0%N lt).
  - rewrite upd_upd. reflexivity.
Qed.

(* The free moves. *)
Theorem free_move_undone R x : mix_cost x = 0 -> board (board R x) x = R.
Proof.
  intro free. destruct x as [i|i k|i j|i|]; try discriminate free; unfold board.
  - rewrite upd_upd. apply upd_same. intro r. apply xor_twice.
  - destruct ((2 <=? k) && holds (e (k - 1)) (others i R)) eqn:gate.
    + rewrite others_upd, gate, upd_upd. apply upd_same. intro r. apply xor_twice.
    + rewrite gate. reflexivity.
  - destruct (i =? j) eqn:same; [reflexivity|]. apply Nat.eqb_neq in same.
    rewrite (nth_upd_other i j _ R 0%N same), upd_upd.
    apply upd_same. intro r. apply xor_twice.
Qed.

Theorem free_keeps_apart R R' x : mix_cost x = 0 -> board R x = board R' x -> R = R'.
Proof.
  intros free E. rewrite <- (free_move_undone R x free), E. apply free_move_undone, free.
Qed.

(* Any reading of the whole state that never falls. *)
Section AnyReading.
Variables (A : Type) (Q : BPre A) (rho : list N * bool -> A).

Definition mix_reread : AxSys A Q :=
  mk_axsys A Q (list N * bool) minstr mix_step mix_cost rho.

Theorem mix_every_kept_reading_is_paid : ax_grows (X:=mix_reread) ->
  forall R r x, ax_exits (X:=mix_reread) (R, r) x -> mix_cost x >= 1.
Proof.
  intros grows R r x ex.
  destruct (mix_cost x) eqn:free; [|lia]. exfalso.
  assert (nk : x <> Keep) by (intro is_keep; subst x; discriminate free).
  apply (Root.no_return mix_reread (R, r) [x] [x] grows ex).
  change (mix_step (mix_step (R, r) x) x = (R, r)).
  rewrite (board_step R r x nk), (board_step _ r x nk), (free_move_undone R x free).
  reflexivity.
Qed.
End AnyReading.

(* The timed game: no erasures and no sums of registers. *)
Definition plain (x : minstr) : Prop :=
  match x with First _ | Next _ _ => True | _ => False end.

Lemma plain_free x : plain x -> mix_cost x = 0 /\ x <> Keep.
Proof. destruct x; simpl; intro p; try tauto; (split; [reflexivity | discriminate]). Qed.

Lemma pstep_instr R R' w : pstep R R' w -> w = 0 ->
  exists x, plain x /\ board R x = R'.
Proof.
  intro h. destruct h as [A r B|A r B k hk hin|A r B]; intro free; [| |discriminate free].
  - exists (First (length A)). split; [exact I|].
    unfold board. exact (upd_mid A r B (fun r0 => N.lxor r0 (e 1))).
  - exists (Next (length A) k). split; [exact I|]. unfold board.
    rewrite others_mid, (proj2 (Nat.leb_le 2 k) hk), (proj2 (holds_spec _ _) hin).
    exact (upd_mid A r B (fun r0 => N.lxor r0 (e k))).
Qed.

Lemma plain_pstep R x : plain x -> board R x = R \/ pstep R (board R x) 0.
Proof.
  intro p. destruct x as [i|i k|i j|i|]; try (destruct p); unfold board.
  - destruct (Nat.lt_ge_cases i (length R)) as [lt|ge]; [|left; apply upd_out; exact ge].
    destruct (split_at i R lt) as (A & r & B & -> & <-). right.
    rewrite upd_mid. apply ps_first.
  - destruct ((2 <=? k) && holds (e (k - 1)) (others i R)) eqn:gate; [|left; reflexivity].
    apply andb_true_iff in gate. destruct gate as [hk hin].
    apply Nat.leb_le in hk. apply holds_spec in hin.
    destruct (Nat.lt_ge_cases i (length R)) as [lt|ge]; [|left; apply upd_out; exact ge].
    destruct (split_at i R lt) as (A & r & B & -> & <-). right.
    rewrite others_mid in hin. rewrite upd_mid. apply ps_next; assumption.
Qed.

Theorem timed_runs_are_free_runs s t R : TickCount.timed s t R -> forall r,
  exists tr, length tr = t /\ Forall plain tr /\
    ax_run (X:=mix) tr (repeat 0%N s, r) = (R, r) /\ ax_total (X:=mix) tr = 0.
Proof.
  intro h. induction h as [|t A B ht IH hp]; intro r.
  - exists []. repeat split. constructor.
  - destruct (IH r) as (tr & len & pl & hrun & bill).
    destruct (pstep_instr _ _ _ hp eq_refl) as (x & px & hb).
    destruct (plain_free x px) as [free nk].
    exists (tr ++ [x]). rewrite app_length, ax_run_app, ax_total_app, hrun, bill, len.
    split; [simpl; lia|]. split; [apply Forall_app; split; [exact pl | constructor; [exact px | constructor]]|].
    split.
    + change (mix_step (A, r) x = (B, r)). rewrite (board_step A r x nk), hb. reflexivity.
    + change (0 + (mix_cost x + 0) = 0). rewrite free. reflexivity.
Qed.

Theorem free_runs_are_timed s tr : Forall plain tr -> forall t0 R0 r R r2,
  TickCount.timed s t0 R0 -> ax_run (X:=mix) tr (R0, r) = (R, r2) ->
  exists u, u <= t0 + length tr /\ TickCount.timed s u R.
Proof.
  induction tr as [|x tr IH]; intros pl t0 R0 r R r2 ht hrun.
  - simpl in hrun. injection hrun as <- <-. exists t0. split; [simpl; lia | exact ht].
  - change (ax_run (X:=mix) tr (mix_step (R0, r) x) = (R, r2)) in hrun.
    inversion pl as [|x0 tr0 px pl']; subst x0 tr0.
    destruct (plain_free x px) as [free nk].
    rewrite (board_step R0 r x nk) in hrun.
    destruct (plain_pstep R0 x px) as [idle|st].
    + rewrite idle in hrun. destruct (IH pl' _ _ _ _ _ ht hrun) as (u & le & hu).
      exists u. split; [simpl; lia | exact hu].
    + destruct (IH pl' _ _ _ _ _ (TickCount.tick s t0 R0 _ ht st) hrun) as (u & le & hu).
      exists u. split; [simpl; lia | exact hu].
Qed.

(* Some free run of t instructions leaves answer k alone in a register,
   and no shorter one does. *)
Definition shortest_free_run (s k t : nat) : Prop :=
  (exists tr R, length tr = t /\ Forall plain tr /\ ax_total (X:=mix) tr = 0 /\
     ax_run (X:=mix) tr (repeat 0%N s, false) = (R, false) /\ In (e k) R) /\
  (forall tr R r, Forall plain tr ->
     ax_run (X:=mix) tr (repeat 0%N s, false) = (R, r) -> In (e k) R -> t <= length tr).

Theorem first_arrival_is_the_shortest_free_run s k t :
  TickCount.first_arrival s k t -> shortest_free_run s k t.
Proof.
  intros [(R & ht & hin) least]. split.
  - destruct (timed_runs_are_free_runs s t R ht false) as (tr & len & pl & hrun & bill).
    exists tr, R. repeat split; assumption.
  - intros tr R' r pl hrun hin'.
    destruct (free_runs_are_timed s tr pl 0 _ false R' r (TickCount.start s) hrun) as (u & le & hu).
    pose proof (least u R' hu hin'). lia.
Qed.

Theorem the_89_move_run : exists tr R, length tr = 89 /\ Forall plain tr /\
  ax_total (X:=mix) tr = 0 /\
  ax_run (X:=mix) tr (repeat 0%N 5, false) = (R, false) /\ In (e 29) R.
Proof.
  destruct FiveMixWitness.reached_29 as (R & ht & hin).
  destruct (timed_runs_are_free_runs 5 89 R ht false) as (tr & len & pl & hrun & bill).
  exists tr, R. repeat split; assumption.
Qed.

End Mix.

Print Assumptions mix_member.
Print Assumptions runs_are_machine_runs.
Print Assumptions machine_runs_are_runs.
Print Assumptions mix_keeping_costs.
Print Assumptions mix_ceiling.
Print Assumptions mix_attained.
Print Assumptions keep_ceiling.
Print Assumptions keep_attained.
Print Assumptions keep_merges_by_the_root.
Print Assumptions erase_merges.
Print Assumptions free_move_undone.
Print Assumptions free_keeps_apart.
Print Assumptions mix_every_kept_reading_is_paid.
Print Assumptions timed_runs_are_free_runs.
Print Assumptions free_runs_are_timed.
Print Assumptions first_arrival_is_the_shortest_free_run.
Print Assumptions the_89_move_run.
