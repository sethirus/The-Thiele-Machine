(* The printed guard reads only the boxes. Moves may depend on arbitrary
   additional data. There is no assumption that two rounds act alike. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch16_four_doors Representation.
Import ListNotations.

Section Rounds.
Variable g : list bool -> bool.
Definition credit (s : list bool) := if g s then 1 else 0.

(* One entry per round. A wrong second answer rules the trace out. *)
Inductive safe : list bool -> list (list bool * list bool) -> nat -> list bool -> Prop :=
| stop b : safe b [] 0 b
| extend b a b' tail u f :
    le b a -> le a b' -> g b' = false -> safe b' tail u f ->
    safe b ((a,b') :: tail) (credit a + u) f.

Theorem arbitrary_rounds b rounds u f (trace : safe b rounds u f) :
  count b + 2*u <= count f + credit b /\ length f = length b.
Proof.
  induction trace as [b | b a b' tail u f L R bad _ [IH size]].
  - split; lia.
  - split.
    + unfold credit in *. rewrite bad in IH.
      pose proof (le_count _ _ L). pose proof (le_count _ _ R).
      destruct (g a) eqn:G; [|lia].
      assert (a <> b') by congruence.
      pose proof (le_count_strict _ _ R H1).
      destruct (g b) eqn:B; [lia|].
      assert (b <> a) by congruence.
      pose proof (le_count_strict _ _ L H3). lia.
    + rewrite size, (le_length _ _ L), (le_length _ _ R). reflexivity.
Qed.

Corollary full_guard_bound b rounds u f (trace : safe b rounds u f) :
  2*u <= length b + 1.
Proof.
  destruct (arbitrary_rounds _ _ _ _ trace) as [bound size].
  unfold credit in bound. pose proof (count_le_length f). destruct (g b); lia.
Qed.
End Rounds.

Section Fresh.
Context {V : Type} (P : V -> Prop).
(* A set of marked editions may be represented by any predicate. *)
Inductive possible : V -> nat -> (nat -> Prop) -> Prop :=
| blank x : possible x 0 (fun _ => False)
| write x y e U : possible x e U -> possible y (S e) U
| check x e U : possible x e U -> P x -> possible x e (fun i => U i \/ i = e)
| stay x e U : possible x e U -> possible x e U.

Theorem arbitrary_fresh x e U (run : possible x e U) :
  (forall i, U i -> i <= e) /\ (U e -> P x).
Proof.
  induction run as [x | x y e U _ [prior _] | x e U _ [prior good] pass | x e U _ IH].
  - simpl. tauto.
  - split.
    + intros i hit. specialize (prior _ hit). lia.
    + intro hit. specialize (prior _ hit). lia.
  - split; [intros i [old|eq]; [apply prior; assumption|lia] | auto].
  - exact IH.
Qed.
End Fresh.

(* Enumerate the k passing keys. A state has a bit vector of answers
   on these keys, regardless of how the guard implements the lookup. *)
Theorem exact_value_room {M K : Type} (keys : list K)
    (guard : M -> K -> bool) (store : list bool -> M) (memory : list M)
    (complete : forall m, In m memory)
    (answers : forall bits, length bits = length keys -> map (guard (store bits)) keys = bits) :
    2 ^ length keys <= length memory.
Proof.
  eapply independent_profiles_capacity with
    (observation:=fun _ : M => tt) (decode:=fun m => map (guard m) keys)
    (representative:=store) (b:=tt).
  - intros bits size. split; auto.
  - intros m _. apply complete.
Qed.

Print Assumptions full_guard_bound.
Print Assumptions arbitrary_fresh.
Print Assumptions exact_value_room.
Print Assumptions bitmask_capacity_attained.
Print Assumptions wrap_four_moves_wrong.
Print Assumptions flip_alone_one_to_one.
Print Assumptions toggle_check_merges.
Print Assumptions toggle_wipe_merges.

Require Import UniversalCertificationCost.
(* A key can itself be a whole future experiment. *)
Theorem continuation_room (C : CertificationSystem)
    (keys : list (list (cs_instr C))) (store : list bool -> cs_state C)
    (memory : list (cs_state C)) (full : forall m, In m memory)
    (answers : forall bits, length bits = length keys ->
      map (fun w => cs_cert C (cs_run C w (store bits))) keys = bits) :
  2 ^ length keys <= length memory.
Proof.
  exact (exact_value_room keys (fun s w => cs_cert C (cs_run C w s)) store memory full answers).
Qed.
