(* SCOPE NOTE: standalone proof scope. The objects here are lists of review IDs.
   This proves coverage of the supplied mapping. Each mapped result
   needs its own mathematical proof. *)
(* A passage needs all its direct reviews, including one tied to its
   source file. Which list of direct reviews suffices for every passage?
   This does not decide whether the human mapping is mathematically apt. *)
From Coq Require Import List Arith.
Import ListNotations.

Definition passage := (list nat * list nat)%type.
Definition covers (plan : list nat) (p : passage) :=
  incl (fst p) plan /\ exists r, In r (fst p) /\ In r (snd p).
Definition linked (p : passage) :=
  existsb (fun i => existsb (Nat.eqb i) (snd p)) (fst p).
Definition contains (keys : list nat) (i : nat) := existsb (Nat.eqb i) keys.

Lemma has_key keys i : contains keys i = true <-> In i keys.
Proof.
  unfold contains. rewrite existsb_exists.
  split.
  - intros [j [hj e]]. apply Nat.eqb_eq in e. now subst.
  - intro h. exists i. split; [assumption|apply Nat.eqb_refl].
Qed.

Lemma sufficient rows plan :
  forallb linked rows = true ->
  ((forall p, In p rows -> covers plan p) <-> incl (flat_map fst rows) plan).
Proof.
  rewrite forallb_forall. intro h. split.
  - intros complete i hi. apply in_flat_map in hi.
    destruct hi as [p [hp hi]]. exact ((proj1 (complete p hp)) i hi).
  - intros all p hp. split.
    + intros i hi. apply all, in_flat_map. now exists p.
    + specialize (h p hp). unfold linked in h. apply existsb_exists in h.
      destruct h as [i [hi e]]. exists i. split; [exact hi|now apply has_key].
Qed.

(* The printed obligations identify a direct review and the passage that
   must demand it. Duplicate references across passages are permitted. *)
Definition indexed (rows : list passage) (entry : nat * nat) :=
  match nth_error rows (fst entry) with
  | Some p => contains (fst p) (snd entry)
  | None => false
  end.

Theorem least_plan rows entries plan :
  forallb linked rows = true ->
  forallb (indexed rows) entries = true ->
  forallb (contains plan) (flat_map fst rows) = true ->
  forallb (contains (flat_map fst rows)) plan = true ->
  (forall p, In p rows -> covers plan p) /\
  (forall other, (forall p, In p rows -> covers other p) -> incl plan other) /\
  (forall n r, In (n,r) entries -> exists p,
    nth_error rows n = Some p /\ In r (fst p) /\ In r plan).
Proof.
  intros links points used needed.
  rewrite forallb_forall in points, used, needed.
  assert (included : incl (flat_map fst rows) plan)
    by (intros i h; now apply has_key, used).
  split; [now apply (sufficient rows plan links)|]. split.
  - intros other done i hi. apply (proj1 (sufficient rows other links) done).
    now apply has_key, needed.
  - intros n r h. specialize (points (n,r) h). unfold indexed in points.
    cbn in points. destruct (nth_error rows n) as [p|] eqn:atp; [|discriminate].
    apply has_key in points. exists p. split; [reflexivity|].
    split; [assumption|]. apply included, in_flat_map.
    exists p. split; [now apply nth_error_In in atp|assumption].
Qed.
Print Assumptions least_plan.

Definition reviewed rows entries plan :=
  (forall p, In p rows -> covers plan p) /\
  (forall other, (forall p, In p rows -> covers other p) -> incl plan other) /\
  (forall n r, In (n,r) entries -> exists p,
    nth_error rows n = Some p /\ In r (fst p) /\ In r plan).
