(* Carry the table proof to arbitrary boards, including a single place.
   The ambient cutoff n bounds the coordinates, not the number of moves. *)
From Coq Require Import List Arith Lia NArith Sorting.Permutation.
Require Import ch22_mixexact.
Import ListNotations TableReplay QueryTables.

(* The original play s has room s+2. Use the actual room here. *)
Inductive game (q : nat) : nat -> list N -> Prop :=
| blank : game q 0 []
| ask m X Y k : game q m X -> canonical Y -> length Y <= q ->
    query_at k X Y -> game q m Y
| mark m X Y : game q m X -> canonical Y -> sub Y X ->
    length X <= S (length Y) -> game q (S m) Y.

Lemma large_game s m X : game (S (S s)) m X -> play s m X.
Proof. induction 1; [constructor|eapply play_query|eapply play_mark]; eauto. Qed.

Lemma fits q m X : game q m X -> canonical X /\ length X <= q.
Proof.
  induction 1; [split; [apply canonical_nil|simpl; lia]|auto|].
  destruct IHgame. split; [assumption|].
  eapply Nat.le_trans; [eapply sub_length; eassumption|assumption].
Qed.

(* In one place a proper subspace is empty. Even paid moves then
   preserve representability by a free history. *)
Lemma represented_game q m X : game q m X -> m=0 \/ q=1 -> represented q X.
Proof.
  induction 1 as [|m X Y k G IH C L A|m X Y G IH C T D]; intro H.
  - exists [], []. split; [constructor|intro; reflexivity].
  - eapply next_query; eauto.
  - destruct H as [F|E]; [discriminate|].
    destruct (fits _ _ _ G) as [CX LX].
    destruct Y as [|y Y].
    + exists [], []. split; [constructor|intro; reflexivity].
    + rewrite (sub_eq _ _ C CX T ltac:(simpl; lia)). auto.
Qed.

Lemma one_penny P : pennies 1 P -> forall k, In k P -> k=1.
Proof.
  induction 1 as [|P Q j H IH N G L E|P Q j H IH G E]; intros k I.
  - contradiction.
  - apply (Permutation_in _ E) in I. destruct I as [->|I]; auto.
    destruct G as [J|[_ J]]; [exact J|]. destruct P; [contradiction|simpl in L; lia].
  - apply IH. apply (Permutation_in _ (Permutation_sym E)). now right.
Qed.

Lemma one_slot m X k : game 1 m X -> whole X k -> k=1.
Proof.
  intros H I. destruct (represented_game _ _ _ H (or_intror eq_refl)) as (P & G & R & E).
  destruct (leave_free_board _ _ _ R) as [D A].
  apply (one_penny _ D), A, E, I.
Qed.

Theorem ceiling q m X k : 1<=q -> game q m X -> whole X k -> k <= (m+1)*2^q-1.
Proof.
  intros L H I. destruct q as [|[|s]]; [lia| |].
  - pose proof (one_slot _ _ _ H I). simpl. lia.
  - eapply a_cruder_ceiling_for_the_game; [apply large_game; eassumption|exact I].
Qed.

Theorem reconstruction q n X : 1<=q -> game q 0 X ->
  (forall k, touch X k -> 1<=k<=n) ->
  exists P, pennies q P /\ NoDup P /\ length P = length X /\
    (forall k, In k P -> 1<=k<=n) /\
    (forall k, whole X k -> In k P /\ k <= 2^q-1) /\
    (forall x y, span X x -> span X y -> (forall p, In p P -> tb x p=tb y p) -> x=y) /\
    (forall A, same X (map e A) -> same X (map e P)).
Proof.
  intros L H bounds.
  destruct (represented_game _ _ _ H (or_introl eq_refl)) as (P & G & R & E).
  destruct (leave_free_board _ _ _ R) as [D A].
  destruct (reached_table _ _ _ R) as [U [sep sup]].
  assert (T:forall p j, In p P -> In j P -> tb (labels G p) j=(j=?p))
    by (intros; apply tags,sep;auto).
  assert (B : canon (board P G) = X).
  { apply sp_ext; [apply canonical_canon|apply (proj1 (fits _ _ _ H))|].
    intro v. rewrite span_canon. apply E. }
  assert (K : length P=length X).
  { rewrite <-B. symmetry. apply rank_table; auto. }
  exists P. split; [exact D|]. split; [exact U|]. split; [exact K|].
  split.
  - intros k I. apply bounds. exists (labels G k). split.
    + apply E, span_in, in_map, I.
    + rewrite T by assumption. apply Nat.eqb_refl.
  - split.
    + intros k I. split; [apply A,E,I|].
      pose proof (ceiling _ _ _ _ L H I). lia.
    + split.
      * intros x y Rx Ry O. eapply TableCoordinates.projection_one_to_one;
          [exact U|exact T|apply E,Rx|apply E,Ry|exact O].
      * intros J EJ. assert (F : X = canon (map e P)).
        { apply sub_eq; [apply (proj1 (fits _ _ _ H))|apply canonical_canon| |].
          - intros v V. apply span_canon. apply (span_mono (map e J)).
            + intros w I. apply in_map_iff in I. destruct I as [j [<- I]].
              apply in_map,A,E,EJ,span_in,in_map,I.
            + apply EJ,V.
          - rewrite rank_table by (auto using tb_e). lia. }
        intro v. now rewrite F,span_canon.
Qed.

Require Import UniversalCertificationCost.
(* Any implementation that projects a run to a legal board has the
   same ceiling when its actual bill covers the paid deletions. *)
Theorem projected_wall (C : CertificationSystem) q (see : cs_state C -> list N)
    s w m k : 1 <= q -> game q m (see (cs_run C w s)) ->
    m <= cs_total_cost C w -> whole (see (cs_run C w s)) k ->
    k <= (cs_total_cost C w + 1)*2^q-1.
Proof. intros L G M H. pose proof (ceiling _ _ _ _ L G H). nia. Qed.
