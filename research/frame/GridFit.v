(** Row 97. Use the same list of reachable places to count the
    exhibited box and to compare it with any competing box. *)
From Coq Require Import List Arith Lia.
Require Import ch21_grid CommutingGrid.
Import ListNotations.

Definition same_place : forall x y : state, {x=y}+{x<>y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition places := R state same_place left right
  (Grid 0 0) (Grid 1 0) (Grid 0 1) Blank.

Lemma every_place t x : In x (places t) <-> reachable t x.
Proof.
  induction t as [|t IH] in x |- *.
  - cbn [places R reachable initial In]. tauto.
  - change (In x (nodup same_place
        (places t ++ map left (places t) ++ map right (places t))) <-> reachable (S t) x).
    rewrite nodup_In, !in_app_iff, !in_map_iff.
    split.
    + intros [H|[[a [<- H]]|[a [<- H]]]].
      * apply IH in H. rewrite reachable_exact in H |- *.
        destruct x; simpl; auto; lia.
      * apply IH in H. right. exists a. auto.
      * apply IH in H. right. exists a. auto.
    + intros [H|[a [H [-> | ->]]]].
      * left. apply IH. apply reachable_exact.
        destruct x as [|i j]; [exact I|apply initial_grid in H; lia].
      * right. left. exists a. split; [reflexivity|apply IH; assumption].
      * right. right. exists a. split; [reflexivity|apply IH; assumption].
Qed.

Theorem exact_places t : 2 * length (places t) = 2 + (t+2)*(t+3).
Proof.
  assert (A : NoDup (places t)).
  { unfold places. apply (R_nodup state same_place left right view); reflexivity. }
  assert (D : length (places t) = length (prefix t)).
  { apply Nat.le_antisymm.
    - apply NoDup_incl_length; [exact A|].
      intros x H. apply prefix_exact, every_place, H.
    - apply NoDup_incl_length; [apply prefix_nodup|].
      intros x H. apply every_place, prefix_exact, H. }
  rewrite D, exact_reachable_capacity. nia.
Qed.

Theorem best_box (X : Type) eq_dec F G (rd : X -> bool * bool)
    (hf : forall x, rd (F x) = (false, snd (rd x)))
    (hg : forall x, rd (G x) = (fst (rd x), false))
    a b c d (ha : rd a = (true,true)) (hb : rd b = (false,true))
    (hc : rd c = (true,false)) (hd : rd d = (false,false)) T :
  let boards := R X eq_dec F G a b c d in
  (forall t x y, t<T -> In x (boards t) -> In y (boards t) -> F x=F y -> x=y) ->
  (forall t x y, t<T -> In x (boards t) -> In y (boards t) -> G x=G y -> x=y) ->
  length (places T) <= length (boards T).
Proof.
  cbn zeta. intros U V.
  pose proof (grid_lower_bound X eq_dec F G rd hf hg a b c d ha hb hc hd T U V).
  pose proof (exact_places T). lia.
Qed.

Print Assumptions left_projects.
Print Assumptions right_projects.
Print Assumptions left_injective.
Print Assumptions right_injective.
Print Assumptions steps_commute.
Print Assumptions every_place.
Print Assumptions exact_places.
Print Assumptions best_box.

Require Import UniversalCertificationCost.
(* A reset of both lamps via independent buttons pays on each axis
   if each extinguished lamp is a certification on its own meter. *)
Theorem both_buttons (C : CertificationSystem) (lamp : cs_state C -> bool)
    (second : forall s i, lamp s = true -> lamp (cs_step C s i) = false ->
       1 <= cs_cost C i) a i j :
  cs_cert C a = false -> cs_cert C (cs_step C a i) = true ->
  lamp (cs_step C a i) = true -> lamp (cs_step C (cs_step C a i) j) = false ->
  2 <= cs_total_cost C [i;j].
Proof.
  intros A B D E. pose proof (cs_cert_costs C _ _ A B).
  specialize (second _ _ D E). simpl. lia.
Qed.
