(* SCOPE NOTE: standalone proof scope.  A check written beside the book: it
   uses only the Coq standard library and does not import the foundation
   chain. *)
(** Chapter six: the certainty count with an amount on it.
    Coq 8.18, standard library only, no axioms.

    A machine is two parts side by side: a part K and the rest Z.  A run is
    any map f on the pairs.  The starts the run could have had are every
    content in a list I for the part K, each beside one known content z0 of
    the rest.  After the run

      ends    the pairs still possible (the image of the starts),
      partK   what the part K could be holding,
      rest    what the rest could be holding.

      pairs_fit_in_the_grid
          the pairs still possible are at most partK times rest.  Read in
          halvings this is the inequality for every case: what K lost,
          log2(|I|/|partK|), is at most what the run merged, log2(|I|/|ends|),
          plus what the rest now holds, log2|rest|.
      lost_at_most_merged_plus_moved
          the same in whole halvings: if K lost k, the run merged m and the
          rest now holds b, then k <= m + b.
      a_run_can_split_the_bill
          two unknown bits cleared by merging one and moving the other onto a
          blank square: k = 2, m = 1, b = 1. *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.

Section Count.
  Variables K Z : Type.
  Hypothesis decK : forall x y : K, {x = y} + {x <> y}.
  Hypothesis decZ : forall x y : Z, {x = y} + {x <> y}.

  Definition decKZ : forall p q : K * Z, {p = q} + {p <> q}.
  Proof. decide equality. Defined.

  Variable f : K * Z -> K * Z.          (* the whole run, however many steps *)
  Variable I : list K.                  (* what the part K could be holding at the start *)
  Variable z0 : Z.                      (* the rest starts known *)

  Definition starts : list (K * Z) := map (fun x => (x, z0)) I.
  Definition ends : list (K * Z) := nodup decKZ (map f starts).
  Definition partK : list K := nodup decK (map fst ends).
  Definition rest : list Z := nodup decZ (map snd ends).

  Theorem pairs_fit_in_the_grid : length ends <= length partK * length rest.
  Proof.
    rewrite <- (prod_length partK rest).
    apply NoDup_incl_length; [apply NoDup_nodup|].
    intros [x z] Hin. apply in_prod.
    - apply nodup_In. change x with (fst (x, z)). apply in_map. exact Hin.
    - apply nodup_In. change z with (snd (x, z)). apply in_map. exact Hin.
  Qed.

  Lemma something_is_still_possible : I <> [] -> 1 <= length partK.
  Proof.
    intro HI. destruct I as [|x l] eqn:E; [congruence|].
    assert (Hin : In (fst (f (x, z0))) partK).
    { apply nodup_In. apply in_map. apply nodup_In. apply in_map.
      unfold starts. rewrite E. simpl. left. reflexivity. }
    destruct partK; [destruct Hin | simpl; lia].
  Qed.

  Theorem lost_at_most_merged_plus_moved : forall k m b,
      I <> [] ->
      length I = 2 ^ k * length partK ->      (* the part K lost k halvings *)
      length I = 2 ^ m * length ends ->       (* the run merged m halvings *)
      length rest = 2 ^ b ->                  (* the rest now holds b halvings *)
      k <= m + b.
  Proof.
    intros k m b HI Hk Hm Hb.
    pose proof pairs_fit_in_the_grid as Hfit.
    pose proof (something_is_still_possible HI) as Hpos.
    apply (Nat.pow_le_mono_r_iff 2); [lia|].
    rewrite Nat.pow_add_r.
    apply (Nat.mul_le_mono_pos_r _ _ (length partK)); [lia|].
    rewrite <- Hk, Hm.
    rewrite Hb in Hfit. nia.
  Qed.
End Count.

(* Two unknown bits in the part, one blank square beside them.  The run clears
   both bits: the first is merged away, the second is moved onto the square. *)
Definition clear_two (p : (bool * bool) * bool) : (bool * bool) * bool :=
  let '((_, x2), z) := p in ((false, false), xorb x2 z).

Definition dec_bb : forall x y : bool * bool, {x = y} + {x <> y}.
Proof. decide equality; apply bool_dec. Defined.

Definition four : list (bool * bool) :=
  [(false, false); (false, true); (true, false); (true, true)].

Example a_run_can_split_the_bill :
  length four = 2 ^ 2 * length (partK _ _ dec_bb bool_dec clear_two four false) /\
  length four = 2 ^ 1 * length (ends _ _ dec_bb bool_dec clear_two four false) /\
  length (rest _ _ dec_bb bool_dec clear_two four false) = 2 ^ 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

Print Assumptions pairs_fit_in_the_grid.
Print Assumptions lost_at_most_merged_plus_moved.
Print Assumptions a_run_can_split_the_bill.
