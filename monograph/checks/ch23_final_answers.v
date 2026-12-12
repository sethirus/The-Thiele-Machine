(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own
   process and reading as hypotheses and uses only the Coq standard library, so it does not
   import the foundation chain. *)
(* Chapter twenty-three: a process whose answers are final, run by its own step from its own
   starts, already is a machine whose answer is a reading no run turns off. *)
From Coq Require Import Bool.

Section Final.
  Variable S : Type.
  Variable next : S -> S.
  Variable start : S -> Prop.
  (* None: no answer yet; Some true: yes; Some false: no. *)
  Variable q : S -> option bool.

  Inductive reach : S -> S -> Prop :=
  | here : forall s, reach s s
  | further : forall s t, reach (next s) t -> reach s t.

  Definition reachable (s : S) : Prop := exists s0, start s0 /\ reach s0 s.

  (* Final answers: once a run has an answer, the next state has the same one. *)
  Definition final : Prop :=
    forall s b, reachable s -> q s = Some b -> q (next s) = Some b.

  (* The answer's own order: no answer yet sits below yes and below no; yes and no sit below
     only themselves. *)
  Definition ans_le (x y : option bool) : bool :=
    match x, y with
    | None, _ => true
    | Some a, Some b => Bool.eqb a b
    | Some _, None => false
    end.

  Lemma ans_le_refl : forall x, ans_le x x = true.
  Proof. intros [[|]|]; reflexivity. Qed.

  Lemma ans_le_trans : forall x y z, ans_le x y = true -> ans_le y z = true -> ans_le x z = true.
  Proof. intros [[|]|] [[|]|] [[|]|]; simpl; auto. Qed.

  (* The process read through its answer, in that order, never goes back on any state a run
     reaches. *)
  Definition never_goes_back : Prop :=
    forall s, reachable s -> ans_le (q s) (q (next s)) = true.

  Theorem final_answers_are_a_reading_that_never_goes_back : final <-> never_goes_back.
  Proof.
    split.
    - intros Hfin s Hs. destruct (q s) as [b |] eqn:E; [| reflexivity].
      rewrite (Hfin s b Hs E). destruct b; reflexivity.
    - intros Hng s b Hs E. specialize (Hng s Hs). rewrite E in Hng.
      destruct (q (next s)) as [c |]; [| discriminate].
      apply Bool.eqb_prop in Hng. subst. reflexivity.
  Qed.
End Final.

Print Assumptions final_answers_are_a_reading_that_never_goes_back.
