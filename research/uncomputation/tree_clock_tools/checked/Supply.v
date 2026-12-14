(* How to impose several ceilings on the highs from Weave by changing
   the supply during a play. The load on the change is paid at both
   rates. There need not be a move between two changes. *)
From Coq Require Import List Arith Lia.
Require Import Weave.
Import ListNotations.

Definition cuts := list (nat * nat).

Fixpoint ordered (lower stock : nat) (c : cuts) : Prop :=
  match c with
  | [] => True
  | (i,n)::cs => lower <= i /\ i <= n /\ n <= stock /\ ordered i n cs
  end.

Definition under (stock : nat) (xs : list nat) :=
  forall u, In u xs -> u <= stock.

Definition passes (stock : nat) (c : cuts) (xs : list nat) :=
  under stock xs /\
  forall i n, In (i,n) c -> forall u, peak xs (S i) u -> u <= n.

Fixpoint stages (stock : nat) (c : cuts) (xs : list nat) : Prop :=
  under stock xs /\
  match c with
  | [] => True
  | (i,n)::cs => exists pre b tail,
      xs = pre ++ b::tail /\ b <= i /\ stages n cs (b::tail)
  end.

Lemma last_low i xs :
  (forall a, In a xs -> S i <= a) \/
  exists pre b tail, xs = pre ++ b::tail /\ b <= i /\
                      forall a, In a tail -> S i <= a.
Proof.
  induction xs as [|x xs IH].
  - left. intros a H. inversion H.
  - destruct IH as [H | (p&b&t&E&B&T)].
    + destruct (le_dec x i).
      * right. exists [],x,xs. auto.
      * left. intros a [<-|A]; [lia|auto].
    + right. exists (x::p),b,t. simpl. now rewrite E.
Qed.

Lemma after_low pre b tail j u : b <= j ->
  peak (pre ++ b::tail) (S j) u -> peak (b::tail) (S j) u.
Proof.
  intros B. induction pre as [|x p IH]; [auto|].
  intro H. apply lower_peak in H. destruct H as [H|[_ A]].
  - apply IH. exact H.
  - assert (M : In b (x :: p ++ b :: tail)).
    { right. apply in_or_app. right. now left. }
    specialize (A b M). lia.
Qed.

Lemma drop_order l s cs i n :
  ordered l s cs -> In (i,n) cs -> l <= i.
Proof.
  revert l s. induction cs as [|[k r] cs IH]; intros l s H M; [contradiction|].
  simpl in H. destruct H as [L [_ [_ O]]].
  destruct M as [E|M]; [now inversion E; subst|].
  specialize (IH _ _ O M). lia.
Qed.

Theorem schedule l stock cs x xs :
  ordered l stock cs -> x <= l ->
  (passes stock cs (x::xs) <-> stages stock cs (x::xs)).
Proof.
  revert l stock x xs. induction cs as [|[i n] cs IH]; intros l stock x xs O X.
  - unfold passes. simpl. firstorder.
  - simpl in O. destruct O as [L [I [N O]]].
    split.
    + intros [H P]. split; [exact H|].
      destruct (last_low i (x::xs)) as [A|(p&b&t&E&B&T)].
      * specialize (A x (or_introl eq_refl)). lia.
      * exists p,b,t. split; [exact E|]. split; [exact B|].
        apply (proj1 (IH i n b t O B)). rewrite E in P. split.
        -- intros u [<-|U]; [lia|].
           apply (P i n (or_introl eq_refl)).
           exists (p++[b]),t. rewrite <- app_assoc. auto.
        -- intros j k M u U. apply (P j k (or_intror M)).
           destruct U as (q&z&D&A&Z). exists (p++q),z.
           rewrite <- app_assoc, D. auto.
    + intros [H (p&b&t&E&B&R)]. split; [exact H|].
      destruct (proj2 (IH i n b t O B) R) as [F P].
      intros j k [D|M] u U; rewrite E in U.
      * inversion D; subst j k. apply F.
        apply (after_low p b t i u B) in U. now apply member in U.
      * apply (P j k M). apply (after_low p b t); [|exact U].
        pose proof (drop_order _ _ _ _ _ O M). lia.
Qed.

Example skip_a_move : stages 5 [(1,4);(2,3)] [0;5;1;3;2].
Proof.
  split; [unfold under; simpl; intuition lia|].
  exists [0;5],1,[3;2]. repeat split; try lia.
  - unfold under; simpl; intuition lia.
  - exists [],1,[3;2]. repeat split; try lia. unfold under; simpl; intuition lia.
Qed.
Print Assumptions schedule.
Print Assumptions skip_a_move.

(* Both arms of a split really cover all possible plays. Each arm also
   lowers the ceiling on the entire tail of the list of highs. *)
Definition cap_from (i n : nat) (xs : list nat) :=
  forall k u, i <= k -> peak xs k u -> u <= n.

Lemma later xs i n :
  (forall u, peak xs i u -> u <= n) -> cap_from i n xs.
Proof.
  intros L k u K (pre & suf & E & M & G). apply L.
  exists pre,suf. repeat split; auto. intros v V. specialize (G v V). lia.
Qed.

Theorem two_choices s xs ys i j :
  weave s xs ys -> cap_from i (s-j) xs \/ cap_from j (s-i) ys.
Proof.
  intro W. apply forward in W.
  pose proof (largest xs i) as M. destruct (seen xs i) as [p|].
  - destruct M as [P B]. destruct (le_dec (p+j) s).
    + left. apply later. intros u U. specialize (B u U). lia.
    + right. apply later. intros v V. specialize (W i p j v P V). lia.
  - left. apply later. intros u U. now destruct (M u U).
Qed.
Print Assumptions two_choices.
