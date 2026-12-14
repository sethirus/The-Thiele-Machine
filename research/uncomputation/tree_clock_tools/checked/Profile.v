(* Replacing a walk to the SAME endpoint. The last load by itself
   cannot tell us which moves will be legal from the endpoint. *)
From Coq Require Import List Arith Lia.
Require Import Weave.
Import ListNotations.

Definition no_higher (x y:list nat) :=
  forall i, 0<i ->
    match seen x i, seen y i with
    | None, _ => True
    | Some _, None => False
    | Some a, Some b => a<=b
    end.
Definition below (x y:list nat) :=
  forall i u, 0<i -> peak x i u -> exists v, peak y i v /\ u<=v.

Lemma profile_order x y : no_higher x y <-> below x y.
Proof.
  split.
  - intros H i u I U. specialize (H i I).
    pose proof (largest x i) as P. pose proof (largest y i) as Q.
    destruct (seen x i) as [a|]; [|now destruct (P u U)].
    destruct (seen y i) as [b|]; [|contradiction].
    exists b. split; [exact (proj1 Q)|].
    exact (Nat.le_trans _ _ _ (proj2 P u U) H).
  - intros H i I.
    pose proof (largest x i) as P. pose proof (largest y i) as Q.
    destruct (seen x i) as [a|]; [|constructor].
    destruct (H i a I (proj1 P)) as (b&B&L).
    destruct (seen y i) as [d|]; [|now destruct (Q b B)].
    exact (Nat.le_trans _ _ _ L (proj2 Q b B)).
Qed.

Lemma continue_below x y zs : below x y -> below (x++zs) (y++zs).
Proof.
  induction zs using rev_ind; [now rewrite !app_nil_r|].
  rewrite !app_assoc. intros H i u I P. apply last_peak in P as [L [->|P]].
  - eexists. split; [apply last_peak;split;[exact L|left;reflexivity]|lia].
  - destruct (IHzs H i u I P) as (v&V&E). exists v. split; [now apply last_peak;auto|exact E].
Qed.

Theorem extension x y zs : no_higher x y ->
  no_higher (x ++ zs) (y ++ zs).
Proof. rewrite !profile_order. apply continue_below. Qed.

(* Compare positive thresholds only. The cheaper prefix must have no
   return to zero, or a large peak before its last restart could vanish
   from every entry. The common suffix is free to dip all the way to zero. *)
Theorem substitute s x y zs partner :
  Forall (fun k => 0<k) x ->
  no_higher (0::x) (0::y) ->
  weave s (0::y++zs) (0::partner) ->
  weave s (0::x++zs) (0::partner).
Proof.
  intros X H W. apply profile_order in H.
  apply two_lists in W as (A&B&C). apply two_lists.
  assert (D:forall u, In u (x++zs) -> u<=s).
  { intros u U. apply in_app_or in U as [U|U].
    - assert (P:peak (0::x) 1 u).
      { exists [0],x. split;[reflexivity|]. split;[assumption|].
        intros k K. now apply Forall_forall with (x:=k) in X. }
      destruct (H 1 u ltac:(lia) P) as (v&V&E).
      destruct (member V) as [Z|J]; [lia|].
      specialize (A v (in_or_app _ _ _ (or_introl J))). lia.
    - apply A,in_or_app;auto. }
  split; [exact D|]. split; [exact B|].
  intros i u j v P Q.
  destruct i.
  - destruct (member Q) as [Z|J]; [lia|]. specialize (B v J); lia.
  - destruct (continue_below (0::x) (0::y) zs H (S i) u ltac:(lia) P) as (w&W&L).
    specialize (C _ _ _ _ W Q). lia.
Qed.
Print Assumptions extension.
Print Assumptions substitute.

(* Without the no-restart condition the profile comparison can be
   true even though one walk needs twice as much room. *)
Theorem restart :
  no_higher [0;1;2;1;0;1] [0;1] /\
  weave 1 [0;1] [0] /\ ~ weave 1 [0;1;2;1;0;1] [0].
Proof.
  split.
  - intros [|[|i]] K; [lia|simpl;lia|]. cbn [seen fold_left].
    unfold update. simpl. trivial.
  - split; [apply sharing;reflexivity|]. intro H. apply sharing in H. discriminate.
Qed.
Print Assumptions restart.
