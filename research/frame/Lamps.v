(** Chapter 10. Reports can lose positions or get them wrong. Neither
    operation changes the underlying state. A fresh report must suffice
    at every instruction boundary, with no signal to delay a decision. *)
From Coq Require Import List Bool Arith Lia.
Require Import UniversalCertificationCost.
Import ListNotations.

Inductive report : list bool -> nat -> nat -> list (option bool) -> Prop :=
| end_row e t : report [] e t []
| show x xs e t r : report xs e t r -> report (x::xs) e t (Some x::r)
| hide x xs e t r : report xs e t r -> report (x::xs) (S e) t (None::r)
| flip x xs e t r : report xs e t r -> report (x::xs) e (S t) (Some (negb x)::r).

Fixpoint changes (xs ys:list bool) :=
  match xs,ys with
  | x::us,y::vs => if Bool.eqb x y then changes us vs else S (changes us vs)
  | _,_ => 0
  end.

Lemma width xs ys : changes xs ys <= length xs.
Proof.
  revert ys. induction xs; intros [|y ys]; simpl; try lia.
  specialize (IHxs ys). destruct (Bool.eqb a y);lia.
Qed.

Lemma shared xs ys e t u : length xs=length ys ->
  changes xs ys <= e+t+u ->
  exists r, report xs e t r /\ report ys e u r.
Proof.
  revert ys e t u. induction xs as [|x xs ih]; intros [|y ys] e t u len budget;
    try discriminate.
  - exists [];split;constructor.
  - simpl in len,budget. injection len as len.
    destruct (Bool.eqb x y) eqn:same.
    + apply Bool.eqb_prop in same. subst y.
      destruct (ih ys e t u len budget) as [r [a b]].
      exists (Some x::r);split;constructor;auto.
    + assert (opposite:negb x=y) by (destruct x,y;auto;discriminate).
      destruct e as [|e].
      * destruct t as [|t].
        -- destruct u as [|u]; [lia|].
           destruct (ih ys 0 0 u len ltac:(lia)) as [r [a b]].
           exists (Some x::r); split;[constructor;auto|].
           replace x with (negb y) at 1 by (subst y;apply negb_involutive).
           constructor;auto.
        -- destruct (ih ys 0 t u len ltac:(lia)) as [r [a b]].
           exists (Some y::r);split;[rewrite <-opposite|];constructor;auto.
      * destruct (ih ys e t u len ltac:(lia)) as [r [a b]].
        exists (None::r);split;constructor;auto.
Qed.

Section Crossing.
Variable C:CertificationSystem.
Variables e t n:nat.
Variable picture:cs_state C -> list bool.
Variable read:list (option bool) -> bool.
Hypothesis fixed:forall s,length (picture s)=n.
Hypothesis reliable:forall s r,report (picture s) e t r -> read r=cs_cert C s.

Theorem first_switch s tr : cs_cert C s=false -> cs_cert C (cs_run C tr s)=true ->
  2*t+e+1<=n /\
  exists prefix i tail, tr=prefix++i::tail /\
    let before:=cs_run C prefix s in
    cs_cert C before=false /\ cs_cert C (cs_step C before i)=true /\
    2*t+e+1<=changes (picture before) (picture (cs_step C before i)).
Proof.
  revert s. induction tr as [|a tr ih]; intros s no yes.
  - simpl in yes. congruence.
  - destruct (cs_cert C (cs_step C s a)) eqn:step.
    + assert (jump:2*t+e+1<=changes (picture s) (picture (cs_step C s a))).
      { destruct (le_dec (changes (picture s) (picture (cs_step C s a))) (e+t+t));[|lia].
        destruct (shared _ _ _ _ _ ltac:(rewrite !fixed;reflexivity) l) as [r [h k]].
        pose proof (reliable _ _ h). pose proof (reliable _ _ k). congruence. }
      split.
      * pose proof (width (picture s) (picture (cs_step C s a))). rewrite fixed in *. lia.
      * exists [],a,tr. simpl. auto.
    + destruct (ih _ step yes) as [space [l [i [tail [cut h]]]]].
      split;[exact space|]. exists (a::l),i,tail. split;[now rewrite cut|exact h].
Qed.
End Crossing.

Fixpoint votes b (r:list (option bool)) :=
  match r with
  | [] => 0
  | None::tail => votes b tail
  | Some v::tail => if Bool.eqb b v then S (votes b tail) else votes b tail
  end.

Definition majority r := Nat.ltb (votes false r) (votes true r).

Lemma count b n e t r : report (repeat b n) e t r ->
  n <= votes b r + t + e /\ votes (negb b) r <= t.
Proof.
  intro h. remember (repeat b n) as xs. revert n Heqxs.
  induction h;intros [|n] eqn;try discriminate.
  - simpl. lia.
  - simpl in eqn. injection eqn as -> eqn. specialize (IHh _ eqn).
    destruct b; simpl in *;lia.
  - simpl in eqn. injection eqn as -> eqn. specialize (IHh _ eqn).
    simpl. lia.
  - simpl in eqn. injection eqn as -> eqn. specialize (IHh _ eqn).
    destruct b; simpl in *;lia.
Qed.

Theorem read_all b e t r : report (repeat b (2*t+e+1)) e t r -> majority r=b.
Proof.
  intro h. pose proof (count _ _ _ _ _ h). unfold majority.
  destruct b; cbn [negb] in *; [apply Nat.ltb_lt|apply Nat.ltb_ge];lia.
Qed.

Definition switch : CertificationSystem.
Proof.
  refine {| cs_state := bool; cs_instr := unit; cs_step := fun _ _ => true;
            cs_cost := fun _=>1; cs_cert := fun b=>b |}. intros;lia.
Defined.

Lemma all_change n : changes (repeat false n) (repeat true n)=n.
Proof. induction n;simpl;auto. Qed.

Theorem tight e t :
  let n:=2*t+e+1 in let lamps:=fun b=>repeat b n in
  (forall b,length (lamps b)=n) /\
  (forall b r,report (lamps b) e t r -> majority r=cs_cert switch b) /\
  cs_cert switch false=false /\
  cs_cert switch (cs_step switch false tt)=true /\
  (forall tr,cs_cert switch (cs_run switch tr true)=true) /\
  (forall b,changes (lamps b) (lamps (cs_step switch b tt))<=n) /\
  changes (lamps false) (lamps (cs_step switch false tt))=n.
Proof.
  intros n lamps. repeat split.
  - intro b. apply repeat_length.
  - intros b r. apply read_all.
  - intro tr. induction tr as [|i l ih];[reflexivity|exact ih].
  - intro b. eapply Nat.le_trans;[apply width|]. unfold lamps. rewrite repeat_length. lia.
  - apply all_change.
Qed.

Print Assumptions shared.
Print Assumptions first_switch.
Print Assumptions read_all.
Print Assumptions tight.
