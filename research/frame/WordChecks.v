(* Interpret the symbolic construction on actual words. No independence or
   injectivity assumption on h. This transfers attainment, never a ceiling. *)
From Coq Require Import List Arith Lia ZArith.
Require Import ch22_mixexact.
Import ListNotations.

Section Words.
Variable h : Z -> Z.
Variable x : Z.
Fixpoint link (k : nat) := match k with 0 => x | S j => h (link j) end.

(* d is a bound on the indices inspected, not a limit on word size. *)
Fixpoint read (d : nat) (v : N) : Z :=
  match d with
  | 0 => 0%Z
  | S j => Z.lxor (read j v) (if tb v j then link j else 0%Z)
  end.

Lemma read_zero d : read d 0%N = 0%Z.
Proof. induction d; [reflexivity|]. cbn [read]. now rewrite tb_0, IHd. Qed.

Lemma read_unit d k : read d (e k) = if k <? d then link k else 0%Z.
Proof.
  induction d; [destruct k; reflexivity|].
  cbn [read]. rewrite tb_e, IHd.
  destruct (Nat.eqb_spec d k) as [->|H].
  - rewrite Nat.ltb_irrefl. destruct (Nat.ltb_spec k (S k)); [apply Z.lxor_0_l|lia].
  - rewrite Z.lxor_0_r. destruct (Nat.ltb_spec k d), (Nat.ltb_spec k (S d)); auto; lia.
Qed.

Lemma read_add d a b :
  read d (N.lxor a b) = Z.lxor (read d a) (read d b).
Proof.
  induction d; [reflexivity|]. cbn [read]. rewrite IHd, tb_xor.
  apply Z.bits_inj. intro i.
  destruct (tb a d), (tb b d); cbn [xorb]; rewrite !Z.lxor_spec, !Z.bits_0;
    destruct (Z.testbit (read d a) i), (Z.testbit (read d b) i),
             (Z.testbit (link d) i); reflexivity.
Qed.

Inductive words (n : nat) : nat -> list Z -> Prop :=
| start : words n 0 (repeat 0%Z n)
| query : forall m A r B y, words n m (A ++ r :: B) ->
    (y = x \/ In y (A ++ B)) ->
    words n (m+0) (A ++ Z.lxor r (h y) :: B)
| erase : forall m A r B, words n m (A ++ r :: B) ->
    words n (m+1) (A ++ 0%Z :: B).

Lemma specialize_run n m R : prun n m R ->
  exists b, forall d, b < d -> words n m (map (read d) R).
Proof.
  intro P. induction P as [|m w R R' P IH H].
  - exists 0. intros. rewrite map_repeat, read_zero. constructor.
  - destruct IH as [b IH]. destruct H as [A r B|A r B k L I|A r B].
    + exists (b+1). intros d D. specialize (IH d ltac:(lia)).
      rewrite map_app, map_cons in *. rewrite read_add, read_unit.
      destruct (Nat.ltb_spec 1 d); [|lia]. apply query; auto.
    + exists (b+k). intros d D. specialize (IH d ltac:(lia)).
      rewrite map_app, map_cons in *. rewrite read_add, read_unit.
      destruct (Nat.ltb_spec k d); [|lia].
      replace (link k) with (h (link (k-1))) by (destruct k; [lia|rewrite Nat.sub_1_r; reflexivity]).
      apply query; [assumption|right]. rewrite <- map_app.
      pose proof (in_map (read d) _ _ I) as J. rewrite read_unit in J.
      destruct (Nat.ltb_spec (k-1) d); [exact J|lia].
    + exists b. intros d D. specialize (IH d D).
      rewrite map_app, map_cons in *. rewrite read_zero. eapply erase; exact IH.
Qed.

Theorem concrete_wall s m : 1 <= m -> exists R,
  words (S (S s)) m R /\ In (link (2 ^ (S (S s)) - 1 + (m+1)*2^s)) R.
Proof.
  intro L. destruct (the_plain_machine_reaches_the_mixing_wall s m) as (R & P & I).
  destruct (specialize_run _ _ _ P) as [b H].
  set (d := S (b + wall s m)). exists (map (read d) R).
  split; [apply H; unfold d; lia|].
  pose proof (in_map (read d) _ _ I) as J. rewrite read_unit in J.
  destruct (Nat.ltb_spec (wall s m) d); [rewrite <- wall_marks by assumption; exact J|unfold d in *; lia].
Qed.
End Words.

Require Import UniversalCertificationCost.
(* Project a unit instruction on integer states to its register word. *)
Theorem iterated_word (C : CertificationSystem) (encode : cs_state C -> Z)
    i h (step : forall x, encode (cs_step C x i) = h (encode x)) x n :
  encode (cs_run C (repeat i n) x) = link h (encode x) n.
Proof.
  assert (E : forall m s, cs_run C (repeat i (S m)) s =
     cs_step C (cs_run C (repeat i m) s) i).
  { induction m; intro s; [reflexivity|]. exact (IHm (cs_step C s i)). }
  induction n; [reflexivity|]. rewrite E,step,IHn. reflexivity.
Qed.
