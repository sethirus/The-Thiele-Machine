(* Exact correspondence between the full table and count schedules built
   one fork at a time. No preference order is imposed on the child moves.
   Identifying these schedules with normalized numbered plays is separate. *)
From Coq Require Import Arith List Lia.
Require Import Weave Hills Match Finish Prune.
Import ListNotations.
Set Implicit Arguments.

(* Following a placement, give back the pennies one by one. *)
Fixpoint give back stop :=
 match back with 0 => [] | S n => stop+n :: give n stop end.

Lemma last_default (x:nat) xs d e : last (x::xs) d = last (x::xs) e.
Proof. revert x. induction xs as [|y ys IH];intro x;[reflexivity|apply IH]. Qed.

Lemma give_lifts a b : b<=a -> lifts a b (give (a-b) b).
Proof.
 intro L. replace a with (b+(a-b)) by lia.
 rewrite Nat.add_comm, Nat.add_sub. generalize (a-b) as n.
 intros n. induction n as [|n IH].
 - unfold lifts,low,ceiling;simpl;intuition lia.
 - change (lifts (S (n+b)) b (b+n :: give n b)).
   rewrite (Nat.add_comm b n).
   destruct IH as (E&H&C). unfold lifts. split;[rewrite (last_default _ _ _ (n+b));exact E|].
   split;intros r [A|I];try lia.
   + exact (H r I).
   + specialize (C r I);lia.
Qed.

Definition finish keep p q z :=
 let a := top p q in let b := held (after keep p q) in
 z ++ a :: give (a-b) b.

Inductive plan : nat -> load -> list nat -> Prop :=
| first (k:bool) : plan 0 (Load 1 (if k then 1 else 0)) [0;1]
| fork h p q x y z k :
  plan h p x -> plan h q y -> walk x y z ->
  plan (S h) (after k p q) (finish k p q z).

Lemma sound_load h p xs : plan h p xs -> valid p.
Proof.
 induction 1 as [k|h p q x y z k X I Y J W].
 - destruct k;unfold valid;simpl;lia.
 - exact (proj1 (Finish.counts k I J)).
Qed.

Lemma charges k p q x y z : valid p -> valid q -> walk x y z ->
 forall i u, ask (join k (describe p x) (describe q y)) i u ->
 high (finish k p q z) i u.
Proof.
 intros P Q W i u. cbn [ask join count]. rewrite joint_bill.
 unfold finish. pose proof (proj1 (proj2 (proj2 (Finish.counts k P Q)))) as L.
 rewrite (finish_high z i u (give_lifts L)).
 intros [I [T|B]];split;auto. right;eapply due;eauto.
Qed.

Theorem covers_plan h p xs : plan h p xs ->
 exists x, In x (all_rows h) /\ count x=p /\ cheaper x (describe p xs).
Proof.
 induction 1 as [k|h p q xs ys z k X I Y J W].
 - destruct k.
   + exists (describe (Load 1 1) [0;1]);split;[now right;left|split;[reflexivity|apply same]].
   + exists (describe (Load 1 0) [0;1]);split;[now left|split;[reflexivity|apply same]].
 - destruct I as (x&A&E&D), J as (y&B&F&G).
   exists (join k x y). split;[apply in_pairs;exists x,y,k;auto|].
   split;[cbn [count join];now rewrite E,F|].
   eapply through.
   + exact (@join_less k x y (describe p xs) (describe q ys) (valid_rows h x A) (valid_rows h y B)
             (sound_load X) (sound_load Y) D G).
   + split;[cbn [count join describe];unfold smaller;intuition|].
     exact (@charges k p q xs ys z (sound_load X) (sound_load Y) W).
Qed.
Print Assumptions covers_plan.

Lemma zero_start xs ys z : walk (0::xs) (0::ys) z -> exists tail,z=0::tail.
Proof. inversion 1;subst; eexists;reflexivity. Qed.

Theorem row_plan h x : In x (all_rows h) ->
 exists xs, plan h (count x) (0::xs) /\ cheaper (describe (count x) (0::xs)) x.
Proof.
 revert x. induction h as [|h IH];intros x X.
 - destruct X as [<-|[<-|[]]].
   + exists [1];split;[exact (first false)|apply same].
   + exists [1];split;[exact (first true)|apply same].
 - apply in_pairs in X as (a&b&k&A&B&->).
   destruct (IH a A) as (xs&P&U), (IH b B) as (ys&Q&V).
   destruct (at_parent (count a) (count b) xs ys) as (z&W&H).
   destruct (zero_start W) as (tail&->).
   exists (tail++top (count a) (count b)::give
           (top (count a) (count b)-held (after k (count a) (count b)))
           (held (after k (count a) (count b)))).
   split;[exact (fork k P Q W)|].
   eapply through;[|exact (@join_less k (describe (count a) (0::xs)) (describe (count b) (0::ys)) a b (sound_load P) (sound_load Q)
                               (valid_rows h a A) (valid_rows h b B) U V)].
   split;[cbn [count join describe];unfold smaller;intuition|].
   pose proof (proj1 (proj2 (proj2 (Finish.counts k (sound_load P) (sound_load Q))))) as L.
   intros i u D. exact (proj2 (H k _ (give_lifts L) i u) D).
Qed.
Print Assumptions row_plan.

Definition room h spare s :=
 exists p q x y z, plan h p x /\ plan h q y /\ stays p /\ stays q /\
 top p q<=s /\ walk x y z /\ forall u, In u z -> u+spare<=s.

Theorem room_test h spare s :
 possible spare s (all_rows h) <-> room h spare s.
Proof.
 split.
 - intros (a&b&A&B&P&Q&T&H).
   destruct (row_plan h a A) as (xs&X&U), (row_plan h b B) as (ys&Y&V).
   destruct (one_walk xs ys) as (z&W&Z).
   exists (count a),(count b),(0::xs),(0::ys),z.
   split;[exact X|]. split;[exact Y|]. split;[exact P|]. split;[exact Q|].
   split;[exact T|]. split;[exact W|]. intros u I. apply H.
   eapply joint_less;[exact U|exact V|]. apply joint_bill. apply Z.
   exists u. split;[exists [],z;repeat split;auto;intros;lia|lia].
 - intros (p&q&x&y&z&P&Q&L&R&T&W&H).
   destruct (covers_plan P) as (a&A&E&U), (covers_plan Q) as (b&B&F&V).
   exists a,b. split;[exact A|]. split;[exact B|].
   unfold accepts. rewrite E,F. split;[exact L|]. split;[exact R|].
   split;[exact T|]. intros u I. apply (joint_less U V) in I. apply joint_bill in I.
   destruct (due W I) as (v&D&G). specialize (H v (member D));lia.
Qed.
Print Assumptions room_test.

Require Import Packed.
Corollary run_test limit h spare s : s<=limit ->
 (succeeds limit h spare s=true <-> room h spare s).
Proof. intro L. rewrite (@decides limit h spare s L). apply room_test. Qed.
Print Assumptions run_test.
