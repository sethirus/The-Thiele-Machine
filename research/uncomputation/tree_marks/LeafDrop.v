(* LeafDrop.v: the unmarked targets in every room of at least 2^h + 1.

   Splice.targets asks two unmarked plays of the tree of height h, with
   n = 2^(h+1) - 1 sites. BigRoom.v gives them once the room holds every
   site. Here a leaf is dropped as soon as its parent is placed and put
   back just before its parent is lifted. Leaves are always free to place
   and lift, so each dropped leaf saves one penny of room for two moves,
   which is the exchange rate of the floor 4n - 1 - 2s. Dropping the
   leaves with the highest indices first keeps every board a union of
   index intervals, so each step is arithmetic.

   With h = g + 1 and p = 2^g, the internal sites are 1 .. 2p - 1, the
   leaves 2p .. 4p - 1, and the level-one sites p .. 2p - 1. A threshold
   T in [2p, 4p] drops every leaf at or above T. The fill places, for
   v = 2p - 1 down to p, the leaves 2v + 1 and 2v, then v, then lifts
   the dropped ones; then it places p - 1 down to 1. It ends on the
   board 1 .. T - 1 after n + (4p - T) moves. The clear lifts 2 .. p - 1,
   then for v = p .. 2p - 1 puts back v's dropped leaves, lifts v and
   both leaves. It ends on [1] after n - 1 + (4p - T) moves. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Frontier Splice Diminish BigRoom.
Import ListNotations.

Section Drop.
Variable g : nat.
Hypothesis G : 1 <= g.
Local Notation pr := (tpreds (S g)).
Local Notation p := (2^g).

Lemma two_p : 2 <= p.
Proof. pose proof (Nat.pow_le_mono_r 2 1 g ltac:(lia) G) as E. rewrite Nat.pow_1_r in E. exact E. Qed.

Lemma q_is : 2^(S g) = 2*p.
Proof. rewrite Nat.pow_succ_r'. reflexivity. Qed.
Lemma top_is : 2^(S (S g)) = 4*p.
Proof. rewrite !Nat.pow_succ_r'. lia. Qed.

Lemma pr_int v : 1<=v<2*p -> pr v = [2*v;2*v+1].
Proof.
 intro V. unfold tpreds. destruct (v=?0) eqn:E0;[apply Nat.eqb_eq in E0;lia|].
 destruct (2^(S (S g))<=?v) eqn:E1;[apply Nat.leb_le in E1;rewrite top_is in E1;lia|].
 cbn [orb]. destruct (v<?2^(S g)) eqn:E2;[reflexivity|apply Nat.ltb_ge in E2;rewrite q_is in E2;lia].
Qed.

Lemma pr_leaf v : 2*p<=v<4*p -> pr v = [0].
Proof.
 intro V. unfold tpreds. destruct (v=?0) eqn:E0;[apply Nat.eqb_eq in E0;pose proof two_p;lia|].
 destruct (2^(S (S g))<=?v) eqn:E1;[apply Nat.leb_le in E1;rewrite top_is in E1;lia|].
 cbn [orb]. destruct (v<?2^(S g)) eqn:E2;[apply Nat.ltb_lt in E2;rewrite q_is in E2;lia|reflexivity].
Qed.

Lemma cov0 C : covered pr C 0.
Proof. left. reflexivity. Qed.

(* Reach with an exact count, for every list with the given members. *)
Definition xreach sp C D k := forall C0, NoDup C0 -> sameb C0 C ->
 exists ms D0, gplay pr sp C0 ms 0 D0 /\ length ms = k /\ sameb D0 D.

Lemma xtrans sp C D E k l : xreach sp C D k -> xreach sp D E l -> xreach sp C E (k+l).
Proof.
 intros X Y C0 N S0. destruct (X C0 N S0) as (ms&D0&P&L&S1).
 destruct (Y D0 (gplay_nodup _ _ _ _ _ _ P N) S1) as (ms2&E0&P2&L2&S2).
 exists (ms++ms2),E0. split;[exact (join _ _ _ _ _ _ _ _ _ P P2)|].
 split;[rewrite app_length;lia|exact S2].
Qed.

Lemma xsame sp C C' D D' k : sameb C' C -> sameb D D' -> xreach sp C D k -> xreach sp C' D' k.
Proof.
 intros A B X C0 N S0. destruct (X C0 N (sameb_trans _ _ _ S0 A)) as (ms&D0&P&L&S1).
 exists ms,D0. split;[exact P|split;[exact L|exact (sameb_trans _ _ _ S1 B)]].
Qed.

Lemma xnil sp C : xreach sp C C 0.
Proof. intros C0 N S0. exists [],C0. split;[constructor|split;[reflexivity|exact S0]]. Qed.

Lemma xplace sp C v : pr v <> [] -> ~In v C ->
 (forall u, In u (pr v) -> covered pr C u) -> length C < sp -> xreach sp C (v::C) 1.
Proof.
 intros P V U L C0 N S0. exists [Place v],(v::C0). split.
 - refine (gplay_cons _ _ _ _ _ 0 _ 0 _ _ (gplay_nil _ _ _)). apply gmstep_place.
   + exact P.
   + intro I. apply V, S0, I.
   + intros u W. destruct (U u W) as [E|E];[left;exact E|right;apply S0,E].
   + pose proof (sameb_length _ _ N S0). lia.
 - split;[reflexivity|apply sameb_cons;exact S0].
Qed.

Lemma xunplace sp C v : In v C ->
 (forall u, In u (pr v) -> covered pr C u) -> xreach sp C (del v C) 1.
Proof.
 intros V U C0 N S0. exists [Unplace v],(del v C0). split.
 - refine (gplay_cons _ _ _ _ _ 0 _ 0 _ _ (gplay_nil _ _ _)). apply gmstep_unplace.
   + apply S0, V.
   + intros u W. destruct (U u W) as [E|E];[left;exact E|right;apply S0,E].
 - split;[reflexivity|]. intro x. rewrite !in_del. specialize (S0 x). tauto.
Qed.

Lemma place_leaf sp C v : 2*p<=v<4*p -> ~In v C -> length C < sp -> xreach sp C (v::C) 1.
Proof.
 intros V I L. apply xplace;auto.
 - rewrite pr_leaf by lia. discriminate.
 - intro u. rewrite pr_leaf by lia. intros [<-|[]]. apply cov0.
Qed.

Lemma place_int sp C v : 1<=v<2*p -> ~In v C -> In (2*v) C -> In (2*v+1) C ->
 length C < sp -> xreach sp C (v::C) 1.
Proof.
 intros V I A B L. apply xplace;auto.
 - rewrite pr_int by lia. discriminate.
 - intro u. rewrite pr_int by lia. intros [<-|[<-|[]]];right;assumption.
Qed.

Lemma lift_leaf sp C v : 2*p<=v<4*p -> In v C -> xreach sp C (del v C) 1.
Proof.
 intros V I. apply xunplace;auto. intro u. rewrite pr_leaf by lia. intros [<-|[]]. apply cov0.
Qed.

Lemma lift_int sp C v : 1<=v<2*p -> In v C -> In (2*v) C -> In (2*v+1) C ->
 xreach sp C (del v C) 1.
Proof.
 intros V I A B. apply xunplace;auto. intro u. rewrite pr_int by lia.
 intros [<-|[<-|[]]];right;assumption.
Qed.

Ltac norm := cbn [In length] in *; rewrite ?in_del, ?in_app_iff, ?in_seq, ?app_length, ?seq_length in *;
 cbn [In length] in *; rewrite ?in_del, ?in_app_iff, ?in_seq, ?app_length, ?seq_length in *.
Ltac side := norm; lia.
Ltac same := let x := fresh "x" in intro x; norm; split; intro; lia.

(* Boards of the fill at the level-one sites. *)
Definition B T j := seq j (2*p - j) ++ seq (2*j) (T - 2*j).

Lemma fill_step sp T v : p<=v<2*p -> 2*p<=T<=4*p -> T-1<=sp -> 2*p<=sp ->
 xreach sp (B T (S v)) (B T v) (3 + ((2*v+2-T) - (2*v-T))).
Proof.
 intros V T0 R R2. pose proof two_p.
 assert (X:xreach sp (B T (S v)) (v::2*v::(2*v+1)::B T (S v)) 3).
 { change 3 with (1+(1+1)).
   eapply xtrans;[apply place_leaf with (v:=2*v+1);unfold B;side|].
   eapply xtrans;[apply place_leaf with (v:=2*v);unfold B;side|].
   apply place_int;unfold B;side. }
 destruct (le_lt_dec T (2*v)) as [A|A];[|destruct (Nat.eq_dec T (2*v+1)) as [E|E]].
 - replace (3 + ((2*v+2-T) - (2*v-T))) with (3+(1+1)) by lia.
   eapply xtrans;[exact X|].
   eapply xsame;[apply sameb_refl| |].
   2:{ eapply xtrans;[apply lift_leaf with (v:=2*v);[lia|unfold B;side]|].
       apply lift_leaf with (v:=2*v+1);[lia|unfold B;side]. }
   unfold B. same.
 - replace (3 + ((2*v+2-T) - (2*v-T))) with (3+1) by lia.
   eapply xtrans;[exact X|].
   eapply xsame;[apply sameb_refl| |].
   2:{ apply lift_leaf with (v:=2*v+1);[lia|unfold B;side]. }
   unfold B. same.
 - replace (3 + ((2*v+2-T) - (2*v-T))) with (3+0) by lia.
   eapply xtrans;[exact X|]. eapply xsame;[apply sameb_refl| |apply xnil]. unfold B. same.
Qed.

Lemma fill_level sp T k : k<=p -> 2*p<=T<=4*p -> T-1<=sp -> 2*p<=sp ->
 xreach sp (B T (2*p)) (B T (2*p-k)) (3*k + ((4*p-T) - (2*(2*p-k)-T))).
Proof.
 intros K T0 R R2. induction k as [|k IH].
 - replace (3*0 + ((4*p-T) - (2*(2*p-0)-T))) with 0 by lia. rewrite Nat.sub_0_r. apply xnil.
 - replace (3*S k + ((4*p-T) - (2*(2*p-S k)-T))) with
     ((3*k + ((4*p-T) - (2*(2*p-k)-T))) + (3 + ((2*(2*p-S k)+2-T) - (2*(2*p-S k)-T)))) by lia.
   eapply xtrans;[apply IH;lia|].
   replace (2*p-k) with (S (2*p-S k)) by lia. apply fill_step;lia.
Qed.

Definition I T u := seq u (T-u).

Lemma fill_inner sp T k : k<=p-1 -> 2*p<=T<=4*p -> T-1<=sp ->
 xreach sp (I T p) (I T (p-k)) k.
Proof.
 intros K T0 R. pose proof two_p. induction k as [|k IH].
 - rewrite Nat.sub_0_r. apply xnil.
 - replace (S k) with (k+1) by lia. eapply xtrans;[apply IH;lia|].
   eapply xsame;[apply sameb_refl| |].
   2:{ apply place_int with (v:=p-S k);unfold I;side. }
   unfold I. same.
Qed.

Theorem fill sp T : 2*p<=T<=4*p -> T-1<=sp -> 2*p<=sp ->
 xreach sp [] (seq 1 (T-1)) (4*p-1 + (4*p-T)).
Proof.
 intros T0 R R2. pose proof two_p.
 replace (4*p-1 + (4*p-T)) with ((3*p + ((4*p-T) - (2*(2*p-p)-T))) + (p-1)) by lia.
 eapply xtrans.
 - eapply xsame;[|apply sameb_refl|apply (fill_level sp T p);lia]. unfold B. same.
 - eapply xsame;[|apply sameb_refl|].
   2:{ replace (seq 1 (T-1)) with (I T (p-(p-1))).
       + apply fill_inner;lia.
       + unfold I. f_equal;lia. }
   unfold B,I. same.
Qed.

(* Boards of the clear. *)
Definition J T u := 1 :: seq u (T-u).
Definition K T v := 1 :: B T v.

Lemma clear_inner sp T k : k<=p-2 -> 2*p<=T<=4*p ->
 xreach sp (J T 2) (J T (2+k)) k.
Proof.
 intros Kk T0. pose proof two_p. induction k as [|k IH].
 - rewrite Nat.add_0_r. apply xnil.
 - replace (S k) with (k+1) by lia. eapply xtrans;[apply IH;lia|].
   eapply xsame;[apply sameb_refl| |].
   2:{ apply lift_int with (v:=2+k);unfold J;side. }
   unfold J. same.
Qed.

Lemma clear_step sp T v : p<=v<2*p -> 2*p<=T<=4*p -> 2*p+1<=sp ->
 xreach sp (K T v) (K T (S v)) (3 + ((2*v+2-T) - (2*v-T))).
Proof.
 intros V T0 R. pose proof two_p.
 assert (X:forall C, sameb C (1::v::2*v::(2*v+1)::B T (S v)) -> xreach sp C (K T (S v)) 3).
 { intros C E. change 3 with (1+(1+1)).
   eapply xsame;[exact E| |].
   2:{ eapply xtrans;[apply lift_int with (v:=v);unfold B;side|].
       eapply xtrans;[apply lift_leaf with (v:=2*v);[lia|unfold B;side]|].
       apply lift_leaf with (v:=2*v+1);[lia|unfold B;side]. }
   unfold K,B. same. }
 destruct (le_lt_dec T (2*v)) as [A|A];[|destruct (Nat.eq_dec T (2*v+1)) as [E|E]].
 - replace (3 + ((2*v+2-T) - (2*v-T))) with ((1+1)+3) by lia.
   eapply xtrans;[|apply X;apply sameb_refl].
   eapply xsame;[apply sameb_refl| |].
   2:{ eapply xtrans;[apply place_leaf with (v:=2*v);unfold K,B;side|].
       apply place_leaf with (v:=2*v+1);unfold K,B;side. }
   unfold K,B. same.
 - replace (3 + ((2*v+2-T) - (2*v-T))) with (1+3) by lia.
   eapply xtrans;[|apply X;apply sameb_refl].
   eapply xsame;[apply sameb_refl| |].
   2:{ apply place_leaf with (v:=2*v+1);unfold K,B;side. }
   unfold K,B. same.
 - replace (3 + ((2*v+2-T) - (2*v-T))) with 3 by lia.
   apply X. unfold K,B. same.
Qed.

Lemma clear_level sp T k : k<=p -> 2*p<=T<=4*p -> 2*p+1<=sp ->
 xreach sp (K T p) (K T (p+k)) (3*k + ((2*(p+k)-T) - (2*p-T))).
Proof.
 intros Kk T0 R. induction k as [|k IH].
 - replace (3*0 + ((2*(p+0)-T) - (2*p-T))) with 0 by lia. rewrite Nat.add_0_r. apply xnil.
 - replace (3*S k + ((2*(p+S k)-T) - (2*p-T))) with
     ((3*k + ((2*(p+k)-T) - (2*p-T))) + (3 + ((2*(p+k)+2-T) - (2*(p+k)-T)))) by lia.
   eapply xtrans;[apply IH;lia|].
   replace (p+S k) with (S (p+k)) by lia. apply clear_step;lia.
Qed.

Theorem clear sp T : 2*p<=T<=4*p -> 2*p+1<=sp ->
 xreach sp (seq 1 (T-1)) [1] (4*p-2 + (4*p-T)).
Proof.
 intros T0 R. pose proof two_p.
 replace (4*p-2 + (4*p-T)) with ((p-2) + (3*p + ((2*(p+p)-T) - (2*p-T)))) by lia.
 eapply xtrans.
 - eapply xsame;[|apply sameb_refl|apply (clear_inner sp T (p-2));lia]. unfold J. same.
 - eapply xsame;[|apply sameb_refl|].
   2:{ replace [1] with (K T (p+p)).
       + apply clear_level;lia.
       + unfold K,B. replace (2*p-(p+p)) with 0 by lia. replace (T-2*(p+p)) with 0 by lia.
         reflexivity. }
   replace (2+(p-2)) with p by lia. unfold J,K,B. same.
Qed.

Lemma play_of sp C k : xreach sp [] C k ->
 exists ms D, gplay pr sp [] ms 0 D /\ length ms = k /\ NoDup D /\ sameb D C.
Proof.
 intro X. destruct (X [] (NoDup_nil _) (sameb_refl _)) as (ms&D&P&L&S0).
 exists ms,D. split;[exact P|split;[exact L|split;[exact (gplay_nodup _ _ _ _ _ _ P (NoDup_nil _))|exact S0]]].
Qed.

Theorem targets_drop s : 2*p+1<=s -> targets (S g) s.
Proof.
 intro S0. pose proof two_p. unfold targets. cbv zeta. rewrite top_is. split.
 - set (T:=Nat.min s (4*p-1)+1).
   destruct (play_of s _ _ (xtrans _ _ _ _ _ _ (fill s T ltac:(lia) ltac:(lia) ltac:(lia))
       (clear s T ltac:(lia) ltac:(lia)))) as (ms&D&P&L&N&E).
   exists ms. rewrite (only_one D N E) in P. split;[exact P|]. rewrite L. lia.
 - set (T:=Nat.min (4*p-1) (s-2)+1).
   destruct (play_of (s-1) _ _ (fill (s-1) T ltac:(lia) ltac:(lia) ltac:(lia))) as (ms&D&P&L&N&E).
   exists ms,D. split;[exact P|]. split;[apply E;rewrite in_seq;lia|].
   split;[pose proof (sameb_length _ _ N E) as Z;rewrite seq_length in Z;lia|]. rewrite L. lia.
Qed.
End Drop.

Lemma targets_small : targets 1 4.
Proof.
 split.
 - assert (E:CountedPlays.replay (tpreds 1) 4 [] [2;3;1;3;2]=Some (0,[1])) by (vm_compute;reflexivity).
   destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&W).
   exists w. split;[exact P|]. rewrite W. reflexivity.
 - assert (E:CountedPlays.replay (tpreds 1) 3 [] [2;3;1;3]=Some (0,[1;2])) by (vm_compute;reflexivity).
   destruct (CountedPlays.replay_sound _ _ _ _ _ _ E) as (w&P&W).
   exists w,[1;2]. split;[exact P|]. split;[left;reflexivity|]. split;[cbn;lia|]. rewrite W. reflexivity.
Qed.

(* Every room of at least 2^h + 1 pennies, and at least 4. *)
Theorem targets_from h s : 0<h -> 2^h+1<=s -> 4<=s -> targets h s.
Proof.
 intros H S0 S4. destruct h as [|[|g]];[lia| |].
 - destruct (Nat.eq_dec s 4) as [->|N];[exact targets_small|].
   apply targets_big. cbn. lia.
 - apply targets_drop;[lia|]. rewrite Nat.pow_succ_r' in S0. lia.
Qed.

Section Unconditional.
Variable h : nat.
Local Notation a := (2^(S h)).

Theorem one_mark_time s : 0<h -> 2^h+1<=s -> 4<=s -> optimal (S h) s.
Proof. intros H S0 S4. apply exact_time;[exact H|lia|exact (targets_from h s H S0 S4)]. Qed.

Theorem first_comparison s t0 t1 t2 : 0<h -> 4<=s -> 2*a+1<=3*s ->
 least h s 0 t0 -> least h s 1 t1 -> least h s 2 t2 -> t1-t2 <= t0-t1.
Proof.
 intros H S4 R. assert (S0:2^h+1<=s).
 { rewrite Nat.pow_succ_r' in R. assert (2<=2^h) by
     (pose proof (Nat.pow_le_mono_r 2 1 h ltac:(lia) H) as E;rewrite Nat.pow_1_r in E;exact E). lia. }
 exact (second_mark_saves_no_more h s t0 t1 t2 H ltac:(lia) (targets_from h s H S0 S4) R).
Qed.
End Unconditional.
Print Assumptions targets_from.
Print Assumptions one_mark_time.
Print Assumptions first_comparison.
