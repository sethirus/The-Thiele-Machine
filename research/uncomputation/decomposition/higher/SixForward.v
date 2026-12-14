From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll LongBoard Shared SixStrip SixLaw Double Footprint StepProof StripLock Two.
Import ListNotations TriangleFive ConfinedPlay.
Definition fits C := reads 0 (flags C line) two6=true.
Definition safe C := admits two0 (bottom C).
Definition bounded n C := forall x, In x C -> x<n.
Lemma no_high C : fits C -> ~In 163 C.
Proof.
 intros H;change (reads 0 (flags C (163::tl line)) two6=true) in H.
 eapply excludes_head;[exact far_empty|exact H].
Qed.
Lemma blanks : admits two0 [].
Proof. vm_compute;reflexivity. Qed.
Lemma extra x C ys : In x C -> NoDup (x::ys) -> occupied (flags C ys)+1<=length C.
Proof. intros I N. pose proof (flags_space _ N C) as bound. unfold flags in *. cbn [map occupied] in bound. rewrite (proj2 (memb_spec _ _) I) in bound. lia. Qed.
Lemma room C : ~safe C -> occupied (flags C line)+1<=length C.
Proof.
 intro H;destruct (bottom C) as [|x xs] eqn:E;[apply False_ind,H;unfold safe;rewrite E;apply blanks|].
 assert (V:In x (bottom C)) by (rewrite E;left;auto).
 apply filter_In in V as [I L]. unfold below in L;apply Nat.ltb_lt in L.
 assert (N:NoDup (x::line)).
 { constructor;unfold line,SixtyFour.field;[rewrite <- in_rev,in_seq;lia|apply NoDup_rev,seq_NoDup]. }
 exact (extra _ _ _ I N).
Qed.
Lemma safe_step C m D : gmstep graph 7 C m D 0 -> length C<=7 -> safe C -> safe D.
Proof.
 intros H L K.
 assert (P:gplay graph 7 C [m] 0 D) by (eapply gplay_cons with (w:=0) (M:=0);[exact H|constructor]).
 pose proof (restrict_play graph below inputs _ _ _ _ _ P) as Q.
 eapply stay;[exact stable0|exact Q|inversion H;reflexivity| |exact K].
 unfold branch_board;pose proof (filter_length_le below C);lia.
Qed.
Lemma line_stored x : In x line -> graph x<>[].
Proof.
 unfold line,SixtyFour.field;rewrite <-in_rev,in_seq;intros L. unfold graph.
 rewrite (proj2 (Nat.ltb_ge x 100) ltac:(lia)). destruct (x=?100);discriminate.
Qed.
Local Opaque line graph.
Lemma forward C m D : gmstep graph 7 C m D 0 -> length C<=7 -> ~safe C -> fits C -> fits D.
Proof.
 intros step L H A. pose proof (room _ H) as bound.
 inversion step as [C0 v V F R B|C0 v V R|];subst;unfold fits in *.
 - destruct (in_dec Nat.eq_dec v line) as [X|X].
   + eapply preserves_sound.
     * eapply (set_flags line graph C (v::C) v true);[exact line_stored|exact R|apply memb_false;exact F|apply memb_spec;left;reflexivity|apply add_member].
     * exact (six_closed _ X true).
     * lia.
     * exact A.
   + rewrite (outside_on line _ _ _ X (add_member C v));assumption.
 - destruct (in_dec Nat.eq_dec v line) as [X|X].
   + eapply preserves_sound.
     * eapply (set_flags line graph C (del v C) v false);[exact line_stored|exact R|apply memb_spec;exact V|apply memb_false;intro E;apply in_del in E;tauto|apply lift_member].
     * exact (six_closed _ X false).
     * lia.
     * exact A.
   + rewrite (outside_on line _ _ _ X (lift_member C v));assumption.
Qed.
Local Transparent graph.
Lemma under n C m D a : 146<=n -> bounded n C -> ~In (n-1) C ->
 gmstep graph 7 C m D a -> bounded n D.
Proof.
 intros L B no act x I.
 inversion act as [C0 v V F R U| |];subst;try (apply in_del in I;apply B;tauto).
 destruct I as [<-|I];[|auto]. destruct (le_dec n v);[|lia].
 assert (rule:forall y, 101<=y -> graph y=[y-1]).
 { intros y Y;unfold graph;rewrite (proj2 (Nat.ltb_ge y 100) ltac:(lia)),
     (proj2 (Nat.eqb_neq y 100) ltac:(lia));auto. }
 destruct (R (v-1) ltac:(rewrite rule by lia;left;auto)) as [G|G].
 - rewrite rule in G by lia;discriminate.
 - specialize (B _ G). replace (n-1) with (v-1) in no by lia;tauto.
Qed.
