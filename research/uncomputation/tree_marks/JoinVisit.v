(* Exact interleaving criterion for the two marked branches before a
   visit. Retain heap numbers in both local walks. *)
From Coq Require Import Arith Lia List Bool NArith PArith.
Require Import Weave ch22_toll.
Import ListNotations ConfinedPlay RelativeBranch LastPennyFloor.

Definition side b := branch_board (inside b).
Definition track b := branch_trace (inside b).
Definition own b w := Forall (fun m=>inside b (sq m)=true) w.
Definition mixed w := Forall (fun m=>exists b,inside b (sq m)=true) w.
Definition split (C:list nat) := forall x, In x C -> exists b,inside b x=true.
Fixpoint curve C w :=
 match w with
 | []=>[length C]
 | m::r=>length C::curve (next_board C m) r
 end.
Lemma front C w : exists t,curve C w=length C::t.
Proof. destruct w;eexists;reflexivity. Qed.

Lemma after b C m :
 side b (next_board C m) =
 if inside b (sq m) then next_board (side b C) m else side b C.
Proof.
 destruct m;[unfold side,branch_board;reflexivity|apply filtered_del|apply filtered_del].
Qed.
Lemma track_next b m w : track b (m::w) =
 if inside b (sq m) then m::track b w else track b w.
Proof. reflexivity. Qed.

Section Lanes.
Variable h s:nat.
Local Notation pred := (tpreds (S h)).
Local Notation play := (gplay pred s).
Local Notation step := (gmstep pred s).

Lemma predict C m B p : step C m B p -> B=next_board C m.
Proof. destruct 1;auto. Qed.
Lemma projected b C w p D : play C w p D ->
 play (side b C) (track b w) (branch_marks (inside b) w) (side b D).
Proof.
 exact (restrict_play _ _ (local_feeder h b) _ _ _ _ _).
Qed.

Lemma sum C : split C -> length (side false C)+length (side true C)=length C.
Proof.
 unfold side,branch_board. induction C as [|x C IH];[auto|].
 intros E. destruct (E x (or_introl eq_refl)) as [b H].
 specialize (IH ltac:(intros u U;apply E;right;auto)).
 pose proof (apart _ _ H) as J. cbn [filter]. destruct b;cbn in J;rewrite H,J;cbn [length];lia.
Qed.
Lemma split_step C m b : split C -> inside b (sq m)=true -> split (next_board C m).
Proof.
 intros T I x X. destruct m;cbn [next_board] in X.
 - destruct X as [<-|X];[exists b;exact I|auto].
 - apply in_del in X. apply T;tauto.
 - apply in_del in X. apply T;tauto.
Qed.

Lemma smaller C m D p : step C m D p -> length C<=s -> length D<=s.
Proof.
 destruct 1;intro H0';[simpl;lia| |]. all: eapply Nat.le_trans;[apply del_length_le|auto].
Qed.

Theorem project C w p D : play C w p D -> split C -> length C<=s -> mixed w ->
 weave s (curve (side false C) (track false w)) (curve (side true C) (track true w)).
Proof.
 induction 1 as [C|C m B i w j D E P IH];intros T R H.
 - constructor. rewrite sum by auto;auto.
 - inversion H as [|? ? [b I] W];subst. specialize (IH ltac:(rewrite (predict _ _ _ _ E);eapply split_step;eauto) (smaller _ _ _ _ E R) W).
   rewrite (predict _ _ _ _ E) in IH.
   pose proof (split_step _ _ _ T I) as A.
   pose proof (apart _ _ I) as J. rewrite !track_next.
   destruct b;cbn in J;rewrite I,J;rewrite !after,I,J in IH.
   + destruct (front (side false C) (track false w)) as [r U]. rewrite U in IH|-*.
     apply Weave.right;[rewrite sum by auto;auto|auto].
   + destruct (front (side true C) (track true w)) as [r U]. rewrite U in IH|-*.
     apply Weave.left;[rewrite sum by auto;auto|auto].
Qed.
Lemma restore b C m i X :
 inside b (sq m)=true -> step (side b C) m X i ->
 length (next_board C m)<=s -> step C m (next_board C m) i.
Proof.
 intros V E. inversion E as [A x K F W D|A x H W|A x H D];subst.
 - intro R. constructor;auto.
   + intro I. apply F,filter_In;auto.
   + intros u U. apply (retained_input _ _ (local_feeder h b) _ C _ V U),W,U.
 - intro R. constructor.
   + apply filter_In in H;tauto.
   + intros u U. apply (retained_input _ _ (local_feeder h b) _ C _ V U),W,U.
 - intro R. apply gmstep_merge.
   + apply filter_In in H;tauto.
   + destruct D as (y&Y&L). exists y;split;[auto|]. rewrite (retained_input _ _ (local_feeder h b) _ C _ V Y);auto.
Qed.
Lemma heads a b xs ys : weave s (a::xs) (b::ys) -> a+b<=s.
Proof. inversion 1;auto. Qed.

Definition delivered C D E x y p q :=
 exists w G, play C w (p+q) G /\ mixed w /\ track false w=x /\ track true w=y /\
             side false G=D /\ side true G=E /\ length w=length x+length y.

Theorem combine n : forall C x y p q D E, length x+length y<=n ->
 split C -> own false x -> own true y ->
 play (side false C) x p D -> play (side true C) y q E ->
 weave s (curve (side false C) x) (curve (side true C) y) ->
 delivered C D E x y p q.
Proof.
 induction n as [|n IH];intros C x y p q D E L S0 A B P Q W.
 - destruct x,y;cbn in L;try lia. inversion P;inversion Q;subst.
   exists [],C. split;[constructor|]. split;[constructor|]. repeat split;auto.
 - remember (curve (side false C) x) as a eqn:F.
   remember (curve (side true C) y) as b eqn:G.
   destruct W as [c d K|c d xx yy K U|c d xx yy K U].
   + destruct x,y;try (cbn [curve] in F,G;match goal with
     | T:[_]=_::curve ?X ?Y |- _ => destruct (front X Y) as [r R];rewrite R in T;discriminate
     end).
     inversion P;inversion Q;subst. exists [],C. split;[constructor|]. split;[constructor|]. repeat split;auto.
   + destruct x as [|m x].
     { inversion F;subst. inversion U. }
     inversion A as [|? ? I J];subst.
     inversion P as [|? ? X i ? j ? M T];subst.
     pose proof (apart _ _ I) as O. change (inside true (sq m)=false) in O.
     assert (H:split (next_board C m)) by (eapply split_step;eauto).
     assert (H1:side false (next_board C m)=X).
     { rewrite after,I. symmetry. eapply predict;eauto. }
     assert (H2:side true (next_board C m)=side true C) by (rewrite after,O;auto).
     assert (V:weave s (curve (side false (next_board C m)) x)
               (curve (side true (next_board C m)) y)).
     { rewrite H1,H2,<-G. inversion F. subst. rewrite (predict _ _ _ _ M). exact U. }
     assert (R:length (next_board C m)<=s).
     { rewrite <-(sum _ H).
       destruct (front (side false (next_board C m)) x) as (u&Ha).
       destruct (front (side true (next_board C m)) y) as (v&Hb).
       rewrite Ha,Hb in V. eapply heads;exact V. }
     destruct (IH _ x y j q D E ltac:(cbn in L;lia) H J B ltac:(rewrite H1;exact T)
       ltac:(rewrite H2;exact Q) V) as (w&Z&G1&G2&G3&G4&G5&G6&G7).
     exists (m::w),Z. rewrite !track_next,I,O.
     split;[rewrite <- Nat.add_assoc;econstructor;[eapply restore;eauto|exact G1]|].
     split;[constructor;[eauto|auto]|]. rewrite G3,G4. cbn [length]. repeat split;auto;lia.
   + destruct y as [|m y].
     { inversion G;subst. inversion U. }
     inversion B as [|? ? I J];subst.
     inversion Q as [|? ? X i ? j ? M T];subst.
     pose proof (apart _ _ I) as O. change (inside false (sq m)=false) in O.
     assert (H:split (next_board C m)) by (eapply split_step;eauto).
     assert (H1:side true (next_board C m)=X).
     { rewrite after,I. symmetry. eapply predict;eauto. }
     assert (H2:side false (next_board C m)=side false C) by (rewrite after,O;auto).
     assert (V:weave s (curve (side false (next_board C m)) x)
               (curve (side true (next_board C m)) y)).
     { rewrite H1,H2,<-F. inversion G. subst. rewrite (predict _ _ _ _ M). exact U. }
     assert (R:length (next_board C m)<=s).
     { rewrite <-(sum _ H).
       destruct (front (side false (next_board C m)) x) as (u&Ha).
       destruct (front (side true (next_board C m)) y) as (v&Hb).
       rewrite Ha,Hb in V. eapply heads;exact V. }
     destruct (IH _ x y p j D E ltac:(cbn in L;lia) H A J ltac:(rewrite H2;exact P)
       ltac:(rewrite H1;exact T) V) as (w&Z&G1&G2&G3&G4&G5&G6&G7).
     exists (m::w),Z. rewrite !track_next,I,O.
     split;[replace (p+(i+j)) with (i+(p+j)) by lia;econstructor;[eapply restore;eauto|exact G1]|].
     split;[constructor;[eauto|auto]|]. rewrite G3,G4. cbn [length]. repeat split;auto;lia.
Qed.

Lemma end_ok C w p D : play C w p D -> split C -> mixed w -> split D.
Proof.
 induction 1 as [C|C m X i w j D E P IH];[auto|]. intros T U.
 inversion U as [|? ? [b I] J];subst. apply IH;auto.
 rewrite (predict _ _ _ _ E);eapply split_step;eauto.
Qed.

Definition finish x y D E p q :=
 exists w G, play [] w (p+q) G /\ mixed w /\ track false w=x /\ track true w=y /\
 side false G=D /\ side true G=E /\ length w=length x+length y /\
 play [] (w++[Place 1]) (p+q) (1::G).

Definition tail (w:list move) := tl (curve [] w).
Lemma starts w : curve [] w = 0::tail w.
Proof. destruct w;reflexivity. Qed.
Lemma close_parent G : split G -> In 2 G -> In 3 G -> length G<s ->
 step G (Place 1) (1::G) 0.
Proof.
 intros T I J R.
 assert (N:1<2^S h) by (apply Nat.pow_gt_1;lia).
 constructor.
 - apply tpreds_stored;rewrite Nat.pow_succ_r by lia;lia.
 - intro X. destruct (T _ X) as (b&H). now rewrite root_off in H.
 - destruct (tpreds_cases (S h) 1 (tpreds_stored (S h) 1 ltac:(rewrite Nat.pow_succ_r by lia;lia)))
    as [_ [[_ K]|[X _]]];[|lia].
   rewrite K. intros u [<-|[<-|[]]];right;auto.
 - auto.
Qed.

Theorem criterion x y p q D E :
 own false x -> own true y -> play [] x p D -> play [] y q E ->
 In 2 D -> In 3 E -> length D+length E<s ->
 (finish x y D E p q <-> together s (0::tail x) (0::tail y)=true).
Proof.
 intros A B P Q I J R. rewrite sharing,<- !starts.
 assert (T:split []) by (intros u U;contradiction). split.
 - intros (w&G&run&U&L&K&_). subst x y.
   exact (project _ _ _ _ run T (Nat.le_0_l _) U).
 - intro W.
   destruct (combine (length x+length y) [] x y p q D E (Nat.le_refl _) T A B P Q W)
     as (w&G&run&U&L&K&V&Z&H).
   pose proof (end_ok _ _ _ _ run T U) as S0.
   rewrite <-V in I. rewrite <-Z in J. unfold side,branch_board in I,J.
   apply filter_In in I,J.
   pose proof (sum G S0) as F. rewrite V,Z in F.
   pose proof (close_parent G S0 (proj1 I) (proj1 J) ltac:(lia)) as M.
   exists w,G. repeat split;auto.
   pose proof (gplay_join _ _ _ _ _ _ _ _ _ run
     (gplay_cons _ _ _ _ _ _ _ 0 _ M (gplay_nil _ _ _))) as H0.
   rewrite Nat.add_0_r in H0. exact H0.
Qed.
End Lanes.
Print Assumptions project.
Print Assumptions projected.
Print Assumptions combine.
Print Assumptions criterion.

Lemma side_of x : x<>0 -> x<>1 -> exists b,inside b x=true.
Proof.
 intros A B. unfold inside,rename.
 destruct (N.of_nat x) as [|p] eqn:P;[lia|].
 destruct (view p) as [[b q]|] eqn:E.
 - exists b. destruct b;cbn [Bool.eqb];apply negb_true_iff,Nat.eqb_neq;
     pose proof (Pos2Nat.is_pos q);lia.
 - apply view_root in E;subst;lia.
Qed.

Section Before.
Variable h s:nat.
Local Notation pred := (tpreds (S h)).
Local Notation play := (gplay pred s).

(* A prefix before touching the root contains only branch moves. *)
Lemma before C w p D : play C w p D -> ~In 0 C ->
 Forall (fun m=>sq m<>1) w -> mixed w.
Proof.
 induction 1 as [C|C m X i w j D E P IH];intros Z W;[constructor|].
 inversion W as [|? ? H T];subst.
 assert (N:sq m<>0).
 { destruct E as [C v Q _ _ _|C v F _|C v F _];cbn [sq];intros ->;auto.
 }
 constructor;[apply side_of;auto|]. apply IH;auto.
 rewrite (predict _ _ _ _ _ _ E). destruct m;cbn [sq] in N;cbn [next_board];intro F.
 - cbn [In] in F. intuition congruence.
 - apply in_del in F;tauto.
 - apply in_del in F;tauto.
Qed.

Theorem account C w p D : play C w p D -> mixed w ->
 branch_marks (inside false) w + branch_marks (inside true) w=p /\
 length (track false w)+length (track true w)=length w.
Proof.
 induction 1 as [C|C m X i w j D E P IH];intros W;[split;auto|].
 inversion W as [|? ? [b I] J];subst. destruct (IH J) as [L K].
 pose proof (apart _ _ I) as O. rewrite !track_next.
 destruct E;destruct b;cbn [sq negb] in I,O;cbn [sq branch_marks];
 rewrite I,O;cbn [length];split;lia.
Qed.
End Before.
Print Assumptions before.
Print Assumptions account.
