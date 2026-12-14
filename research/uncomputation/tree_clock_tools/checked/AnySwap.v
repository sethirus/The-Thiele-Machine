From Coq Require Import List Arith Lia Bool PArith Sorting.Permutation.
Require Import ch22_toll.
Import TreeSymmetry ListNotations.

(* A positive address begins with 1. Only the first bit below the chosen
   fork changes. A prefix up to the fork is fixed, and no longer address
   turns into the fork. The induction reads the last bit first. *)
Lemma fixed_small r p : Pos.to_nat p <= Pos.to_nat r -> flip r p=p.
Proof.
 induction p as [p IH|p IH|]; intro H;[rewrite Pos2Nat.inj_xI in H|rewrite Pos2Nat.inj_xO in H|reflexivity];
 pose proof (Pos2Nat.is_pos p);cbn [flip];
 rewrite (proj2 (Pos.eqb_neq p r) ltac:(intro E;subst;lia)), IH;auto;lia.
Qed.
Lemma higher r p : Pos.to_nat r < Pos.to_nat p ->
 Pos.to_nat r < Pos.to_nat (flip r p).
Proof.
 induction p as [p IH|p IH|];intro H;[rewrite Pos2Nat.inj_xI in H|rewrite Pos2Nat.inj_xO in H|exact H];
 cbn [flip];destruct (Pos.eqb p r) eqn:E;
 rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;pose proof (Pos2Nat.is_pos p).
 - apply Pos.eqb_eq in E;subst;lia.
 - destruct (le_dec (Pos.to_nat p) (Pos.to_nat r));[rewrite fixed_small by auto|];lia.
 - apply Pos.eqb_eq in E;subst;lia.
 - destruct (le_dec (Pos.to_nat p) (Pos.to_nat r));[rewrite fixed_small by auto|];lia.
Qed.
Lemma same r p : Pos.eqb (flip r p) r = Pos.eqb p r.
Proof.
 destruct (le_dec (Pos.to_nat p) (Pos.to_nat r)) as [L|L];[now rewrite fixed_small|].
 assert (H:=higher r p ltac:(lia)).
 rewrite (proj2 (Pos.eqb_neq (flip r p) r) ltac:(intro E;rewrite E in H;lia)).
 symmetry;apply Pos.eqb_neq;intro;subst;lia.
Qed.
Lemma flip_twice r p : flip r (flip r p)=p.
Proof.
 induction p as [p IH|p IH|];cbn [flip];auto;
 destruct (Pos.eqb p r) eqn:E;cbn [flip];rewrite ?same,E;congruence.
Qed.
Lemma same_level r h p : Pos.to_nat p < 2^h -> Pos.to_nat (flip r p) < 2^h.
Proof.
 revert p. induction h as [|h IH];intro p;pose proof (Pos2Nat.is_pos p).
 - cbn; lia.
 - rewrite Nat.pow_succ_r by lia;destruct p as [p|p|];[rewrite Pos2Nat.inj_xI|rewrite Pos2Nat.inj_xO|auto];
   intro N;specialize (IH p ltac:(lia));cbn [flip];destruct (Pos.eqb p r);
   rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;lia.
Qed.
(* The arithmetic model also has 0 and off-board numbers. They stay fixed.
   The positive addresses in the tree remain within the same level. *)
Lemma effect h r p : Pos.to_nat p<2^(S h) ->
 swap h r (Pos.to_nat p)=Pos.to_nat (flip (Pos.of_nat r) p).
Proof.
 intros H;unfold swap,bound.
 rewrite (proj2 (Nat.eqb_neq (Pos.to_nat p) 0) ltac:(pose proof (Pos2Nat.is_pos p);lia)),
 (proj2 (Nat.leb_gt _ _) H),Pos2Nat.id. reflexivity.
Qed.
Lemma perm h r v : swap h r (swap h r v)=v.
Proof.
 destruct (Nat.eq_dec v 0) as [->|V];[reflexivity|].
 destruct (lt_dec v (2^S h)) as [H|H].
 - set (p:=Pos.of_nat v). replace v with (Pos.to_nat p) in H|-* by (apply Nat2Pos.id;auto).
   rewrite effect by auto. rewrite effect by now apply same_level. now rewrite flip_twice.
 - assert (E:swap h r v=v) by
    (unfold swap,bound; rewrite (proj2 (Nat.leb_le (2^S h) v) ltac:(lia)),orb_true_r;reflexivity).
   now rewrite E.
Qed.
Lemma kids h r v u : In u (tpreds h v) -> In (swap h r u) (tpreds h (swap h r v)).
Proof.
 unfold tpreds at 1. destruct ((v=?0)||(2^S h <=? v)) eqn:E;[contradiction|].
 apply orb_false_iff in E as [L G]. apply Nat.eqb_neq in L. apply Nat.leb_gt in G.
 set (p:=Pos.of_nat v); replace v with (Pos.to_nat p) in G|-* by (apply Nat2Pos.id;auto).
 rewrite effect by auto. unfold tpreds.
 assert (B:=same_level (Pos.of_nat r) (S h) p G).
 rewrite (proj2 (Nat.eqb_neq (Pos.to_nat (flip (Pos.of_nat r) p)) 0)
  ltac:(pose proof (Pos2Nat.is_pos (flip (Pos.of_nat r) p));lia)),
  (proj2 (Nat.leb_gt _ _) B). cbn [orb].
 destruct (Pos.to_nat p <? 2^h) eqn:F.
 - apply Nat.ltb_lt in F. rewrite (proj2 (Nat.ltb_lt _ _) (same_level (Pos.of_nat r) h p F)).
   replace (2 * Pos.to_nat p+1) with (Pos.to_nat (xI p)) by (rewrite Pos2Nat.inj_xI;lia).
   rewrite <- Pos2Nat.inj_xO at 1.
   assert (P:Pos.to_nat (xO p)<2^(S h)) by (rewrite Pos2Nat.inj_xO; simpl;lia).
   assert (Q:Pos.to_nat (xI p)<2^(S h)) by (rewrite Pos2Nat.inj_xI; simpl;lia).
   intros [<-|[<-|[]]];[rewrite (effect h r _ P)|rewrite (effect h r _ Q)];
    cbn [flip];destruct (Pos.eqb p (Pos.of_nat r)) eqn:W; try (apply Pos.eqb_eq in W;rewrite W,fixed_small by lia); rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;
    first [left;lia|right;left;lia].
 - apply Nat.ltb_ge in F.
   destruct (Pos.to_nat (flip (Pos.of_nat r) p) <? 2^h) eqn:X.
   + apply Nat.ltb_lt in X. apply (same_level (Pos.of_nat r)) in X. rewrite flip_twice in X;lia.
   + intros [<-|[]];left;reflexivity.
Qed.
Theorem all_height_swap h r cap C ms M D :
  gplay (tpreds h) cap C ms M D ->
  gplay (tpreds h) cap (map (swap h r) C) (map (rename_move (swap h r)) ms) M (map (swap h r) D) /\
  length (map (rename_move (swap h r)) ms)=length ms /\
  length (map (swap h r) D)=length D /\ (In 1 (map (swap h r) D) <-> In 1 D).
Proof.
  intro G. split.
  - exact (rename_play _ _ (perm h r) (kids h r) _ _ _ _ _ G).
  - rewrite !map_length. split; [reflexivity|]. split; [reflexivity|].
    assert (root : swap h r 1=1) by (unfold swap; destruct ((1=?0)||(bound h <=? 1)); reflexivity).
    rewrite <- root at 1. apply image_in,perm.
Qed.
Print Assumptions all_height_swap.

Section Paths.
Variables h cap : nat.
Definition board := list nat.
Local Notation step := (gmstep (tpreds h) cap).
Local Notation play := (gplay (tpreds h) cap).

(* Reordering a board preserves absence, coverage and the number of slots.
   Removing the selected address on both sides leaves a reordering. *)
Lemma perm_del C D v : Permutation C D -> Permutation (del v C) (del v D).
Proof.
  unfold del. induction 1; simpl.
  - constructor.
  - destruct (negb (x =? v)); auto.
  - destruct (negb (x =? v)),(negb (y =? v)); auto using perm_swap.
  - now transitivity (filter (fun x => negb (x =? v)) l').
Qed.

Lemma perm_step C m D w : step C m D w ->
  forall X, Permutation C X -> exists Y, step X m Y w /\ Permutation D Y.
Proof.
  intro H. destruct H as [C v N V R L|C v V R|C v V [u [U X]]]; intros Z P.
  - exists (v::Z). split; [constructor|auto].
    + exact N.
    + intro I. apply V. exact (Permutation_in v (Permutation_sym P) I).
    + intros a A. destruct (R a A) as [E|I];[now left|right;exact (Permutation_in a P I)].
    + now rewrite <- (Permutation_length P).
  - exists (del v Z). split; [constructor|now apply perm_del].
    + exact (Permutation_in v P V).
    + intros a A. destruct (R a A) as [E|I];[now left|right;exact (Permutation_in a P I)].
  - exists (del v Z). split; [constructor|now apply perm_del].
    + exact (Permutation_in v P V).
    + exists u. split; [exact U|]. intros [E|I];apply X;[now left|right;exact (Permutation_in u (Permutation_sym P) I)].
Qed.

(* A representative may change after each move. The list storing a set
   of occupied addresses has no significance of its own. *)
Inductive alike : board -> board -> Prop :=
| order C D : Permutation C D -> alike C D
| mirror C r : alike C (map (swap h r) C)
| chain C D E : alike C D -> alike D E -> alike C E.

Lemma back C D : alike C D -> alike D C.
Proof.
  induction 1.
  - apply order; now symmetry.
  - pose proof (mirror (map (swap h r) C) r) as H.
    rewrite map_map in H. assert (A:map (fun x => swap h r (swap h r x)) C = C).
    + apply eq_trans with (y:=map (fun x=>x) C);[apply map_ext; apply perm|apply map_id].
    + now rewrite A in H.
  - eapply chain; eassumption.
Qed.

Lemma transport C X : alike C X -> forall m D w, step C m D w ->
  exists n Y, step X n Y w /\ alike D Y.
Proof.
  induction 1; intros m B w G.
  - destruct (perm_step _ _ _ _ G _ H) as [Y [S P]].
    exists m,Y. split; [exact S| now apply order].
  - exists (rename_move (swap h r) m),(map (swap h r) B).
    split; [exact (rename_step _ _ (perm h r) (kids h r) _ _ _ _ _ G)|apply mirror].
  - destruct (IHalike1 _ _ _ G) as [n [Y [S A]]].
    destruct (IHalike2 _ _ _ S) as [o [Z [T BZ]]].
    exists o,Z. split;[exact T|eapply chain;eassumption].
Qed.

Lemma goal_same C D : alike C D ->
  length C=length D /\ (In 1 C <-> In 1 D).
Proof.
  induction 1.
  - split;[now apply Permutation_length|].
    split;[apply (Permutation_in 1 H)|apply (Permutation_in 1 (Permutation_sym H))].
  - rewrite map_length. split;[reflexivity|].
    assert (R:swap h r 1=1) by (unfold swap; destruct ((1=?0)||(bound h <=? 1)); reflexivity).
    symmetry. rewrite <- R at 1. apply image_in,perm.
  - split;[destruct IHalike1,IHalike2;congruence|tauto].
Qed.

(* A hop between classes may use a different representative at each end.
   The two counters record the number of moves and the marks. *)
Inductive route : board -> nat -> nat -> board -> Prop :=
| stop C D : alike C D -> route C 0 0 D
| advance C X m Y D t w M : alike C X -> step X m Y w ->
    route Y t M D -> route C (S t) (w+M) D.

Lemma lift_route C t M D : route C t M D -> forall A, alike C A ->
  exists ms B, play A ms M B /\ length ms=t /\ alike D B.
Proof.
  induction 1; intros A CA.
  - exists [],A. split;[constructor|]. split;[reflexivity|].
    eapply chain; [apply back; eassumption|assumption].
  - assert (XA:alike X A) by (eapply chain; [apply back; exact H|exact CA]).
    destruct (transport _ _ XA _ _ _ H0) as [n [Z [G YZ]]].
    destruct (IHroute _ YZ) as [ms [B [P [L E]]]].
    exists (n::ms),B. split; [econstructor; eassumption|]. simpl. auto.
Qed.

Lemma project_route C ms M D : play C ms M D -> route C (length ms) M D.
Proof.
  induction 1; simpl.
  - apply stop,order. reflexivity.
  - eapply advance; [apply order; reflexivity|eassumption|assumption].
Qed.

(* Both goals depend only on root membership and size. This includes a
   zero-length route, repeated changes of representative, and paid moves.
   It makes no assertion that a particular search listed every successor. *)
Theorem same_clocks C t M (clean:bool) :
 (exists D, route C t M D /\ In 1 D /\ (clean=true -> length D=1)) <->
 (exists ms B, play C ms M B /\ length ms=t /\ In 1 B /\ (clean=true -> length B=1)).
Proof.
  split.
  - intros [D [P [R L]]].
    destruct (lift_route _ _ _ _ P C (order C C (Permutation_refl C))) as [ms [B [G [T A]]]].
    destruct (goal_same _ _ A) as [K I]. exists ms,B. rewrite <- K, <- I. auto.
  - intros [ms [B [G [<- [R L]]]]]. exists B. split;[now apply project_route|auto].
Qed.
End Paths.
Print Assumptions same_clocks.
