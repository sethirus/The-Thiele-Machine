(* The dynamic lower bound. Each marked internal site ends a group.
   A site used for more than one paid lift ends only one group. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap.
Import ListNotations.

Definition hits (f:nat->bool) xs:=length (filter f xs).
Definition count xs ys := hits (fun x=>memb x ys) xs.

Lemma cap xs ys : NoDup xs -> count xs ys <= length ys.
Proof.
 intro D. unfold count,hits. apply NoDup_incl_length;[apply NoDup_filter;auto|].
 intros x X. rewrite filter_In,memb_spec in X. tauto.
Qed.

Lemma count_add l r B : count (l++r) B = count l B + count r B.
Proof. unfold count,hits. rewrite filter_app,app_length. reflexivity. Qed.

Lemma one_add v r B :
 count (v::r) B = (if memb v B then 1 else 0) + count r B.
Proof. unfold count,hits;simpl. destruct (memb v B);reflexivity. Qed.

Fixpoint fees w :=
 match w with
 | []=>[]
 | Merge v::xs=>v::fees xs
 | _::xs=>fees xs
 end.

Lemma invoices pred s A w m C : gplay pred s A w m C -> length (fees w)=m.
Proof. intro P. induction P;[auto|]. destruct H;simpl;lia. Qed.
Lemma billed w v : In v (fees w) <-> paid v w.
Proof.
 unfold paid. induction w as [|[x|x|x] w IH];simpl;intuition congruence.
Qed.

Section Costs.
Variable s:nat.
(* The entries are height, marks, size passed up, and sum already charged. *)
Inductive menu : nat -> nat -> nat -> nat -> Prop :=
 | leaf : menu 0 0 1 0
 | open_row d a b i j x y :
   menu d a i x -> menu d b j y ->
   menu (S d) (a+b) (1+i+j) (x+y)
 | close_row d a b i j x y :
   menu d a i x -> menu d b j y ->
   menu (S d) (1+a+b) 1 (x+y+(1+i+j-s)).

(* At the root the last group closes without spending a mark. *)
Definition bound h m z :=
 forall a k x, menu h a k x -> a<=m -> z<=x+(k-s).
Variable h m:nat.
Variable w:list move.
Hypothesis P:gplay (tpreds h) s [] w m [1].
Notation Z := (zone (tpreds h) 1 w).
Notation dup := (extra (placed w)).
Definition covers u C :=
 length C<=s /\ In u C /\ forall y, Z u y -> In y C \/ In y dup.

Lemma includes v u C : covers u C -> Z u v ->
 1 <= (if memb v C then 1 else 0)+(if memb v dup then 1 else 0).
Proof.
 intros (_&_&K) H. destruct (K _ H) as [T|T];apply memb_spec in T;rewrite T;
 destruct (memb v C);simpl;lia.
Qed.

Local Arguments Nat.pow : simpl never.
Lemma price d v u C :
 0<v -> (v+1)*2^d<=2^(S h) ->
 In v (placed w) -> covers u C -> Z u v ->
 (v=1 -> v=u) ->
 exists a k x, menu d a k x /\ a<=count (nodes d v) (fees w) /\
   x<=count (nodes d v) dup /\
   x+k<=count (nodes d v) dup + count (nodes d v) C.
Proof.
 revert v u C;induction d as [|d IH];intros v u C V E I K F G.
 - exists 0,1,0. split;[constructor|]. split;[lia|].
   cbn [nodes]. rewrite !one_add. pose proof (includes _ _ _ K F). split;lia.
 - assert (B: v<2^h).
   { rewrite !Nat.pow_succ_r in E by lia.
     assert (2^d<>0) by (apply Nat.pow_nonzero;lia). nia. }
   assert (step:forall y, y=2*v \/ y=2*v+1 ->
      forall p Q, covers p Q -> Z p y ->
      exists a k x, menu d a k x /\ a<=count (nodes d y) (fees w) /\
      x<=count (nodes d y) dup /\
      x+k<=count (nodes d y) dup + count (nodes d y) Q).
   { intros y Y p Q T U.
     destruct (past _ _ _ _ _ _ P _ I _ (kids _ _ _ V B Y)) as [[]|L].
     apply IH with (u:=p);auto;try lia. rewrite Nat.pow_succ_r in E by lia. nia. }
   cbn [nodes]. rewrite !one_add,!count_add.
   pose proof (includes _ _ _ K F) as Inc.
   destruct (memb v (fees w)) eqn:W.
   + destruct (cut_board _ _ _ _ _ _ P I) as (D&R&J&T).
     assert (O:covers v D) by (unfold covers;auto).
     assert (L:Z v (2*v)) by (eapply down;[constructor|left;auto|apply kids;auto]).
     assert (M:Z v (2*v+1)) by (eapply down;[constructor|left;auto|apply kids;auto]).
     destruct (step _ (or_introl eq_refl) _ _ O L) as (a&i&x&A&U&XX&X).
     destruct (step _ (or_intror eq_refl) _ _ O M) as (b&j&y&H&W1&YY&Y).
     pose proof (cap _ D (distinct (S d) v V)) as Q.
     cbn [nodes] in Q. rewrite one_add,count_add,(proj2 (memb_spec v D) J) in Q.
     exists (1+a+b),1,(x+y+(1+i+j-s)). split;[eapply close_row;eauto|]. repeat split;lia.
   + assert (Q:v=u \/ (v<>1 /\ ~paid v w)).
     { destruct (Nat.eq_dec v 1);[auto|]. right;split;[auto|].
       intro R. apply billed in R. apply memb_spec in R. congruence. }
     assert (L:Z u (2*v)) by (eapply down;[exact F|exact Q|apply kids;auto]).
     assert (M:Z u (2*v+1)) by (eapply down;[exact F|exact Q|apply kids;auto]).
     destruct (step _ (or_introl eq_refl) _ _ K L) as (a&i&x&A&U&XX&X).
     destruct (step _ (or_intror eq_refl) _ _ K M) as (b&j&y&H&W1&YY&Y).
     exists (a+b),(1+i+j),(x+y). split;[eapply open_row;eauto|]. repeat split;lia.
Qed.

Theorem tree_gap z : bound h m z ->
 2*(2^(S h)-1)-1 + 2*z <= length w.
Proof.
 intro M.
 assert (I:In 1 (placed w)).
 { destruct (gplay_held _ _ _ _ _ _ _ P (or_introl eq_refl)) as [[]|[I _]];auto. }
 destruct (cut_board _ _ _ _ _ _ P I) as (C&R&J&T).
 assert (E:(1+1)*2^h<=2^(S h)) by (rewrite Nat.pow_succ_r by lia;lia).
 destruct (price h 1 1 C ltac:(lia) E I ltac:(unfold covers;auto) (top _ _ _ _) ltac:(auto))
    as (a&k&x&A&B&X&K).
 pose proof (distinct h 1 ltac:(lia)) as D.
 pose proof (cap _ (fees w) D) as U.
 rewrite (invoices _ _ _ _ _ _ P) in U.
 specialize (M _ _ _ A ltac:(lia)).
 pose proof (cap _ C D). pose proof (cap _ dup D).
 assert (V:incl (nodes h 1) (nodup Nat.eq_dec (placed w))).
 { intros y Y. apply nodup_In.
   eapply propagate with (h:=h) (d:=h) (v:=1) (A:=fun p=>In p (placed w));[lia|exact E|exact I| |exact Y].
   intros p q _ W L. destruct (past _ _ _ _ _ _ P _ W _ L) as [[]|O];auto. }
 pose proof (NoDup_incl_length D V).
 pose proof (size h 1).
 pose proof (count_extra (placed w)).
 pose proof (gplay_counts _ _ _ _ _ _ P (NoDup_nil _)).
 cbn [length] in *. assert (1<2^(S h)) by (apply Nat.pow_gt_1;lia). lia.
Qed.
End Costs.

(* It is enough to combine two child entries. Selecting the root
   itself cannot improve on the free root cut. *)
Theorem combine s d m z : 1<=s ->
 (forall a b i j x y, menu s d a i x -> menu s d b j y -> a+b<=m ->
                       z<=x+y+(1+i+j-s)) ->
 bound s (S d) m z.
Proof.
 intros S0 P a k x H M. inversion H;subst.
 - eapply P;eauto.
 - replace (1-s) with 0 by lia. rewrite Nat.add_0_r. eapply P;eauto;lia.
Qed.
Print Assumptions tree_gap.
Print Assumptions combine.
