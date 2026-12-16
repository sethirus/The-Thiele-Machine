(* Remove repeated placements while charging at most one extra place
   per repetition. The final board can be ordered differently. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap.
Import ListNotations.
Section Once.
Variable pred:nat->list nat.
Variable s:nat.
Notation play:=(gplay pred).

Definition holds (past board future kept:list nat) :=
 forall y, In y kept <-> In y board \/ (In y past /\ In y future).

Lemma size_bound seen A later B spare :
 holds seen A later B -> NoDup B ->
 length (extra (seen++later))<=spare ->
 length B<=length A + spare.
Proof.
 intros H D S.
 assert (K:incl B (A++extra (seen++later))).
 { intros x X. apply in_or_app. apply H in X. destruct X as [P|[P Q]];auto.
   right;apply doubled;auto. }
 pose proof (NoDup_incl_length D K). rewrite app_length in H0. lia.
Qed.

Lemma keep A B v : incl A B ->
 (forall u, In u (pred v) -> covered pred A u) ->
 (forall u, In u (pred v) -> covered pred B u).
Proof.
 intros I H u U. specialize (H u U). unfold covered in *;firstorder.
Qed.

Lemma check_all B l :
 (forall u, In u l -> covered pred B u) \/
 (exists u, In u l /\ ~covered pred B u).
Proof.
 induction l as [|v l IH];[left;contradiction|].
 destruct IH as [A|(x&I&N)];[|right;exists x;simpl;auto].
 destruct (in_dec Nat.eq_dec v B).
 - left. intros x [<-|I];[right|apply A];auto.
 - destruct (pred v) eqn:E.
   + left. intros x [<-|I];[left|apply A];auto.
   + right;exists v;split;[left;auto|unfold covered;intuition congruence].
Qed.

Lemma take_off cap B v d :
 In v B -> (d=0 -> forall u, In u (pred v) -> covered pred B u) ->
 exists a e, gmstep pred cap B a (del v B) e /\ e<=d /\ placed [a]=[].
Proof.
 intros I F. destruct (check_all B (pred v)) as [K|H].
 - exists (Unplace v),0. split;[apply gmstep_unplace;assumption|split;[lia|reflexivity]].
 - exists (Merge v),1. split;[apply gmstep_merge;assumption|]. split;[|reflexivity].
   destruct H as (u&U&N). destruct d;[exfalso;apply N;auto|lia].
Qed.

Definition once_from seen w v :=
 NoDup (placed v) /\
 forall x, In x (placed v)<-> In x (placed w) /\ ~In x seen.

Lemma simulation A w m C : play s A w m C -> forall seen B spare,
 incl A seen -> NoDup B -> holds seen A (placed w) B ->
 length (extra (seen++placed w))<=spare ->
 exists v n D, play (s+spare) B v n D /\ n<=m /\ sameb D C /\ once_from seen w v.
Proof.
 intro P. induction P as [A|A a X d w m C G P IH];intros seen B spare I N H S0.
 - exists [],0,B. split;[constructor|]. split;[lia|]. split.
   + intro x. specialize (H x);simpl in H;tauto.
   + split;[constructor|simpl;tauto].
 - assert (AB:incl A B) by (intros u U;apply H;auto).
   destruct a as [v|v|v].
   { inversion G as [A' x V F R L| |];subst.
     assert (I':incl (v::A) (seen++[v])).
     { intros y Y. apply in_or_app. destruct Y as [<-|Y];simpl;auto. }
     replace (seen++placed (Place v::w)) with ((seen++[v])++placed w) in S0
       by (rewrite <-app_assoc;reflexivity).
     destruct (in_dec Nat.eq_dec v seen) as [T|T].
     * assert (H':holds (seen++[v]) (v::A) (placed w) B).
       { intro y. rewrite (H y), in_app_iff. simpl. destruct (Nat.eq_dec v y);subst;tauto. }
       destruct (IH _ _ _ I' N H' S0) as (p&n&D&Q&J&K&Dp&M).
       exists p,n,D. split;[assumption|]. split;[lia|]. split;[auto|].
       split;[auto|]. intro y. rewrite M,in_app_iff. simpl.
       destruct (Nat.eq_dec v y);subst;tauto.
     * assert (E:~In v B) by (rewrite (H v);tauto).
       assert (H':holds (seen++[v]) (v::A) (placed w) (v::B)).
       { intro y. rewrite in_app_iff. simpl. rewrite (H y). simpl;tauto. }
       destruct (IH _ _ _ I' (NoDup_cons v E N) H' S0) as (p&n&D&Q&J&K&Dp&M).
       assert (G':gmstep pred (s+spare) B (Place v) (v::B) 0).
       { constructor;[auto|auto|exact (keep _ _ _ AB R)|].
         rewrite <-app_assoc in S0. pose proof (size_bound _ _ _ _ _ H N S0). lia. }
       exists (Place v::p), (0+n),D. split;[econstructor;eauto|].
       split;[lia|]. split;[auto|]. split.
       -- simpl. constructor;[rewrite M,in_app_iff;simpl;tauto|assumption].
       -- intro y. simpl. rewrite M,in_app_iff. simpl.
          destruct (Nat.eq_dec v y);subst;tauto. }
   all: assert (A0:In v A /\ X=del v A /\ (d=0 -> forall u,In u (pred v) -> covered pred B u))
      by (inversion G;subst;repeat split;try discriminate;auto;intros;eapply keep;eauto).
   all: destruct A0 as [U [-> D0]].
   all: assert (I':incl (del v A) seen) by
        (intros y Y;apply in_del in Y;apply I;tauto).
   all: assert (T:In v seen) by auto.
   all: cbn [placed] in H,S0 |- *.
   all: destruct (in_dec Nat.eq_dec v (placed w)) as [W|W].
   all: try solve [
     assert (H':holds seen (del v A) (placed w) B) by
       (intro y;rewrite (H y),in_del;destruct (Nat.eq_dec v y);subst;intuition congruence);
     destruct (IH _ _ _ I' N H' S0) as (p&n&D&Q&J&K&Dp&M);
     exists p,n,D;split;[exact Q|];split;[lia|];split;[auto|];split;[auto|exact M]].
   all: assert (H':holds seen (del v A) (placed w) (del v B)) by
       (intro y;rewrite !in_del,(H y);destruct (Nat.eq_dec v y);subst;intuition congruence).
   all: assert (N':NoDup (del v B)) by (apply NoDup_filter;auto).
   all: destruct (IH _ _ _ I' N' H' S0) as (p&n&D&Q&J&K&Dp&M).
   all: destruct (take_off (s+spare) B v d (AB _ U) D0) as (f&e&G'&B0&O).
   all: exists (f::p),(e+n),D;split;[econstructor;eauto|];split;[lia|];split;[auto|];
         destruct f;[discriminate| |];split;[assumption|exact M|assumption|exact M].
Qed.

Theorem replace w m C : play s [] w m C ->
 exists v n D, play (s+length (extra (placed w))) [] v n D /\ n<=m /\
 sameb D C /\ NoDup (placed v) /\ (forall x, In x (placed v)<-> In x (placed w)).
Proof.
 intro P.
 destruct (simulation _ _ _ _ P [] [] (length (extra (placed w)))
   ltac:(intros x X;contradiction) (NoDup_nil _) ltac:(intro x;simpl;tauto)
   (Nat.le_refl _)) as (v&n&D&Q&J&K&N&M).
 exists v,n,D. repeat split;auto;try apply K.
 - intro U. apply M in U;tauto.
 - intro U. apply M;simpl;tauto.
Qed.
End Once.
Print Assumptions replace.
