(* A short spine can be climbed after a clean start.
   No assumed formula for the heights of the space jumps. *)
From Coq Require Import Arith Lia Bool List.
Require Import ch22_tree_floors TreeView Fold Crossing Recover Watch Exchange Meeting ParentVisit Savings.
Import ListNotations Routes Trade.
Module Stair.
Notation hold := ParentClock.keep.

Fixpoint stack (l:list picture) x :=
 match l with [] => x | a::z => fork false a (stack z x) end.
Lemma weight l x : load (stack l x)=fold_right (fun a n=>load a+n) 0 l+load x.
Proof. induction l;cbn [stack load one fold_right];lia. Qed.
Lemma add l r x : stack (l++r) x=stack l (stack r x).
Proof. induction l;cbn [stack app];congruence. Qed.
Lemma extra x : top x=false -> load (hold x)=S (load x).
Proof. destruct x as [[]|[]];cbn;intros;try discriminate;lia. Qed.
Lemma held_top x : top (hold x)=true.
Proof. destruct x;reflexivity. Qed.
Lemma off l x : l<>[] -> top (stack l x)=false.
Proof. destruct l;[tauto|reflexivity]. Qed.

Lemma lift l s x n y :
 trip s x n y ->
 trip (fold_right (fun a n=>load a+n) 0 l+s) (stack l x) n (stack l y).
Proof.
 induction l as [|a l IH];cbn [stack fold_right];auto.
 intros T. specialize (IH T). clear T.
 assert (P:forall u v m p,trip u v m p ->
    trip (load a+u) (fork false a v) m (fork false a p)).
 { intros u v m p Q. induction Q;[constructor|].
   eapply go;[apply right_step;eassumption|cbn [load one];lia|auto]. }
 rewrite <-Nat.add_assoc. now apply P.
Qed.

Lemma held_lift l s x n y : l<>[] -> trip s x n y ->
 trip (S (fold_right (fun a n=>load a+n) 0 l+s)) (hold (stack l x)) n (hold (stack l y)).
Proof.
 destruct l as [|a l];[tauto|]. intros _ T.
 cbn [stack hold fold_right]. rewrite <-Nat.add_assoc.
 exact (proj2 (ParentClock.carry _ _ _ _ _ a (lift l _ _ _ _ T) (Nat.le_refl _))).
Qed.

Theorem climb p l x : l<>[] -> length l<=2^p ->
 Forall (fun a=>top a=true) l -> top x=true ->
 exists n,trip (load (stack l x)+S p) (stack l x) n (hold (stack l x)).
Proof.
 induction p as [|p IH] in l,x|-*;intros L B A X.
 - destruct l as [|a [|b l]];[tauto| |cbn in B;lia].
   inversion A;subst. exists 1. cbn [stack hold].
   eapply go;[apply parent;assumption|cbn [load one negb];lia|constructor].
 - destruct (le_dec (length l) (2^p)) as [E|E].
   { destruct (IH l x L E A X) as (n&T). exists n;eapply widen;[exact T|lia]. }
   pose proof (Nat.pow_nonzero 2 p ltac:(lia)) as Z.
   remember (firstn (2^p) l) as left. remember (skipn (2^p) l) as right.
   assert (K:left++right=l) by (subst;apply firstn_skipn).
   assert (I:length left=2^p) by (subst;rewrite firstn_length;lia).
   assert (J:length right=length l-2^p) by (subst;apply skipn_length).
   rewrite Nat.pow_succ_r' in B.
   assert (D:left<>[]) by (intro F;rewrite F in I;cbn in I;lia).
   assert (R:right<>[]) by (intro F;rewrite F in J;cbn in J;lia).
   rewrite <-K, Forall_app in A. destruct A as [M N].
   destruct (IH right x R ltac:(lia) N X) as (i&P).
   destruct (IH left (hold (stack right x)) D ltac:(lia) M (held_top _)) as (j&Q).
   pose proof (extra _ (off right x R)) as G.
   pose proof (reverse_path _ _ _ _ P ltac:(lia)) as V.
   rewrite <-K,add. exists (i+(j+i)).
   eapply chain;[eapply widen;[exact (lift left _ _ _ _ P)|rewrite (weight left);lia]|].
   eapply chain;[eapply widen;[exact Q|rewrite (weight left), (weight left);lia]|].
   eapply widen;[exact (held_lift left _ _ _ _ D V)|rewrite (weight left);lia].
Qed.
Print Assumptions climb.

Definition can h s := exists t p,came h s t p /\ top p=true.
Lemma parent h s : can h s -> exists t,clean (S h) (S (S s)) t.
Proof.
 intros (n&p&T&A). destruct (ParentClock.upper _ _ _ _ T A) as (t&P&_).
 exists t,(hold (blank (S h))). split;[assumption|apply ParentClock.one].
Qed.

(* Build the side answers top down, finishing at height j with the
   same number of free places regardless of the length of the spine. *)
Lemma prepare j d m :
 (exists t,clean j (j+d+1) t) ->
 (forall i,j<=i<j+m -> exists t,clean i (i+d+2) t) ->
 exists l x n,length l=m /\ Forall (fun a=>top a=true) l /\ top x=true /\
   load (stack l x)=S m /\ came (j+m) (j+m+d+1) n (stack l x).
Proof.
 intros Z. induction m as [|m IH];intro H.
 - destruct Z as (t&p&P&L&A). exists [],p,t. rewrite Nat.add_0_r.
   split;[auto|]. split;[constructor|]. auto.
 - destruct (IH ltac:(intros;apply H;lia)) as (l&x&n&K&F&A&B&T).
   destruct (H (j+m) ltac:(lia)) as (t&p&P&L&G).
   exists (p::l),x,(t+n). split;[cbn;lia|]. split;[constructor;auto|].
   split;[auto|]. split;[cbn [stack load one];lia|].
   rewrite Nat.add_succ_r. unfold came. rewrite start_fork. cbn [stack].
   assert (first:forall y i z,trip (j+m+d+2) y i z ->
     trip (S (j+m)+d+1) (fork false y (blank (j+m))) i (fork false z (blank (j+m)))).
   { intros y i z V. induction V;[constructor|].
     eapply go;[apply left_step;eassumption|cbn [load one];rewrite (proj2 (initial (j+m)));lia|auto]. }
   eapply chain;[exact (first _ _ _ P)|].
   replace (S (j+m)+d+1) with (load p+(j+m+d+1)) by lia.
   pose proof (lift [p] _ _ _ _ T) as R;cbn [fold_right stack] in R;rewrite Nat.add_0_r in R;exact R.
Qed.

Theorem extend_reach b d m :
 can b (b+d) -> m<=2^(b+d) -> can (S b+m) (S b+m+d+1).
Proof.
 intros V. induction m as [m IH] using lt_wf_ind;intro B.
 pose proof (parent _ _ V) as A.
 replace (S (S (b+d))) with (S b+d+1) in A by lia.
 assert (H:forall i,S b<=i<S b+m -> exists t,clean i (i+d+2) t).
 { intros i I. destruct (Nat.eq_dec i (S b)) as [->|N].
   - destruct A as (t&T). exists t;eapply widen_clean;[exact T|lia].
   - set (v:=i-S (S b)).
     pose proof (IH v ltac:(unfold v;lia) ltac:(unfold v;lia)) as R.
     pose proof (parent _ _ R) as U.
     replace (S (S b+v)) with i in U by (unfold v;lia).
     replace (S (S (S b+v+d+1))) with (i+d+2) in U by (unfold v;lia).
     exact U. }
 destruct (prepare _ _ _ A H) as (l&x&n&K&F&G&Z&T).
 destruct l as [|a l].
 - exists n,x. exact (conj T G).
 - destruct (climb (b+d) (a::l) x ltac:(discriminate) ltac:(lia) F G) as (t&P).
   exists (n+t),(hold (stack (a::l) x)). split;[|apply held_top].
   eapply chain;[exact T|eapply widen;[exact P|lia]].
Qed.
Print Assumptions extend_reach.
End Stair.
