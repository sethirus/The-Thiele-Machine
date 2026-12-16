(* An exact clock for a directed graph with nonnegative edge prices.
   At each tick process only strict price improvements. *)
From Coq Require Import Arith Lia List.
Require Import UniversalCertificationCost.
Section Search.
Context {X:Type} (edge:X->X->nat->Prop) (start:X) (cap:nat).
Inductive walk : X -> nat -> nat -> Prop :=
 | begin : walk start 0 0
 | step x y t b c : walk x t b -> edge x y c -> walk y (S t) (b+c).

(* kept y t b records an expansion at time t, not merely a proposal. *)
Variable kept : X -> nat -> nat -> Prop.
Inductive offer : X -> nat -> nat -> Prop :=
 | seed : offer start 0 0
 | extend x y t b c : kept x t b -> edge x y c -> b+c<=cap ->
                       offer y (S t) (b+c).

(* Only the least incoming price in a layer survives. It must also
   strictly improve on every earlier expansion of this vertex. *)
Hypothesis update : forall y t b, kept y t b <->
  offer y t b /\
  (forall d, offer y t d -> b<=d) /\
  (forall r d, kept y r d -> r<t -> b<d).

Lemma sound y t b : kept y t b -> walk y t b /\ b<=cap.
Proof.
 revert y b. induction t;intros y b K;apply update in K;destruct K as [O _].
 - inversion O;subst. split;[constructor|lia].
 - inversion O;subst. split;[|assumption].
   econstructor;[apply IHt|];eassumption.
Qed.

Hypothesis offer_dec : forall y t b, {offer y t b}+{~offer y t b}.
Hypothesis kept_dec : forall y t b, {kept y t b}+{~kept y t b}.

Lemma prior y t m : (forall r d, kept y r d -> r<t -> m<d) \/
 (exists r d, kept y r d /\ r<t /\ d<=m).
Proof.
 assert (row:forall r n, (forall d, kept y r d -> n<d) \/
                        (exists d, kept y r d /\ d<=n)).
 { intros r n. induction n.
   - destruct (kept_dec y r 0).
     + right;exists 0;auto.
     + left;intros [|d] H;[contradiction|lia].
   - destruct IHn as [H|(d&K&L)].
     + destruct (kept_dec y r (S n)).
       * right;exists (S n);auto.
       * left. intros d K. specialize (H _ K).
         destruct (Nat.eq_dec d (S n));[congruence|lia].
     + right;exists d;auto. }
 induction t as [|t IH];[left;lia|].
 destruct IH as [A|(r&d&K&T&E)].
 - destruct (row t m) as [B|(d&K&D)].
   + left;intros r d K H. destruct (Nat.eq_dec r t);[subst;auto|eapply A;eauto;lia].
   + right;exists t,d;auto.
 - right;exists r,d;auto.
Qed.

Lemma cheaper y t b : offer y t b ->
 exists r d, kept y r d /\ r<=t /\ d<=b.
Proof.
 intro O.
 assert (least : exists m, offer y t m /\ m<=b /\
                     forall d, offer y t d -> m<=d).
 { (* No decision procedure on X is needed to select the minimum.
      Use the decidable finite queue test below. *)
   clear - O offer_dec. revert O.
   induction b using lt_wf_ind. intro O.
   assert (scan:forall n, (exists j, j<n /\ offer y t j) \/
                              forall j, offer y t j -> n<=j).
   { induction n; [right;lia|].
     destruct IHn as [(j&D&P)|L].
     - left;exists j;auto.
     - destruct (offer_dec y t n) as [T|T].
       + left;exists n;auto.
       + right;intros j P;specialize (L _ P).
         destruct (Nat.eq_dec j n);[congruence|lia]. }
   destruct (scan b) as [(j&D&P)|L].
   - destruct (H j D P) as (m&M&E&U). exists m;repeat split;auto;lia.
   - exists b;auto. }
 destruct least as (m&M&D&L).
 destruct (prior y t m) as [P|(r&d&K&A&B)].
 - exists t,m. split;[apply update|];auto.
 - exists r,d. split;[assumption|lia].
Qed.

Lemma complete y t b : walk y t b -> b<=cap ->
 exists r d, kept y r d /\ r<=t /\ d<=b.
Proof.
 intro W. induction W;intro B.
 - apply cheaper. constructor.
 - destruct (IHW ltac:(lia)) as (r&d&K&T&A).
   destruct (cheaper y (S r) (d+c) (extend _ _ _ _ _ K H ltac:(lia)))
     as (s&e&P&U&F).
   exists s,e. split;[assumption|lia].
Qed.

Theorem deadline y t b : b<=cap ->
 ((exists r d, walk y r d /\ r<=t /\ d<=b) <->
  (exists r d, kept y r d /\ r<=t /\ d<=b)).
Proof.
 intro B;split; intros (r&d&P&A&D).
 - destruct (complete _ _ _ P ltac:(lia)) as (s&e&K&U&F).
   exists s,e. split;[assumption|lia].
 - exists r,d. split;[apply sound|];auto.
Qed.

Theorem corner y t b : kept y t b ->
 forall r d, walk y r d -> r<=t -> d<=b -> r=t /\ d=b.
Proof.
 intros K r d P A D. destruct (sound _ _ _ K) as [_ B].
 destruct (complete _ _ _ P ltac:(lia)) as (s&e&L&U&F).
 destruct (proj1 (update _ _ _) K) as (_&M&N).
 destruct (Nat.eq_dec s t).
 - subst s. apply update in L. destruct L as [O _]. specialize (M _ O). lia.
 - specialize (N s e L ltac:(lia)). lia.
Qed.
End Search.
Print Assumptions deadline.
Print Assumptions corner.

(* The same time and price test on instruction words. *)
Section Machine.
Variable M:CertificationSystem.
Definition next (x y:cs_state M) (c:nat) :=
  exists i, cs_step M x i=y /\ cs_cost M i=c.
Theorem word x y t b : walk next x y t b <->
  exists p, cs_run M p x=y /\ length p=t /\ cs_total_cost M p=b.
Proof.
 split.
 - intro W. induction W.
   + exists nil;auto.
   + destruct H as (i&<-&<-). destruct IHW as (p&<-&<-&<-).
     exists (p++i::nil). rewrite cs_run_app, cs_total_cost_app, app_length.
     simpl;repeat split;lia.
 - intros (p&<-&<-&<-). induction p using rev_ind.
   + constructor.
   + rewrite cs_run_app, cs_total_cost_app, app_length. simpl.
     rewrite Nat.add_1_r,Nat.add_0_r.
     econstructor;[exact IHp|exists x0;auto].
Qed.
End Machine.
Print Assumptions word.

(* Write a = 2^h, so N = 2*a-1. Compare the two formulae, even
   before checking whether their schedules fit. At s=a using 2*s-1
   slots without marks puts down every node simultaneously. The
   one-mark formula still needs one repeated placement. *)
Definition one_gap a s := Nat.max (2*a - 2*s) (a+1-s).
Definition more_gap a s := 2*a-1 - (2*s-1).

Theorem compare_gaps a s : 0<s ->
  one_gap a s = more_gap a s + (if Nat.eqb a s then 1 else 0).
Proof.
 intro P. unfold one_gap, more_gap.
 destruct (Nat.eqb_spec a s);lia.
Qed.

(* Match the construction's length wherever each child can reach its
   corresponding floor. Its first leg is clean. The second leg has
   two fewer places at the visit and can be played backwards. *)
Theorem splice_time a s : 2<=a -> 2<=s ->
 let child := a-1 in
 (2*child-1 + 2*(child-s)) +
 2*(2*child - Nat.min child (s-2)) + 2 =
 2*(2*a-1)-1 + 2*one_gap a s.
Proof. unfold one_gap. cbv zeta. lia. Qed.
Print Assumptions compare_gaps.
Print Assumptions splice_time.
