(* One reading for every stopped state. No comparison of two tapes. *)
From Coq Require Import List Lia Arith.
From Kernel Require Import AxCore AxMerge AxThiele.
From Minimal Require Import HeatOrRoom.
Import ListNotations.

Section Stops.
Context {X : Type} (f : X -> option X).
Definition stopped x := match f x with None => true | _ => false end.
Definition tick x := match f x with None => x | Some y => y end.
Definition box (c : nat) := mk_axsys bool two_pre X unit
  (fun s _ => tick s) (fun _ => c) stopped.
Lemma stays x : stopped x = true -> tick x = x.
Proof. unfold stopped, tick; destruct (f x); congruence. Qed.
Lemma incoming x y : f x = Some y -> stopped y = true ->
    x <> y /\ tick x = tick y.
Proof.
  intros h k.
  split.
  - intro e. subst. unfold stopped in k. rewrite h in k. discriminate.
  - rewrite (stays y k). unfold tick. rewrite h. reflexivity.
Qed.
Lemma follow c n x :
    ax_run (X := box c) (repeat tt n) x = iterF tick n x.
Proof.
  revert x; induction n; intro x; [reflexivity|].
  change (ax_run (X := box c) (repeat tt n) (tick x) = iterF tick (S n) x).
  rewrite IHn. replace (S n) with (n+1) by lia. rewrite iterF_add. reflexivity.
Qed.
Theorem toll_member (starts : X -> Prop) (s : X) n (h : starts s)
    (a : stopped s = false) (b : stopped (iterF tick n s) = true) c :
    ax_a2 (X := box c) -> ax_thiele (box c) starts.
Proof.
  intro price. split.
  - exact price.
  - split.
    + intros x i. apply two_le. change (stopped x = true -> stopped (tick x) = true).
      intro e. rewrite (stays _ e). exact e.
    + exists s, (repeat tt n). split; [exact h|].
      rewrite follow. change (~ bp_le two_pre (stopped (iterF tick n s)) (stopped s)).
      rewrite a,b. discriminate.
Qed.

Theorem membership (starts : X -> Prop) (s : X) n (h : starts s)
    (a : stopped s = false) (b : stopped (iterF tick n s) = true) c :
    (ax_a2 (X := box c) -> c >= 1) /\ (c >= 1 -> ax_thiele (box c) starts).
Proof.
  split.
  - intro p. destruct (thiele_has_a_priced_move _ _ (box c) starts
      (toll_member starts s n h a b c p)) as [i price]. exact price.
  - intro p. apply (toll_member starts s n h a b c). intros x i _. exact p.
Qed.
End Stops.

Section Run.
Context {X : Type} (f : X -> X) (r : X -> bool) (s : X) (m : nat).
Hypothesis keep : forall x, r x = true -> r (f x) = true.
Hypothesis start : r s = false.
Hypothesis later : r (iterF f m s) = true.

Lemma no_lap j : 0 < j -> iterF f j s <> s.
Proof.
  intros pos lap.
  assert (repeat_lap : forall k, iterF f (k*j) s = s).
  { induction k; [reflexivity|]. simpl. rewrite iterF_add, IHk. exact lap. }
  assert (after : forall k, r (iterF f (k+m) s) = true).
  { induction k; [exact later | simpl; apply keep; exact IHk]. }
  specialize (after (m*j-m)). replace (m*j-m+m) with (m*j) in after by nia.
  rewrite repeat_lap, start in after. discriminate.
Qed.

(* Use ordinary classical logic explicitly for the dichotomies. No
   effective test of equality on the states or of all future runs. *)
Variable em : forall P : Prop, P \/ ~P.
Lemma counted n : ~ run_merges X f s n -> forall i j, i<=S n -> j<=S n ->
    iterF f i s = iterF f j s -> i=j.
Proof.
  intros free i. induction i; intros [|j] hi hj h; try reflexivity.
  - symmetry in h. exfalso. exact (no_lap _ (Nat.lt_0_succ _) h).
  - exfalso. exact (no_lap _ (Nat.lt_0_succ _) h).
  - f_equal. apply IHi; try lia. destruct (em (iterF f i s = iterF f j s)); auto.
    exfalso. apply free. exists i,j. repeat split; auto; lia.
Qed.
Theorem fork : (forall i j, iterF f i s = iterF f j s -> i=j) \/
    exists n, run_merges X f s n.
Proof.
  destruct (em (exists n, run_merges X f s n)) as [yes|no]; [now right|].
  left. intros i j. apply (counted (i+j)); [intro e; apply no; now exists (i+j)|lia|lia].
Qed.
Theorem deadline (all : list X) (cover : forall x, In x all) :
    run_merges X f s (length all - 1).
Proof.
  destruct (em (run_merges X f s (length all - 1))) as [yes|no]; auto.
  assert (nd : NoDup (map (fun t => iterF f t s) (seq 0 (S (length all))))).
  { apply nodup_map_of_inj_on; [|apply seq_NoDup].
    intros i j hi hj. apply in_seq in hi. apply in_seq in hj. apply (counted _ no); lia. }
  pose proof (NoDup_incl_length nd (fun a _ => cover a)).
  rewrite map_length, seq_length in H. lia.
Qed.
End Run.

Lemma hotel (i n : nat) : iterF S n i = n+i.
Proof. induction n; simpl; congruence. Qed.
Theorem rooms :
  (forall a b, S a = S b -> a=b) /\ (forall i, 1 <= S i) /\
  ~ (1 <= 0) /\ (forall a i j, iterF S i a = iterF S j a -> i=j).
Proof. repeat split; intros; try lia. rewrite !hotel in H. lia. Qed.
Theorem missing {X : Type} (f : X -> X) (r : X -> bool) s
  (keeps : forall x, r x = true -> r (f x) = true)
  (inj : forall x y, f x = f y -> x=y)
  (a : r s=false) (b : r (f s)=true) :
  (forall x, r x=true -> r (f x)=true /\ f x <> f s) /\
  (forall j k, iterF f j (f s) = iterF f k (f s) -> j=k) /\
  (forall j, r (iterF f j (f s))=true).
Proof.
  split.
  - intros x e. split; auto. intro h. apply inj in h. congruence.
  - split.
    + intros j k h. rewrite <- (Nat.add_cancel_r j k 1).
      apply (permanent_flip_iterates_distinct X f r keeps inj s a b).
      rewrite !iterF_add. exact h.
    + induction j; [exact b|]. apply keeps. exact IHj.
Qed.

Inductive chair := Three | Four | A | B.
Definition move x := match x with Three => Four | Four => A | _ => B end.
Theorem delay : move Four = A /\ (forall x, move x = A -> x=Four) /\
    move A = B /\ move B = B /\ A <> B.
Proof. repeat split; try discriminate. destruct x; simpl; congruence. Qed.

Theorem strip (f : nat -> nat) (fill : forall i, i<8 -> f i=S i) (limit : f 8 <= 8) :
    f 8 = 0 \/ exists i, i<8 /\ f i=f 8.
Proof.
  destruct (Nat.eq_dec (f 8) 0); auto. right. exists (f 8-1). split; [lia|].
  rewrite fill; lia.
Qed.

Definition priced {X : Type} (f : X -> X) (c : nat) :=
  forall x y, x<>y -> f x=f y -> 1<=c.
Theorem next_price c : priced move c -> 1 <= c.
Proof. intro p. apply (p A B); discriminate || reflexivity. Qed.
Theorem local_price :
    exists cost : chair -> nat, cost Four=0 /\
    forall x y, x<>y -> move x=move y -> 1<=cost x.
Proof.
  exists (fun x => match x with Four => 0 | _ => 1 end).
  split; [reflexivity|]. intros [] [] h k; simpl in *; try congruence; lia.
Qed.

Section Classical.
Variable em : forall P : Prop, P \/ ~P.
Lemma contra (P : Prop) : (~P -> False) -> P.
Proof. destruct (em P); tauto. Qed.

Section Cycle.
Context {X : Type} (f : X -> X) (all : list X).
Theorem chair_price (H : X -> Prop) s
    (cover : forall x, H x -> In x all) (start : ~H s) (land : H (f s))
    (keep : forall x, H x -> H (f x)) :
    (exists a b, (a=s \/ H a) /\ (b=s \/ H b) /\ a<>b /\ f a=f b) /\
    (forall c, priced f c -> 1<=c).
Proof.
  assert (hit : exists a b, (a=s \/ H a) /\ (b=s \/ H b) /\ a<>b /\ f a=f b).
  { apply contra. intro no.
    assert (inside : forall n, H (iterF f (S n) s)).
    { induction n; [exact land | apply keep; exact IHn]. }
    assert (uniq : forall i j, iterF f i s=iterF f j s -> i=j).
    { induction i; intros [|j] e; try reflexivity.
      - exfalso. apply start. change (s=iterF f (S j) s) in e. rewrite e. apply inside.
      - exfalso. apply start. change (iterF f (S i) s=s) in e. rewrite <- e. apply inside.
      - f_equal. apply IHi. apply contra. intro ne. apply no.
        exists (iterF f i s), (iterF f j s). repeat split; auto;
        try (destruct i; [left; reflexivity| right; apply inside]);
        destruct j; [left; reflexivity|right; apply inside]. }
    assert (nd : NoDup (map (fun i => iterF f (S i) s) (seq 0 (S (length all))))).
    { apply nodup_map_of_inj_on; [|apply seq_NoDup].
      intros i j _ _ eq. apply uniq in eq. lia. }
    assert (inc : incl (map (fun i => iterF f (S i) s) (seq 0 (S (length all)))) all).
    { intros x hx. apply in_map_iff in hx. destruct hx as [i [<- _]]. apply cover, inside. }
    pose proof (NoDup_incl_length nd inc). rewrite map_length, seq_length in H0. lia. }
  split; [exact hit|]. intros c p. destruct hit as [a [b [_ [_ [d e]]]]]. exact (p a b d e).
Qed.

Theorem period (cover : forall x, In x all) (inj : forall x y, f x=f y -> x=y) s :
    exists k, 1<=k<=length all /\ iterF f k s=s.
Proof.
  apply contra. intro no.
  assert (cancel : forall i j, i<j -> j<=length all -> iterF f i s <> iterF f j s).
  { induction i; intros [|j] lt le eq; try lia.
    - apply no. exists (S j). split; [lia|symmetry;exact eq].
    - apply (IHi j); try lia. apply inj. exact eq. }
  assert (nd : NoDup (map (fun i => iterF f i s) (seq 0 (S (length all))))).
  { apply nodup_map_of_inj_on; [|apply seq_NoDup].
    intros i j a b h. apply in_seq in a. apply in_seq in b.
    destruct (Nat.lt_trichotomy i j) as [l|[e|l]]; [|exact e|];
      exfalso; [apply (cancel i j)|apply (cancel j i)]; congruence || lia. }
  pose proof (NoDup_incl_length nd (fun a _ => cover a)).
  rewrite map_length, seq_length in H. lia.
Qed.
End Cycle.

Section Many.
Context {X I : Type} (act : X -> I -> X) (all : list X)
    (cover : forall x, In x all)
    (inj : forall i x y, act x i = act y i -> x=y).
Fixpoint walk x (l : list I) :=
  match l with [] => x | i::tl => walk (act x i) tl end.
Lemma append x p q : walk x (p++q) = walk (walk x p) q.
Proof. revert x; induction p; intros; simpl; auto. Qed.
Lemma many i k x : walk x (repeat i k) = iterF (fun a => act a i) k x.
Proof.
  revert x. induction k; intro x; simpl; [reflexivity|]. rewrite IHk.
  pose proof (iterF_add (fun a => act a i) k 1 x) as eq.
  rewrite Nat.add_1_r in eq. exact (eq_sym eq).
Qed.
Theorem undo x l : exists back, walk (walk x l) back=x.
Proof.
  revert x. induction l as [|i l ih]; intro x; [now exists []|].
  destruct (period (fun a => act a i) all cover (inj i) x) as [[|k] [bounds ret]]; [lia|].
  destruct (ih (act x i)) as [b hb]. exists (b ++ repeat i k).
  rewrite append. simpl. rewrite hb, many. rewrite <- iterF_add with (b:=1) || idtac.
  pose proof (iterF_add (fun a => act a i) k 1 x) as eq.
  rewrite Nat.add_1_r in eq. exact (eq_trans (eq_sym eq) ret).
Qed.
Theorem no_gain {A : Type} (le : A -> A -> Prop)
    (refl : forall a, le a a)
    (trans : forall a b c, le a b -> le b c -> le a c)
    (r : X -> A) (grow : forall x i, le (r x) (r (act x i))) x l :
    le (r (walk x l)) (r x).
Proof.
  assert (forward : forall p a, le (r a) (r (walk a p))).
  { induction p as [|i p IHp]; intros a; [apply refl|]. simpl. eapply trans; [apply grow|apply IHp]. }
  destruct (undo x l) as [b hb].
  specialize (forward b (walk x l)). now rewrite hb in forward.
Qed.
End Many.
End Classical.

(* A partial transition has no outgoing edge from a stopped state.
   Replacing that absence by an edge is a separate operation. *)
Theorem no_outgoing {X : Type} (f : X -> option X) x :
    stopped f x = true -> forall y, f x <> Some y.
Proof. unfold stopped. destruct (f x); discriminate. Qed.

From Minimal Require StepLaw.
Theorem alternatives (em : forall P : Prop, P \/ ~P) X (f : X -> X) s n :
  let u := StepLaw.run X f s in
  let old := exists j, j<=n /\ u (S n)=u j /\ (j=0 \/ u n=u (j-1)) in
  (StepLaw.fresh X f s n \/ old \/ StepLaw.merge X f s n) /\
  (StepLaw.fresh X f s n -> ~old /\ ~StepLaw.merge X f s n).
Proof.
  cbv zeta. set (u := StepLaw.run X f s).
  split.
  - destruct (em (exists j, j<=n /\ u (S n)=u j)) as [[j [le eq]]|none].
    + right. destruct (em (j=0 \/ u n=u (j-1))) as [a|b].
      * left. exists j; auto.
      * right. exists j. split; [lia|]. split; [exact eq|tauto].
    + left. intros j le eq. apply none. exists j. auto.
  - intro fresh. split; intros [j [le [eq _]]]; apply (fresh j); [lia|exact eq|lia|exact eq].
Qed.
