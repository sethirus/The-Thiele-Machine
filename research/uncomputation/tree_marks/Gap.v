(* Charge absent prerequisites at separate cuts to repeated placements. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll.
Import ListNotations.

Section Gap.
Variable pred : nat -> list nat.
Variable room root : nat.
Notation play := (gplay pred room).
Definition child (x y:nat) := In y (pred x) /\ pred y <> [].
Definition paid x (w:list move) := In (Merge x) w.

Lemma past A w m B : play A w m B ->
 forall x, In x (placed w) -> forall y, child x y ->
   In y A \/ In y (placed w).
Proof.
 intro P. induction P as [A|A a C d w m B G P IH];[contradiction|].
 intros x X y [Y H].
 destruct G as [A v E F K D|A v E K|A v E K];simpl in *.
 - destruct X as [<-|X].
   + destruct (K y Y);tauto.
   + specialize (IH x X y (conj Y H)). simpl in IH;tauto.
 - specialize (IH x X y (conj Y H)). rewrite in_del in IH;tauto.
 - specialize (IH x X y (conj Y H)). rewrite in_del in IH;tauto.
Qed.

Lemma later A w m B : play A w m B ->
 forall x, In (Unplace x) w -> forall y, child x y ->
    In y A \/ In y (placed w).
Proof.
 intro P. induction P as [A|A a C d w m B G P IH];[contradiction|].
 intros x X y [Y H]. simpl in X.
 destruct X as [->|X].
 - inversion G;subst. unfold covered in *. firstorder.
 - specialize (IH x X y (conj Y H)).
   destruct G;simpl in *;rewrite ?in_del in IH;tauto.
Qed.

Lemma lifted A w m B : play A w m B ->
 forall x, In x A \/ In x (placed w) ->
   ~In x B -> ~paid x w -> In (Unplace x) w.
Proof.
 intro P. induction P as [A|A a C d w m B G P IH].
 - unfold paid;simpl;tauto.
 - intros x X E. unfold paid in *. simpl.
   destruct G as [A v K F W D|A v K F|A v K F]; simpl in *;intro L.
   + right;apply IH;tauto.
   + destruct (Nat.eq_dec v x) as [->|N]; [auto|].
     right. apply IH;rewrite ?in_del;intuition congruence.
   + assert (v<>x) by (intro R;subst;apply L;auto).
     right. apply IH;rewrite ?in_del;intuition congruence.
Qed.

(* Start with the children of a cut site. Include each paid child,
   but stop there. The cut site is always present at its own cut. *)
Inductive zone (w:list move) (u:nat) : nat -> Prop :=
 | top : zone w u u
 | down x y : zone w u x -> (x=u \/ (x<>root /\ ~paid x w)) ->
              child x y -> zone w u y.

Lemma cover a b p q C u :
 play [] a p (u::C) -> play (u::C) b q [root] ->
 (forall y, child u y -> In y C) ->
 forall x, zone (a++b) u x ->
 In x (u::C) \/ (In x (placed a) /\ In x (placed b)).
Proof.
 intros P Q U x X. induction X as [|x y Z IH F D];[left;simpl;auto|].
 destruct F as [->|[V W]];[left;right;auto|].
 assert (A:In x (placed a)).
 { destruct IH as [H|[H _]];[|exact H].
   destruct (gplay_held _ _ _ _ _ _ _ P H) as [[]|[K _]]. exact K. }
 destruct (past _ _ _ _ P _ A _ D) as [[]|L].
 assert (T:In (Unplace x) b).
 { eapply lifted;[exact Q|tauto|simpl;intuition congruence|].
   unfold paid in *. intro R. apply W,in_or_app;auto. }
 destruct (later _ _ _ _ Q _ T _ D);auto.
Qed.

Lemma mark_here u w : In u (placed w) -> In (Place u) w.
Proof.
 induction w as [|a w IH];[contradiction|]. destruct a;simpl;intuition congruence.
Qed.

Fixpoint extra (xs:list nat) : list nat :=
 match xs with
 | [] => []
 | x::ys => if in_dec Nat.eq_dec x ys then x::extra ys else extra ys end.

Lemma doubled x a b : In x a -> In x b -> In x (extra (a++b)).
Proof.
 induction a as [|v a IH];simpl;[contradiction|].
 intros [E|H] B.
 - subst. destruct (in_dec Nat.eq_dec x (a++b));simpl;auto.
   exfalso. apply n,in_or_app;auto.
 - specialize (IH H B). destruct (in_dec Nat.eq_dec v (a++b));simpl;auto.
Qed.

Lemma count_extra xs : length (extra xs)+length (nodup Nat.eq_dec xs)=length xs.
Proof.
 induction xs;simpl;[reflexivity|]. destruct (in_dec Nat.eq_dec a xs);simpl;lia.
Qed.

Definition charge (w:list move) u l :=
 filter (fun x=>memb x (extra (placed w))) (del u l).

Lemma join A a p C b q D : play A a p C -> play C b q D -> play A (a++b) (p+q) D.
Proof. intro P. induction P; simpl; [auto|]. rewrite <-Nat.add_assoc. econstructor;eauto. Qed.

Lemma cut_board w m u : play [] w m [root] -> In u (placed w) ->
 exists C, length C<=room /\ In u C /\ forall x, zone w u x ->
 In x C \/ In x (extra (placed w)).
Proof.
 intros P U. apply mark_here in U. apply in_split in U.
 destruct U as (a&b&->).
 destruct (gplay_split _ _ _ _ _ _ _ P) as (p&q&C&A&B&_).
 inversion B as [|? ? ? d ? e ? G Q];subst.
 inversion G;subst.
 assert (R:play [] (a++[Place u]) (p+0) (u::C)).
 { eapply join;[exact A|]. exact (gplay_cons pred room C _ _ _ [] 0 _ G (gplay_nil pred room _)). }
 exists (u::C). split;[simpl;lia|]. split;[simpl;auto|].
 replace (a++Place u::b) with ((a++[Place u])++b) by (rewrite <-app_assoc;reflexivity).
 intros x Z.
 destruct (cover _ _ _ _ _ _ R Q ltac:(intros y [I N];specialize (H2 y I);unfold covered in H2;tauto) x Z)
   as [H|(F&L)];[auto|].
 right. rewrite placed_app. apply doubled;auto.
Qed.

Definition group (w:list move) (p:nat*list nat) :=
 In (fst p) (placed w) /\ NoDup (snd p) /\
 forall x, In x (snd p) -> zone w (fst p) x.
Definition deficit (p:nat*list nat) := length (snd p) - room.
Definition body (p:nat*list nat) := del (fst p) (snd p).
Definition pay w (p:nat*list nat) := charge w (fst p) (snd p).

Lemma one w m p : play [] w m [root] -> group w p ->
 deficit p <= length (pay w p).
Proof.
 intros P [U [D V]]. destruct (cut_board _ _ _ P U) as (C&L&T&K).
 assert (F:incl (snd p) (C++pay w p)).
 { intros x X. apply in_or_app.
   destruct (Nat.eq_dec x (fst p));[subst;auto|].
   destruct (K _ (V x X)) as [Q|Q];[auto|].
   right. unfold pay,charge. rewrite filter_In,in_del,memb_spec. auto. }
 pose proof (NoDup_incl_length D F) as A. rewrite app_length in A. unfold deficit. lia.
Qed.

Lemma bills w ps : NoDup (flat_map body ps) -> NoDup (flat_map (pay w) ps).
Proof.
 assert (E:flat_map (pay w) ps =
   filter (fun x=>memb x (extra (placed w))) (flat_map body ps)).
 { induction ps;simpl;[auto|]. rewrite filter_app,IHps;reflexivity. }
 rewrite E;apply NoDup_filter.
Qed.

Theorem gap w m ps : play [] w m [root] -> Forall (group w) ps ->
 NoDup (flat_map body ps) ->
 let X:=fold_right Nat.add 0 (map deficit ps) in
 length (placed w)>= length (nodup Nat.eq_dec (placed w)) + X /\
 length w+1 >= 2*(length (nodup Nat.eq_dec (placed w)) + X).
Proof.
 intros P L D X.
 assert (F:incl (flat_map (pay w) ps) (extra (placed w))).
 { intros x H. apply in_flat_map in H. destruct H as (q&_&A).
   unfold pay,charge in A. rewrite filter_In,memb_spec in A. tauto. }
 pose proof (NoDup_incl_length (bills _ _ D) F) as A.
 assert (B:X<=length (flat_map (pay w) ps)).
 { unfold X. clear X D F A. induction L;simpl;[auto|].
   rewrite app_length. apply Nat.add_le_mono;auto. exact (one _ _ _ P H). }
 pose proof (count_extra (placed w)).
 pose proof (gplay_counts _ _ _ _ _ _ P (NoDup_nil _)).
 cbn [length] in *. lia.
Qed.
End Gap.
Print Assumptions gap.

(* A direct one-mark consequence. A branch is given by its root and a
   list closed under taking the parent towards that root. We use only
   its induction principle, so the two subtrees need not be isomorphic. *)
Section One.
Variable pred : nat->list nat.
Variable root room : nat.
Notation play := (gplay pred room).
Notation below := (child pred).
Notation inzone := (zone pred root).

Definition branch (v:nat) (l:list nat) :=
 In v l /\ below root v /\
 forall A:nat->Prop, A v ->
 (forall x y, In x l -> A x -> below x y -> A y) ->
 forall x, In x l -> A x.

Lemma single_site A w m B : play A w m B -> m<=1 ->
 (m=0 -> forall x, ~paid x w) /\
 (forall x y, paid x w -> paid y w -> x=y).
Proof.
 intro P. induction P as [C|C a D d w m B G P IH].
 - unfold paid;simpl;tauto.
 - intro M. destruct IH as [Z U];[lia|].
   unfold paid in *. destruct G;simpl in *.
   + split;intros;firstorder congruence.
   + split;intros;firstorder congruence.
   + specialize (Z ltac:(lia)). split;[lia|].
     intros x y [E|F] [J|K];[congruence|exfalso;exact (Z y K)|exfalso;exact (Z x F)|exfalso;exact (Z x F)].
Qed.

Lemma left_whole w v l : branch v l -> ~In root l ->
 (forall x, In x l -> ~paid x w) -> forall x, In x l -> inzone w root x.
Proof.
 intros [_ [V I]] N F.
 apply I.
 - eapply down;[constructor|left;reflexivity|exact V].
 - intros x y H A D. eapply down;[exact A|right|exact D].
   split;[intro;subst;contradiction|auto].
Qed.

Lemma choose_site w l :
 (exists x, In x l /\ paid x w) \/ forall x, In x l -> ~paid x w.
Proof.
 induction l as [|y l IH];[right;contradiction|].
 destruct IH as [(x&H&P)|N];[left;exists x;simpl;auto|].
 destruct (in_dec Nat.eq_dec y
  (flat_map (fun a=>match a with Merge v=>[v]|_=>[] end) w)) as [A|A].
 - apply in_flat_map in A. destruct A as (a&H&K). destruct a;simpl in K;try contradiction.
   destruct K as [->|[]]. left;exists y;simpl;auto.
 - right. intros x [E|F];[subst|auto]. unfold paid.
   intro H. apply A,in_flat_map. exists (Merge x);simpl;auto.
Qed.


Lemma select w : (forall x y, paid x w -> paid y w -> x=y) ->
 forall a b, ~In root a -> ~In root b ->
 (forall x, In x a -> ~In x b) ->
 (forall x, In x a -> ~paid x w) \/ (forall x, In x b -> ~paid x w).
Proof.
 intros U a b _ _ F.
 destruct (choose_site w a) as [(x&H&P)|K];[right|auto].
 intros y Q W. assert (x=y) by eauto. subst y;exact (F x H Q).
Qed.


Lemma region w u v l :
 branch v l -> ~In root l ->
 (forall x, In x l -> paid x w -> x=u) ->
 (forall x, In x l -> inzone w root x \/ inzone w u x) /\
 (In u l -> inzone w root u).
Proof.
 intros [_ [H I]] N W.
 assert (R:forall x, In x l -> inzone w root x \/
                         (inzone w u x /\ inzone w root u)).
 { apply I.
   - left. eapply down;[constructor|left;reflexivity|exact H].
   - intros x y X [A|[A B]] D.
     + destruct (Nat.eq_dec x u) as [E|E].
       * subst x. right. split;[eapply down;[constructor|left;reflexivity|exact D]|auto].
       * left. eapply down;[exact A|right|exact D]. split;[intro;subst;auto|firstorder].
     + right;split;[|assumption]. eapply down;[exact A| |exact D].
       destruct (Nat.eq_dec x u);auto. right;split;[intro;subst;auto|firstorder]. }
 split;intros;firstorder.
Qed.

Lemma corner_size w m v b u :
 play [] w m [root] ->
 branch v b -> ~In root b -> NoDup b -> ~In u b ->
 below root u -> root<>u ->
 (forall x, In x b -> ~paid x w) ->
 length b+2<=room+length (extra (placed w)).
Proof.
 intros P H N D U J V T.
 assert (I:In root (placed w)).
 { destruct (gplay_held _ _ _ _ _ _ _ P (or_introl eq_refl)) as [[]|[I _]];auto. }
 destruct (cut_board _ _ _ _ _ _ P I) as (C&L&R&F).
 assert (K:incl (root::u::b) (C++ extra (placed w))).
 { intros x X. apply in_or_app,F.
   destruct X as [<-|[<-|Q]];[constructor| |].
   - eapply down;[constructor|left;reflexivity|assumption].
   - exact (left_whole _ _ _ H N T _ Q). }
 assert (E:NoDup (root::u::b)).
 { constructor;[simpl;intuition|constructor;auto]. }
 pose proof (NoDup_incl_length E K) as A. rewrite app_length in A. simpl in A. lia.
Qed.

Lemma both_sizes w m v a z b :
 play [] w m [root] -> m<=1 ->
 branch v a -> branch z b -> NoDup (root::a++b) ->
 length a + length b + 2 <= 2*room + length (extra (placed w)).
Proof.
 intros P M L R D.
 pose proof D as DD. inversion_clear DD as [|? ? N ND]. rewrite in_app_iff in N.
 assert (I:In root (placed w)).
 { destruct (gplay_held _ _ _ _ _ _ _ P (or_introl eq_refl)) as [[]|[I _]];auto. }
 destruct (cut_board _ _ _ _ _ _ P I) as (C&K&T&F).
 assert (Q:forall x, In x (a++b) -> In x (placed w)).
 { assert (A:forall x y, In x (placed w) -> below x y -> In y (placed w)).
   { intros x y X E. destruct (past _ _ _ _ _ _ P x X y E) as [[]|W];auto. }
   destruct L as [_ [H J]]. destruct R as [_ [B U]].
   assert (Y:forall x, In x a -> In x (placed w)) by (apply J;eauto).
   assert (Z:forall x, In x b -> In x (placed w)) by (apply U;eauto).
   intros x X. apply in_app_iff in X;destruct X;auto. }
 assert (offer:exists u, In u (a++b) /\ forall x,In x (a++b)->paid x w->x=u).
 { destruct (choose_site w (a++b)) as [(x&X&A)|A].
   - exists x;split;[exact X|]. intros y _ B. exact (proj2 (single_site _ _ _ _ P M) y x B A).
   - exists v;split;[apply in_or_app;left;exact (proj1 L)|intros y X P1;exfalso;apply (A y X P1)]. }
 destruct offer as (u&U&H).
 destruct (region w u v a L ltac:(tauto) ltac:(intros;eapply H;[apply in_or_app;left|];eauto))
  as [A B].
 destruct (region w u z b R ltac:(tauto) ltac:(intros;eapply H;[apply in_or_app;right|];eauto))
  as [G J].
 destruct (cut_board _ _ _ _ _ _ P (Q u U)) as (E&W&Y&O).
 assert (Z:inzone w root u) by (apply in_app_iff in U;destruct U;auto).
 assert (V:incl (root::a++b) ((C++del u E)++extra (placed w))).
 { intros x X. apply in_or_app.
   assert (S:inzone w root x \/ (inzone w u x /\ x<>u)).
   { destruct (Nat.eq_dec x u) as [->|H1];[auto|].
     destruct X as [<-|X];[left;constructor|].
     apply in_app_iff in X. specialize (A x). specialize (G x). tauto. }
   destruct S as [S|[S H1]].
   - specialize (F _ S). rewrite in_app_iff;tauto.
   - specialize (O _ S). rewrite in_app_iff,in_del;tauto. }
 pose proof (NoDup_incl_length D V) as U1.
 assert (E1:S(length (del u E))<=length E).
 { unfold del. clear -Y. induction E as [|y E IH];[contradiction|].
   simpl. destruct (y=?u) eqn:Eq.
   - apply le_n_S. apply del_length_le.
   - apply Nat.eqb_neq in Eq. destruct Y as [H|H];[congruence|]. simpl;specialize (IH H);lia. }
 rewrite !app_length in U1. simpl in U1. rewrite app_length in U1. lia.
Qed.
Lemma disjoint a b : NoDup (a++b:list nat) ->
 NoDup a /\ NoDup b /\ (forall x, In x a -> ~In x b).
Proof.
 induction a as [|x a IH];simpl.
 - intro H;split;[constructor|split;[auto|contradiction]].
 - intros H. inversion H;subst. rewrite in_app_iff in H2.
   destruct (IH H3) as (A&B&D). repeat split;[constructor;tauto|auto|].
   intros y [<-|I];[tauto|exact (D y I)].
Qed.

(* Each branch has a-1 sites. In a complete tree of height h, a=2^h.
   The result applies even when each branch has a different shape. *)
Theorem one_mark w m l r v z a : play [] w m [root] -> m<=1 ->
 branch v l -> branch z r -> NoDup (root::l++r) ->
 length l+1=a -> length r+1=a ->
 let X := Nat.max (2*a-2*room) (a+1-room) in
 2*(2*a-1)-1+2*X<=length w.
Proof.
 intros P M L R D H K X.
 pose proof (both_sizes w m v l z r P M L R D) as A.
 pose proof D as DD. inversion_clear DD as [|? ? N ND]. rewrite in_app_iff in N.
 destruct (disjoint _ _ ND) as (DL&DR&U).
 destruct (single_site _ _ _ _ P M) as [_ J].
 assert (B:length l+2<=room+length (extra (placed w))).
 { destruct (select _ J l r ltac:(tauto) ltac:(tauto) U) as [W|W].
   - apply (corner_size _ _ v l z P L ltac:(tauto) DL
       ltac:(intro Y;exact (U z Y (proj1 R))) (proj1 (proj2 R)) ltac:(intro E;rewrite E in N;pose proof (proj1 R);tauto) W).
   - replace (length l) with (length r) by lia. apply (corner_size _ _ z r v P R ltac:(tauto) DR
       (U v (proj1 L)) (proj1 (proj2 L)) ltac:(intro E;rewrite E in N;pose proof (proj1 L);tauto) W). }
 assert (I:In root (placed w)).
 { destruct (gplay_held _ _ _ _ _ _ _ P (or_introl eq_refl)) as [[]|[I _]];auto. }
 assert (Q:forall x y, In x (placed w) -> below x y -> In y (placed w)).
 { intros x y Y E. destruct (past _ _ _ _ _ _ P x Y y E) as [[]|W];auto. }
 destruct L as [_ [F O]]. destruct R as [_ [G V]].
 assert (Y:forall x, In x l -> In x (placed w)) by (apply O;eauto).
 assert (Z:forall x, In x r -> In x (placed w)) by (apply V;eauto).
 assert (T:incl (root::l++r) (nodup Nat.eq_dec (placed w))).
 { intros y T. apply nodup_In. destruct T as [<-|T];[auto|].
   apply in_app_iff in T. destruct T;auto. }
 pose proof (NoDup_incl_length D T) as W. simpl in W. rewrite app_length in W.
 pose proof (count_extra (placed w)).
 pose proof (gplay_counts _ _ _ _ _ _ P (NoDup_nil _)).
 cbn [length] in *. unfold X. lia.
Qed.
End One.
Print Assumptions one_mark.

Section Trees.
Local Arguments Nat.pow : simpl never.
Fixpoint nodes d (v:nat) :=
 match d with
 |0=>[v]
 |S k=>v::(nodes k (2*v)++nodes k (2*v+1))
 end.

Lemma size d v : length (nodes d v)+1=2^(S d).
Proof.
 revert v;induction d;intro v;[reflexivity|].
 cbn [nodes length]. rewrite app_length,(Nat.pow_succ_r 2 (S d)) by lia.
 specialize (IHd (2*v)) as L. specialize (IHd (2*v+1)) as R. lia.
Qed.

Lemma block d v x : In x (nodes d v) ->
 exists i, v * 2^i <= x < (v+1)*2^i.
Proof.
 revert v;induction d;intros v H.
 - destruct H as [<-|[]]. exists 0. rewrite Nat.pow_0_r;lia.
 - simpl in H. destruct H as [<-|H];[exists 0;rewrite Nat.pow_0_r;lia|].
   apply in_app_iff in H. destruct H as [H|H];
   apply IHd in H;destruct H as [i I];exists (S i);rewrite Nat.pow_succ_r by lia;nia.
Qed.

Lemma above d v x : 0<v -> In x (nodes d v) -> v<=x.
Proof.
 intros V H. apply block in H. destruct H as (i&L&_).
 assert (2^i<>0) by (apply Nat.pow_nonzero;lia). nia.
Qed.

Lemma separate d v : 0<v -> forall x, In x (nodes d (2*v)) ->
 ~In x (nodes d (2*v+1)).
Proof.
 intros V x L R. apply block in L,R. destruct L as (i&A&B),R as (j&C&D).
 destruct (le_dec i j) as [H|H].
 - assert (2^i<=2^j) by (apply Nat.pow_le_mono_r;lia). nia.
 - assert (2^(S j)<=2^i) by (apply Nat.pow_le_mono_r;lia).
   rewrite Nat.pow_succ_r in H0 by lia. nia.
Qed.

Lemma distinct d v : 0<v -> NoDup (nodes d v).
Proof.
 revert v;induction d;intros v H.
 - constructor;[intro A;inversion A|constructor].
 - cbn [nodes]. constructor.
   + rewrite in_app_iff. intros [A|A];apply above in A;lia.
   + pose proof (separate d v H) as E.
     pose proof (IHd (2*v) ltac:(lia)) as L.
     pose proof (IHd (2*v+1) ltac:(lia)) as R.
     clear IHd. induction L as [|x l N L J];simpl;auto.
     constructor.
     * rewrite in_app_iff. intro A. destruct A;[contradiction|apply (E x);simpl;auto].
     * apply J. intros y I;apply E;simpl;auto.
Qed.

Lemma kids h x y : 0<x -> x<2^h -> (y=2*x \/ y=2*x+1) ->
 child (tpreds h) x y.
Proof.
 intros V W E. unfold child,tpreds.
 rewrite Nat.pow_succ_r by lia.
 assert (A:(x=?0)=false) by (apply Nat.eqb_neq;lia).
 assert (B:(y=?0)=false) by (apply Nat.eqb_neq;lia).
 assert (C:(2*2^h<=?x)=false) by (apply Nat.leb_gt;lia).
 assert (D:(2*2^h<=?y)=false) by (apply Nat.leb_gt;lia).
 assert (F:(x<?2^h)=true) by (apply Nat.ltb_lt;lia).
 rewrite A,B,C,D,F. cbn [orb]. destruct (y<?2^h);split;
  try discriminate;cbn [In];intuition congruence.
Qed.

Lemma propagate h d v : 0<v -> (v+1)*2^d<=2^(S h) ->
 forall A:nat->Prop, A v ->
 (forall x y, In x (nodes d v) -> A x -> child (tpreds h) x y -> A y) ->
 forall x, In x (nodes d v) -> A x.
Proof.
 revert v. induction d as [|d IH]; intros v V K A P E x H.
 - destruct H as [<-|[]];auto.
 - cbn [nodes] in E,H. destruct H as [<-|H];[auto|].
   rewrite !Nat.pow_succ_r in K by lia.
   assert (2^d<>0) by (apply Nat.pow_nonzero;lia).
   assert (v<2^h) by nia. apply in_app_iff in H.
   destruct H as [H|H].
   + apply (IH (2*v) ltac:(lia) ltac:(rewrite Nat.pow_succ_r by lia;nia) A);auto.
     * apply (E v);[left;auto|auto|apply kids;auto].
     * intros p q I. apply E;right;apply in_or_app;auto.
   + apply (IH (2*v+1) ltac:(lia) ltac:(rewrite Nat.pow_succ_r by lia;nia) A);auto.
     * apply (E v);[left;auto|auto|apply kids;auto].
     * intros p q I. apply E;right;apply in_or_app;auto.
Qed.

Theorem complete_tree h s w m :
 gplay (tpreds (S h)) s [] w m [1] -> m<=1 ->
 let a:=2^(S h) in
 2*(2*a-1)-1+2*Nat.max (2*a-2*s) (a+1-s)<=length w.
Proof.
 intros P M a.
 assert (A:1<2^(S h)) by (apply Nat.pow_gt_1;lia).
 apply (one_mark _ _ _ w m (nodes h 2) (nodes h 3) 2 3 a P M).
 - split;[destruct h;left;auto|]. split;[apply kids;auto|].
   apply propagate;[lia|rewrite !Nat.pow_succ_r by lia;lia].
 - split;[destruct h;left;auto|]. split;[apply kids;auto|].
   apply propagate;[lia|rewrite !Nat.pow_succ_r by lia;lia].
 - exact (distinct (S h) 1 ltac:(lia)).
 - apply size.
 - apply size.
Qed.
End Trees.
Print Assumptions complete_tree.
