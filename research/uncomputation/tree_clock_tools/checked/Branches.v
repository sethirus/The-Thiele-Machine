(* Translating between load schedules and legal plays on two branches.
   The test for a child must stay on its own side. No assumption that a
   branch is visited in one block, that all nodes are used, or that each
   node is placed only once. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_tree_floors Weave Hills Match Recover.
Import ListNotations.
Set Implicit Arguments.

Section Divide.
Variable n:nat.
Variable kids:nat -> list nat.
Variable side:nat -> bool.
Definition other v := negb (side v).

Fixpoint counts (b:board) (xs:list nat) :=
 held n b :: match xs with [] => [] | v::vs => counts (toggle v b) vs end.
Fixpoint supported (b:board) (xs:list nat) : Prop :=
 match xs with
 | [] => True
 | v::vs => v<n /\ (forall u, In u (kids v) -> b u=true) /\
           supported (toggle v b) vs
 end.

Lemma first b xs s : ceiling s (counts b xs) -> held n b<=s.
Proof. destruct xs;intro C;apply C;now left. Qed.

Lemma limit s xs b : held n b<=s ->
 (legal n kids s b xs <-> supported b xs /\ ceiling s (counts b xs)).
Proof.
 revert b. induction xs as [|v vs IH];intros b H.
 - simpl. unfold ceiling; simpl. intuition subst;auto.
 - cbn [legal supported counts]. split.
   + intros [[V [K G]] L].
     assert (B:held n (toggle v b)<=s).
     { destruct (held_toggle n b v) as [A C]. destruct (b v) eqn:X.
       - specialize (C eq_refl);lia.
       - specialize (G eq_refl);lia. }
     apply IH in L as [P T];auto.
     split;[auto|]. intros a [<-|I];auto.
   + intros [(V&K&P) T].
     assert (C:ceiling s (counts (toggle v b) vs)) by
        (intros a I;apply T;now right).
     pose proof (first _ _ C) as B.
     split;[split;[exact V|split;[exact K|]]|now apply IH].
     intro G. pose proof (put_more n b v V G). lia.
Qed.

(* The other board is blank at every site on this side. *)
Definition joined (b l r:board) := forall v,
 if side v then b v=l v /\ r v=false else b v=r v /\ l v=false.

Lemma start_empty : joined empty empty empty.
Proof. intro v. destruct (side v);auto. Qed.

Lemma sum b l r : joined b l r -> held n b=held n l+held n r.
Proof.
 intros J;unfold held. induction (seq 0 n) as [|a xs IH];auto.
 specialize (J a). simpl. destruct (side a); destruct J as [A B];
 rewrite A,B;destruct (l a), (r a);simpl;lia.
Qed.

Lemma move_l v b l r :
 joined b l r -> side v=true -> joined (toggle v b) (toggle v l) r.
Proof.
 intros J V u;specialize (J u);unfold toggle.
 destruct (Nat.eqb_spec u v);[subst;rewrite V in *;intuition congruence|exact J].
Qed.
Lemma move_r v b l r :
 joined b l r -> side v=false -> joined (toggle v b) l (toggle v r).
Proof.
 intros J V u;specialize (J u);unfold toggle.
 destruct (Nat.eqb_spec u v);[subst;rewrite V in *;intuition congruence|exact J].
Qed.

Definition local xs := forall v,In v xs -> forall u,In u (kids v) -> side u=side v.

Lemma divide b l r xs :
 joined b l r -> local xs ->
 let a:=filter side xs in let c:=filter other xs in
 walk (counts l a) (counts r c) (counts b xs) /\
 joined (run b xs) (run l a) (run r c) /\
 (supported b xs <-> supported l a /\ supported r c).
Proof.
 revert b l r. induction xs as [|v vs IH];intros b l r J L.
 - cbn [filter counts run fold_left supported]. rewrite (sum J);split;[apply halt|tauto].
 - assert (T:local vs) by (intros w I;apply L;now right).
   specialize (L v (in_eq _ _)).
   cbn [counts filter other supported]. rewrite !run_cons,(sum J).
   replace (other v) with (negb (side v)) by reflexivity. destruct (side v) eqn:V.
   + specialize (IH _ _ _ (move_l J V) T). cbn zeta in IH.
     destruct IH as [W [F E]].
     cbn [counts supported negb]. rewrite run_cons.
     assert (K:(forall u,In u (kids v) -> b u=true) <->
               (forall u,In u (kids v) -> l u=true)).
     { split;intros A u I;specialize (J u);rewrite (L _ I) in J;
       specialize (A u I);intuition congruence. }
     split.
     * destruct (filter other vs);now apply west.
     * split;[exact F|tauto].
   + specialize (IH _ _ _ (move_r J V) T). cbn zeta in IH.
     destruct IH as [W [F E]].
     cbn [counts supported negb]. rewrite run_cons.
     assert (K:(forall u,In u (kids v) -> b u=true) <->
               (forall u,In u (kids v) -> r u=true)).
     { split;intros A u I;specialize (J u);rewrite (L _ I) in J;
       specialize (A u I);intuition congruence. }
     split.
     * destruct (filter side vs);now apply east.
     * split;[exact F|tauto].
Qed.

Lemma live x y z : walk x y z -> x<>[] /\ y<>[].
Proof. induction 1;split;discriminate. Qed.
Lemma count_one b xs a : counts b xs=[a] -> xs=[] /\ a=held n b.
Proof. destruct xs as [|v [|w vs]];simpl;intros H;inversion H;auto. Qed.

(* A numbered step of the schedule consumes the actual next move of
   the named branch, preserving its location even on equal counts. *)
Lemma combine x y z : walk x y z ->
 forall b l r a c, joined b l r ->
 x=counts l a -> y=counts r c ->
 (forall v, In v a -> side v=true) -> (forall v, In v c -> side v=false) ->
 exists ms, filter side ms=a /\ filter other ms=c /\ counts b ms=z.
Proof.
 induction 1 as [p q|p xs q ys z W IH|p xs q ys z W IH];
   intros b l r a c J X Y A C.
 - symmetry in X,Y. apply count_one in X as [-> ->].
   apply count_one in Y as [-> ->].
   exists [];simpl. now rewrite (sum J).
 - destruct a as [|v a].
   { inversion X;subst. destruct (live W). contradiction. }
   cbn [counts] in X. inversion X;subst.
   pose proof (A _ (in_eq _ _)) as V.
   destruct (IH _ _ _ a c (move_l J V) eq_refl Y
                 ltac:(intros;apply A;now right) C) as (ms&L&R&T).
   assert (Q:q=held n r) by (destruct c;inversion Y;reflexivity).
   exists (v::ms). cbn [filter counts].
   assert (O:other v=false) by (unfold other;now rewrite V).
   now rewrite V,O,L,R,(sum J),T,Q.
 - destruct c as [|v c].
   { inversion Y;subst. destruct (live W). contradiction. }
   cbn [counts] in Y. inversion Y;subst.
   pose proof (C _ (in_eq _ _)) as V.
   destruct (IH _ _ _ a c (move_r J V) X eq_refl A
                   ltac:(intros;apply C;now right)) as (ms&L&R&T).
   assert (Q:p=held n l) by (destruct a;inversion X;reflexivity).
   exists (v::ms). cbn [filter counts].
   assert (O:other v=true) by (unfold other;now rewrite V).
   now rewrite V,O,L,R,(sum J),T,Q.
Qed.

(* Membership in a child list never depends on the other branch.
   This premise applies only to moves we actually use. *)
Lemma together ms : local ms <->
 local (filter side ms) /\ local (filter other ms).
Proof.
 split.
 - intros F;split;intros v I;apply F;apply filter_In in I;tauto.
 - intros [L R] v V. destruct (side v) eqn:E.
   + rewrite <-E;apply (L v),filter_In;auto.
   + rewrite <-E;apply (R v),filter_In. unfold other;rewrite E;auto.
Qed.

Lemma fitting s x y z :
 walk x y z -> ceiling s z -> ceiling s x /\ ceiling s y.
Proof.
 induction 1 as [a b|a x b y z W IH|a x b y z W IH];intros C;
   specialize (C (a+b) (in_eq _ _)) as B.
 - split;intros u [<-|[]];lia.
 - destruct (IH ltac:(intros u I;apply C;now right)) as [F G].
   split;[intros u [<-|I];[lia|now apply F]|exact G].
 - destruct (IH ltac:(intros u I;apply C;now right)) as [F G].
   split;[exact F|intros u [<-|I];[lia|now apply G]].
Qed.

Definition movie := counts empty.
Definition playable s := legal n kids s empty.
Lemma blank s xs :
 playable s xs <-> supported empty xs /\ ceiling s (movie xs).
Proof.
 apply limit. unfold held;rewrite filter_empty;lia.
Qed.

Theorem project s ms : playable s ms -> local ms ->
 let a:=filter side ms in let c:=filter other ms in
 playable s a /\ playable s c /\ walk (movie a) (movie c) (movie ms) /\
 joined (run empty ms) (run empty a) (run empty c).
Proof.
 intros P L a c.
 destruct (divide start_empty L) as (W&F&T).
 apply blank in P as [B C]. apply T in B. destruct (fitting W C).
 unfold a,c. rewrite !blank. unfold movie in *. tauto.
Qed.

Theorem realize s a c z :
 local a -> local c ->
 (forall v,In v a -> side v=true) -> (forall v,In v c -> side v=false) ->
 supported empty a -> supported empty c ->
 walk (movie a) (movie c) z -> ceiling s z ->
 exists ms, filter side ms=a /\ filter other ms=c /\ movie ms=z /\
   playable s ms /\ joined (run empty ms) (run empty a) (run empty c).
Proof.
 intros L R A C U V W M.
 destruct (@combine _ _ _ W empty empty empty a c start_empty eq_refl eq_refl A C)
    as (ms&F&G&H).
 assert (T:local ms) by (apply together;now rewrite F,G).
 destruct (divide start_empty T) as [_ [J K]].
 rewrite F,G in J,K. exists ms. unfold movie. rewrite blank. unfold movie.
 rewrite H. tauto.
Qed.

Lemma same_moves p q :
 filter side p=filter side q -> filter other p=filter other q ->
 length p=length q /\ (forall v,occ p v=occ q v) /\
 forall v,run empty p v=run empty q v.
Proof.
 assert (S:forall m,length m=length (filter side m)+length (filter other m) /\
   forall v,occ m v=occ (filter side m) v+occ (filter other m) v).
 { induction m as [|x xs [L I]];[split;auto|].
   cbn [filter]. replace (other x) with (negb (side x)) by reflexivity.
   destruct (side x);cbn [negb length occ];split;try lia;intros v;specialize (I v);lia. }
 intros F G. destruct (S p) as [A B]. destruct (S q) as [C D].
 rewrite F,G in A,B. assert (E:forall v,occ p v=occ q v) by (intros;congruence).
 split;[congruence|]. split;[exact E|intro v;now rewrite !run_parity,E].
Qed.

Lemma start_zero a : exists x, movie a=0::x.
Proof.
 destruct a;unfold movie;simpl;unfold held;rewrite filter_empty; eauto.
Qed.

Lemma space s x y : below x y -> ceiling s y -> ceiling s x.
Proof.
 intros B Y v I.
 assert (P:peak x 0 v) by (exists [],x;repeat split;auto;intros;lia).
 destruct (B 0 v P) as (w&W&H). specialize (Y w (member W));lia.
Qed.

(* There is a single legal arrangement minimizing all the reports at
   once. Rearrange the actual moves, with no extra work or change to
   the finish, even when a site is toggled more than twice. *)
Theorem arrange s ms :
 playable s ms -> local ms ->
 let a:=filter side ms in let c:=filter other ms in
 exists best, playable s best /\
   filter side best=a /\ filter other best=c /\
   length best=length ms /\ (forall v,occ best v=occ ms v) /\
   (forall v,run empty best v=run empty ms v) /\
   (forall i u, high (movie best) i u <-> bill (movie a) (movie c) i u) /\
   (forall m,filter side m=a -> filter other m=c -> below (movie best) (movie m)).
Proof.
 intros P L a c.
 destruct (@project s ms P L) as (A&C&W&_).
 apply blank in P as [_ M]. apply blank in A as [U _]. apply blank in C as [V _].
 apply together in L as [I J].
 destruct (start_zero a) as [x X]. destruct (start_zero c) as [y Y].
 destruct (one_walk x y) as (z&B&E).
 rewrite <- X,<- Y in B,E.
 assert (D:forall t,walk (movie a) (movie c) t -> below z t).
 { intros t K i u H. eapply due;[exact K|]. apply E. exists u;auto. }
 assert (G:ceiling s z) by (eapply space;[apply D;exact W|exact M]).
 assert (F:forall v, In v a -> side v=true) by (intros v H;apply filter_In in H;tauto).
 assert (Q:forall v, In v c -> side v=false).
 { intros v H. apply filter_In in H. unfold other in H. apply negb_true_iff;tauto. }
 destruct (@realize s a c z I J F Q U V B G) as (best&H&K&T&Z&_).
 destruct (same_moves best ms H K) as (N&O&R).
 exists best. rewrite T. split;[exact Z|]. split;[exact H|]. split;[exact K|].
 split;[exact N|]. split;[exact O|]. split;[exact R|]. split;[exact E|].
 intros m A C. apply D. assert (L:local m) by (apply together;rewrite A,C;auto).
 destruct (divide start_empty L) as [D' _]. now rewrite A,C in D'.
Qed.
End Divide.
Print Assumptions project.
Print Assumptions realize.
Print Assumptions arrange.

(* The first fork of the actual heap. Go up to 1 or 2 to find the
   side. The dummy value at 0 never authorizes a root move. *)
Fixpoint branch fuel v :=
 match fuel with
 | 0 => v =? 1
 | S f => if v <=? 2 then v =? 1 else branch f ((v-1)/2)
 end.

Lemma stable fuel v : v<=fuel -> branch (S fuel) v=branch fuel v.
Proof.
 revert v;induction fuel as [|f IH];intros v V.
 - replace v with 0 by lia;reflexivity.
 - change ((if v<=?2 then v=?1 else branch (S f) ((v-1)/2))=
           (if v<=?2 then v=?1 else branch f ((v-1)/2))).
   destruct (v<=?2) eqn:T;auto. apply Nat.leb_gt in T.
   apply IH. pose proof (Nat.div_mod (v-1) 2 ltac:(lia));lia.
Qed.

Theorem before_root n xs : ~In 0 xs ->
 local (heap_kids n) (branch n) xs.
Proof.
 intros N v I u K.
 assert (V:v<>0) by congruence.
 unfold heap_kids in K. destruct (2*v+2<?n) eqn:G;[|contradiction].
 apply Nat.ltb_lt in G. cbn [In] in K.
 assert (P:(u-1)/2=v).
 { symmetry;apply Nat.div_unique with (r:=u-1-v*2);lia. }
 destruct n as [|n];[lia|].
 change ((if u<=?2 then u=?1 else branch n ((u-1)/2))=branch (S n) v).
 rewrite (proj2 (Nat.leb_gt u 2) ltac:(lia)),P. symmetry;apply stable;lia.
Qed.

(* Three sites are enough to invalidate projection if we give the
   parent to the wrong side. *)
Example across_root :
 legal 3 (heap_kids 3) 3 empty [1;2;0] /\
 ~legal 3 (heap_kids 3) 3 empty (filter (other (branch 3)) [1;2;0]).
Proof.
 split.
 - cbn [legal]. unfold can_toggle. repeat split; try (intros k K;destruct K as [|[|[]]];subst;reflexivity);try (intros k K;contradiction); intros;vm_compute;lia.
 - change (~ legal 3 (heap_kids 3) 3 empty [2;0]).
   intros [_ [[_ [K _]] _]]. specialize (K 1 (in_eq _ _)). discriminate.
Qed.
Print Assumptions before_root.
Print Assumptions across_root.
