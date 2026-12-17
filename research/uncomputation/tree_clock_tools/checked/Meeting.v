(* The last parent placement with an extra place on the way in.
   The two routes must agree on the entire board. *)
From Coq Require Import Arith Lia Bool List.
Require Import ch22_tree_floors TreeView Fold Crossing Recover Watch Exchange.
Module Routes.

Section Pair.
Variables h r:nat.
Variable tight:Prop.
Hypothesis hard : tight -> forall x,level h x -> load x<=1 ->
 top x=false -> blocked (r-1) x.
Definition second j y := exists l w n,came h r l w /\ load w=1 /\ top w=true /\
 trip r w n y /\ l+n=j.
Definition passed i x := exists l w n,came h (S r) l w /\ load w=1 /\ top w=true /\
 trip (S r) w n x /\ l+n=i.
Definition explain x y t := exists i j,
 came h (S r) i x /\ came h r j y /\ i+j<=t /\
 (tight -> passed i x \/ blocked (r-1) x \/ blocked (r-1) y \/ second j y).
Definition pair x y t := explain x y t \/ explain y x t.

Lemma idle_pair i x y t : came h (S r) i x -> level h y -> load y=0 ->
 i<=t -> explain x y t.
Proof.
 intros X Y E B. exists i,0. split;[auto|]. split.
 - rewrite (cleared _ _ Y E). constructor.
 - split;[lia|]. intro O. right;right;left. apply hard;auto;[lia|].
   destruct (top y) eqn:F;auto. pose proof (paid _ F);lia.
Qed.
Lemma push x y : blocked (r-1) x -> tick x y -> load y<=r-1 -> blocked (r-1) y.
Proof. intros B A E n q T. exact (B _ _ (go _ _ _ _ _ A E T)). Qed.
Lemma forward x y q t : explain x y t -> tick x q -> load q+load y<=S r ->
 explain q y (S t).
Proof.
 intros (i&j&X&Y&D&K) T B.
 assert (Q:came h (S r) (S i) q) by (eapply extend;eauto;lia).
 destruct (Nat.eq_dec (load y) 0) as [Z|Z].
 - eapply idle_pair;[exact Q|exact (shape _ _ _ _ Y)|exact Z|lia].
 - exists (S i),j. repeat split;auto;[lia|]. intro A.
   destruct (le_gt_dec (load q) (r-1)) as [Small|Big].
   + destruct (K A) as [(l&w&n&G&L&R&P&H)|[U|V]].
     * left. exists l,w,(S n). repeat split;auto;[eapply extend;eauto;lia|lia].
     * right;left;eapply push;eauto.
     * tauto.
   + destruct (top y) eqn:F.
     * right;right;right. exists j,y,0. repeat split;[exact Y|lia|exact F|constructor|lia].
     * right;right;left;apply (hard A);[exact (shape _ _ _ _ Y)|lia|assumption].
Qed.
Lemma other x y q t : explain x y t -> tick y q -> load x+load q<=S r ->
 pair x q (S t).
Proof.
 intros (i&j&X&Y&D&K) T B.
 destruct (Nat.eq_dec (load x) 0) as [Z|Z].
 - right. eapply (idle_pair (S j));[eapply extend;[eapply widen;[exact Y|lia]|exact T|lia]|
     exact (shape _ _ _ _ X)|exact Z|lia].
 - left. exists i,(S j). split;[auto|]. split;[eapply extend;eauto;lia|].
   split;[lia|]. intro A. destruct (le_gt_dec (load q) (r-1)) as [Small|Big].
   + destruct (K A) as [G|[G|[G|(l&w&n&P&L&H&V&E)]]];[tauto|tauto|right;right;left;eapply push;eauto|].
     right;right;right. exists l,w,(S n). repeat split;auto;[eapply extend;eauto;lia|lia].
   + destruct (top x) eqn:F.
     * left. exists i,x,0. repeat split;[exact X|lia|exact F|constructor|lia].
     * right;left;apply (hard A);[exact (shape _ _ _ _ X)|lia|assumption].
Qed.
Lemma slide x y t q : pair x y t -> tick x q -> load q+load y<=S r ->
 pair q y (S t).
Proof.
 intros [A|A] T B;[left;eapply forward;eauto|].
 destruct (other _ _ _ _ A T ltac:(lia));unfold pair;tauto.
Qed.
Lemma swap x y t : pair x y t -> pair y x t.
Proof. unfold pair;tauto. Qed.
Lemma first : pair (blank h) (blank h) 0.
Proof.
 destruct (initial h) as [L Z].
 left;apply (idle_pair 0);[constructor|auto|auto|lia].
Qed.
End Pair.
Lemma chain s x n y m z : trip s x n y -> trip s y m z -> trip s x (n+m) z.
Proof. intros X Y;induction X;[exact Y|eapply go;eauto]. Qed.

Section Lower.
Variables h r a b p q joint : nat.
Hypothesis hard : forall x,level h x -> load x<=1 -> top x=false -> blocked (r-1) x.

Hypothesis narrow : forall i x,came h (S r) i x -> load x=1 -> top x=true -> a<=i.
Hypothesis wide : forall i x,came h (S (S r)) i x -> load x=1 -> top x=true -> b<=i.
Hypothesis visit : forall i x,came h r i x -> top x=true -> p<=i.
Hypothesis easy : forall i x,came h (S (S r)) i x -> top x=true -> q<=i.
Local Notation F := (pair h (S r) False).
Local Notation R := (pair h r True).
Local Notation demand := (Nat.min (a+b+joint) (2*a+p+q)).

Hypothesis second_price : forall i x,came h r i x ->
 load x=1 -> top x=true -> demand<=i+b+2*q.

Definition share limit := forall i j x,came h (S r) i x -> came h r j x -> top x=true ->
 load x<limit -> joint<=i+j.

Section AtRoot.
Variable limit:nat.
Hypothesis same:share limit.
Lemma meet x y f t :
 top x=true -> top y=true -> load x+load y<=limit ->
 F x y f -> explain h r True x y t -> demand<=f+t.
Proof.
 intros A B S0 U (i&j&X&Y&K&D).
 destruct (D I) as [(l&w&n&W&Z&G&N&E)|[H|[H|(l&w&n&W&Z&G&N&E)]]].
 - pose proof (narrow _ _ W Z G).
   pose proof (reverse_path _ _ _ _ N ltac:(lia)) as Rev.
   destruct U as [(u&v&M&P&Q&_)|(u&v&M&P&Q&_)].
   + pose proof (wide _ _ (chain _ _ _ _ _ _ M (widen _ (S (S r)) _ _ _ Rev ltac:(lia))) Z G).
     pose proof (paid _ A).
     pose proof (same _ _ _ P Y B ltac:(lia));lia.
   + pose proof (narrow _ _ (chain _ _ _ _ _ _ P Rev) Z G).
     pose proof (visit _ _ Y B). pose proof (easy _ _ M B);lia.
 - exfalso;apply (H 0 x);[constructor|exact A].
 - exfalso;apply (H 0 y);[constructor|exact B].
 - pose proof (second_price _ _ W Z G).
   pose proof (easy _ _ (widen (S r) (S (S r)) _ _ _ X (Nat.le_succ_diag_r _)) A).
   pose proof (reverse_path (S r) _ _ _ (widen r (S r) _ _ _ N (Nat.le_succ_diag_r _)) ltac:(lia)) as Rev.
   destruct U as [(u&v&M&P&Q&_)|(u&v&M&P&Q&_)].
   + pose proof (wide _ _ (chain _ _ _ _ _ _ (widen (S r) (S (S r)) _ _ _ P ltac:(lia))
       (widen _ (S (S r)) _ _ _ Rev ltac:(lia))) Z G).
     pose proof (easy _ _ M A);lia.
   + pose proof (wide _ _ (chain _ _ _ _ _ _ M (widen _ (S (S r)) _ _ _ Rev ltac:(lia))) Z G).
     pose proof (easy _ _ (widen (S r) (S (S r)) _ _ _ P ltac:(lia)) A);lia.
Qed.

Lemma meet_pair x y f t : top x=true -> top y=true -> load x+load y<=limit ->
 F x y f -> R x y t -> demand<=f+t.
Proof.
 intros A B C U [V|V].
 - exact (meet _ _ _ _ A B C U V).
 - exact (meet _ _ _ _ B A ltac:(lia) (swap _ _ _ _ _ _ U) V).
Qed.

End AtRoot.

Definition crossing n := exists x y f t,top x=true /\ top y=true /\
 load x+load y<=S r /\ F x y f /\ R x y t /\ S (f+t)<=n.

Lemma more_crossing n m : crossing n -> n<=m -> crossing m.
Proof.
 intros (x&y&f&t&A&B&K&U&J&H) L. exists x,y,f,t. repeat split;try assumption;lia.
Qed.

Lemma cut_board n z : came (S h) (S (S r)) n z -> top z=true -> load z=1 ->
 crossing n.
Proof.
 pose proof (slide h r True (fun _=>hard)) as shrink.
 pose proof (slide h (S r) False (fun E=>False_rect _ E)) as grow.
 assert (step:forall m c x y t,level h x -> level h y ->
   load (fork c x y)<=S (S r) -> F x y t ->
   trip (S (S r)) (fork c x y) m z -> top z=true -> load z=1 ->
   crossing (t+m) \/ (c=true /\ R x y m)).
 { induction m as [|m IH];intros c x y t X Y K U P A B;
   inversion P as [ |i j d w T W V];subst.
   - right. cbn [top] in A;subst c. split;[reflexivity|].
     cbn [load one] in B.
     rewrite (cleared _ _ X ltac:(lia)), (cleared _ _ Y ltac:(lia)).
     exact (first _ _ _ (fun _=>hard)).
   - inversion T;subst;cbn [load one] in W.
     + destruct (IH _ _ _ t X Y W U V A B) as [H|[H J]];[left; eapply more_crossing;[exact H|lia]|].
       left. destruct c;[discriminate|]. cbn [negb one] in W.
       exists x,y,t,m. repeat split;try assumption;lia.
     + match goal with Q:tick x ?x' |- _ =>
       destruct (IH _ _ _ (S t) (same_level _ _ _ Q X) Y W
          (grow _ _ _ _ U Q ltac:(lia)) V A B) as [H|[H J]];
       [left;eapply more_crossing;[exact H|lia]|right;subst c;split;[auto|]];
       cbn [load one] in K;exact (shrink _ _ _ _ J (reverse_tick _ _ Q) ltac:(lia))
       end.
     + match goal with Q:tick y ?y' |- _ =>
       destruct (IH _ _ _ (S t) X (same_level _ _ _ Q Y) W
          (swap _ _ _ _ _ _ (grow _ _ _ _ (swap _ _ _ _ _ _ U) Q ltac:(lia))) V A B)
           as [H|[H J]];
       [left;eapply more_crossing;[exact H|lia]|right;subst c;split;[auto|]];
       cbn [load one] in K; exact (swap _ _ _ _ _ _
         (shrink _ _ _ _ (swap _ _ _ _ _ _ J) (reverse_tick _ _ Q) ltac:(lia)))
       end. }
 unfold came;rewrite start_fork. intros P A B.
 destruct (initial h) as [X E].
 destruct (step n false _ _ 0 X X ltac:(cbn [load one];lia)
      (first h (S r) False (fun E=>False_rect _ E)) P A B) as [H|[H J]];[exact H|discriminate].
Qed.

Theorem cut (same:share (S r)) n z : came (S h) (S (S r)) n z -> top z=true -> load z=1 ->
 S demand<=n.
Proof.
 intros P A B. destruct (cut_board _ _ P A B) as (x&y&f&t&X&Y&K&U&J&H).
 pose proof (meet_pair (S r) same x y f t X Y K U J);lia.
Qed.

(* Pull a pair of route labels backwards across a walk, dropping
   parent toggles. A change in the top bit saves at least one move. *)
Lemma pull m c x y e u v t :
 trip (S (S r)) (fork c x y) m (fork e u v) ->
 load (fork c x y)<=S (S r) -> F u v t ->
 exists w,F x y w /\ w+one c<=t+m+one e.
Proof.
 pose proof (slide h (S r) False (fun E=>False_rect _ E)) as grow.
 induction m as [|m IH] in c,x,y|-*; intros P L B;
  inversion P as [ |i j d w T W V];subst.
 - exists t;split;auto;lia.
 - inversion T;subst;cbn [load] in L.
   + destruct (IH _ _ _ V W B) as (z&J&K).
     exists z;split;auto. destruct c;cbn [negb one] in *;lia.
   + destruct (IH _ _ _ V W B) as (z&J&K). exists (S z);split;[|lia].
     eapply grow;[exact J|now apply reverse_tick|lia].
   + destruct (IH _ _ _ V W B) as (z&J&K). exists (S z);split;[|lia].
     apply swap. eapply grow;[apply swap;exact J|now apply reverse_tick|lia].
Qed.

(* At the first parent placement on the narrower route, charge
   both parent moves. Transfer any later child moves to the wide
   route in reverse order, preserving the actual child positions. *)
Theorem two_visits (same:share r) i j z : came (S h) (S (S r)) i z -> came (S h) (S r) j z ->
 top z=true -> load z<=S r -> 2+demand<=i+j.
Proof.
 pose proof (slide h r True (fun _=>hard)) as shrink.
 unfold came;rewrite start_fork. intros W N Z L.
 destruct (initial h) as [X E].
 pose proof (reverse_path _ _ _ _ W ltac:(cbn [load one];lia)) as B.
 assert (step:forall m x y t,level h x -> level h y -> load x+load y<=S r ->
    R x y t -> trip (S r) (fork false x y) m z -> 2+demand<=i+t+m).
 { induction m as [|m IH];intros x y t A D K U P;
   inversion P as [ |l o d w T G V];subst.
   - discriminate.
   - inversion T;subst;cbn [load one] in G.
     + pose proof (chain _ _ _ _ _ _ (widen _ (S (S r)) _ _ _ V ltac:(lia)) B) as Y.
       destruct (pull _ _ _ _ _ _ _ 0 Y ltac:(cbn [load one negb];lia)
          (first _ _ _ (fun H=>False_rect _ H))) as (f&H&Q).
       cbn [one negb] in Q.
       cbn [one negb] in G. pose proof (meet_pair r same x y f t ltac:(eassumption) ltac:(eassumption) ltac:(lia) H U);lia.
     + match goal with Q:tick x ?x' |- _ =>
       pose proof (IH _ _ (S t) (same_level _ _ _ Q A) D ltac:(lia)
          (shrink _ _ _ _ U Q ltac:(lia)) V);lia end.
     + match goal with Q:tick y ?y' |- _ =>
       pose proof (IH _ _ (S t) A (same_level _ _ _ Q D) ltac:(lia)
          (swap _ _ _ _ _ _ (shrink _ _ _ _ (swap _ _ _ _ _ _ U) Q ltac:(lia))) V);lia end. }
 pose proof (step _ _ _ 0 X X ltac:(lia) (first _ _ _ (fun _=>hard)) N);lia.
Qed.
End Lower.

(* Project up to the first parent placement. One of the two
   interleaved visits has a permanently smaller room. *)
Lemma visits h r u v
 (wide:forall i x,came h (S r) i x -> top x=true -> u<=i)
 (narrow:forall i x,came h r i x -> top x=true -> v<=i) n z :
 came (S h) (S r) n z -> top z=true -> S (u+v)<=n.
Proof.
 pose proof (slide h r False (fun E=>False_rect _ E)) as grow.
 assert (step:forall m x y t,level h x -> level h y ->
   pair h r False x y t ->
   trip (S r) (fork false x y) m z -> top z=true -> S (u+v)<=t+m).
 { induction m as [|m IH];intros x y t X Y U P A;
   inversion P as [ |i j d w T W V];subst.
   - discriminate.
   - inversion T;subst;cbn [load one] in W.
     + destruct U as [(a&b&H&J&K&_)|(a&b&H&J&K&_)];
       pose proof (wide _ _ H ltac:(assumption));
       pose proof (narrow _ _ J ltac:(assumption));lia.
     + match goal with Q:tick x ?x' |- _ =>
       pose proof (IH _ _ (S t) (same_level _ _ _ Q X) Y
          (grow _ _ _ _ U Q ltac:(lia)) V A);lia end.
     + match goal with Q:tick y ?y' |- _ =>
       pose proof (IH _ _ (S t) X (same_level _ _ _ Q Y)
          (swap _ _ _ _ _ _ (grow _ _ _ _ (swap _ _ _ _ _ _ U) Q ltac:(lia))) V A);lia end. }
 unfold came;rewrite start_fork. intros P A.
 destruct (initial h) as [X E].
 exact (step n _ _ 0 X X (first h r False (fun E=>False_rect _ E)) P A).
Qed.

Definition clock h s t (clean:bool) := forall ms,
 legal (tree_size h) (heap_kids (tree_size h)) s empty ms ->
 run empty ms 0=true ->
 (clean=true -> forall u,u<tree_size h -> (run empty ms u=true <-> u=0)) ->
 t<=length ms.

Lemma from_clock h s t c : clock h s t c ->
 forall n x,came h s n x -> top x=true -> (c=true -> load x=1) -> t<=n.
Proof.
 intros H n x P A B.
 destruct (recover h s empty n x P) as (ms&L&E&V). subst n x.
 rewrite roots in A. rewrite total_view in B.
 exact (H ms L A (fun F=>lone _ _ A (B F))).
Qed.

Definition shared h r t := forall i j x,came h (S r) i x ->
 came h r j x -> top x=true -> load x<=r -> t<=i+j.


(* In nine slots, a height-five nonroot singleton can be rebuilt
   within seven. Receiving it as a head start cannot buy a visit. *)
Lemma singleton h s
 (none:forall p,small h s p -> top p=true -> False)
 (lower:forall j,j<h -> exists n p,came j s n p /\ load p=1 /\ top p=true)
 x : level h x -> load x<=1 -> top x=false -> blocked s x.
Proof.
 intros X L A n p T B.
 assert (V:small h s x).
 { destruct (Nat.eq_dec (load x) 0) as [E|E];[exact (idle _ _ _ X E)|].
   destruct (address h x X ltac:(lia)) as (j&_&J&_&M).
   destruct (lower j (J A)) as (m&q&U&Q&R).
   exists m. exact (M _ _ _ U Q R). }
 destruct V as (m&G). exact (none p (ex_intro _ (m+n) (chain _ _ _ _ _ _ G T)) B).
Qed.

Theorem six_joint
 (none:forall p,small 5 7 p -> top p=true -> False)
 (lower:forall j,j<5 -> exists n p,came j 7 n p /\ load p=1 /\ top p=true)
 (c8:clock 5 8 429 true) (c9:clock 5 9 339 true) (c10:clock 5 10 295 true)
 (v8:clock 5 8 190 false) (v10:clock 5 10 140 false)
 (small_join:share 5 8 368 8) :
 shared 6 9 1004.
Proof.
 exact (two_visits 5 8 339 295 190 140 368 (singleton 5 7 none lower)
   (fun i x T Z G=>from_clock _ _ _ _ c9 i x T G (fun _=>Z))
   (fun i x T Z G=>from_clock _ _ _ _ c10 i x T G (fun _=>Z))
   (fun i x T G=>from_clock _ _ _ _ v8 i x T G ltac:(discriminate))
   (fun i x T G=>from_clock _ _ _ _ v10 i x T G ltac:(discriminate))
   (fun i x T Z G=>ltac:(change (1002<=i+295+2*140);pose proof (from_clock _ _ _ _ c8 i x T G (fun _=>Z));lia))
   small_join).
Qed.
Theorem seven_lower
 (none:forall p,small 5 7 p -> top p=true -> False)
 (v11:clock 5 11 125 false) (v10:clock 5 10 140 false)
 (v9:clock 6 9 531 false) (c10:clock 6 10 1001 true)
 (c11:clock 6 11 783 true) (join:shared 6 9 1004) :
 clock 7 11 2789 true.
Proof.
 intros ms L A C. specialize (C eq_refl).
 assert (O:held (tree_size 7) empty<=11) by
   (unfold held;rewrite filter_empty;lia).
 pose proof (to_trip 7 11 empty ms O L) as P.
 assert (B:held (tree_size 7) (run empty ms)=1).
 { assert (Pos: 0<tree_size 7) by (rewrite tree_size_odd;lia). generalize (tree_size 7) C Pos. intros n D PosN.
   destruct n as [|n]; [lia|].
   unfold held. cbn [seq filter]. rewrite A.
   assert (Q:forall ls,(forall i,In i ls -> 0<i<S n) ->
              filter (run empty ms) ls=nil).
   { induction ls as [|u ls IH];[reflexivity|]. intro F.
     specialize (IH ltac:(intros i I;apply F;now right)).
     specialize (F u (or_introl eq_refl)). cbn [filter].
     destruct (run empty ms u) eqn:X;[apply D in X;lia|exact IH]. }
   rewrite Q;[reflexivity|intros i I;apply in_seq in I;lia]. }
 eapply (cut 6 9 1001 783 531 266 1004 (wait_case 5 7 none)
   (fun i x T Z G=>from_clock _ _ _ _ c10 i x T G (fun _=>Z))
   (fun i x T Z G=>from_clock _ _ _ _ c11 i x T G (fun _=>Z))
   (fun i x T G=>from_clock _ _ _ _ v9 i x T G ltac:(discriminate))
   (visits 5 10 125 140
     (fun i x T G=>from_clock _ _ _ _ v11 i x T G ltac:(discriminate))
     (fun i x T G=>from_clock _ _ _ _ v10 i x T G ltac:(discriminate)))
   (fun i x V G Z=>False_rect _ (no_clean 5 7 none i x V G Z))
   (fun i j x V U A B=>join i j x V U A ltac:(lia))
   _ _ P); [now rewrite roots|now rewrite total_view].
Qed.

End Routes.
Print Assumptions Routes.cut.
Print Assumptions Routes.seven_lower.
