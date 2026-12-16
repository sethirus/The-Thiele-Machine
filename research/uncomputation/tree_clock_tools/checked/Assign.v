(* Assign an actual board to every frame of a count plan. The induction
   carries the ability to lift any pennies owed to the next caller. *)
From Coq Require Import List Arith Bool Lia.
Require Import Hills Finish Prune Plan ch22_tree_floors TreeView Crossing Recover.
Import ListNotations.

Inductive frames : picture -> picture -> list nat -> Prop :=
| wait x : frames x x [load x]
| advance x y z l : tick x y -> frames y z l -> frames x z (load x::l).

Lemma front x y l : frames x y l -> exists r,l=load x::r.
Proof. inversion 1; eauto. Qed.

Lemma mix x y z : walk x y z -> forall a b c d,
 frames a c x -> frames b d y -> frames (fork false a b) (fork false c d) z.
Proof.
 induction 1;intros i j k l A B.
 - inversion A; inversion B; subst; try match goal with H:frames _ _ [] |- _ => inversion H end. constructor.
 - inversion A; subst.
   + match goal with H:walk [] _ _ |- _ => inversion H end.
   + destruct (front _ _ _ B) as [u E]. inversion E;subst.
     eapply advance;[apply left_step;eassumption|]. eapply IHwalk;eauto.
 - inversion B;subst.
   + match goal with H:walk _ [] _ |- _ => inversion H end.
   + destruct (front _ _ _ A) as [u E]. inversion E;subst.
     eapply advance;[apply right_step;eassumption|]. eapply IHwalk;eauto.
Qed.

Inductive drops : picture -> picture -> Prop :=
| none x : drops x x
| fewer x y z : tick x y -> load x=S (load y) -> drops y z -> drops x z.

Lemma link x y z : drops x y -> drops y z -> drops x z.
Proof. intros H; induction H; eauto using fewer. Qed.
Lemma sides b a c x y : drops a c -> drops x y -> drops (fork b a x) (fork b c y).
Proof.
 intros L R. induction L.
 - induction R;[constructor|]. eapply fewer;[apply right_step;eauto|cbn [load];lia|assumption].
 - eapply fewer;[apply left_step;eauto|cbn [load];lia|assumption].
Qed.

Lemma decreases x y : drops x y -> load y<=load x.
Proof. induction 1;lia. Qed.

Lemma collect x y : drops x y -> frames x y (load x::give (load x-load y) (load y)).
Proof.
 induction 1.
 - rewrite Nat.sub_diag;constructor.
 - assert (load z<=load y).
   { eapply decreases;eassumption. }
   replace (load x-load z) with (S (load y-load z)) by lia.
   cbn [give]. replace (load z+(load y-load z)) with (load y) by lia.
   eapply advance;[exact H|exact IHdrops].
Qed.

Lemma then_step a b x : frames a b x ->
 forall c d y, tick b c -> frames c d y -> frames a d (x++y).
Proof. induction 1; intros; cbn; eapply advance; eauto. Qed.

Theorem assign h p xs : plan h p xs -> forall i,
 exists x y, frames (view h i empty) x xs /\ top x=true /\
   load x=Finish.held p /\ drops x y /\ load y=kept p.
Proof.
 induction 1 as [k|h p q xs ys z k P I Q J W];intro i.
 - exists (tip true),(tip k).
   split;[eapply advance;[apply leaf|apply wait]|].
   destruct k;repeat split;try constructor.
   eapply fewer; [exact (leaf true)|reflexivity|constructor].
 - destruct (I (2*i+1)) as (x&e&A&B&C&D&E).
   destruct (J (2*i+2)) as (y&f&F&G&H&U&V).
   pose proof (mix _ _ _ W _ _ _ _ A F) as M.
   pose proof (sides true _ _ _ _ D U) as L.
   assert (R: load (fork true x y) = Finish.top p q) by
     (unfold Finish.top;cbn [load one];lia).
   assert (S: load (fork true e f) = S (kept p+kept q)) by
     (cbn [load one];lia).
   unfold finish. destruct k.
   + exists (fork true e f),(fork true e f).
     split;[|repeat split;try constructor;assumption].
     eapply then_step;[exact M|apply parent;assumption|].
     pose proof (collect _ _ L) as path. rewrite R,S in path. exact path.
   + exists (fork true x y),(fork false e f).
     split.
     * cbn [after Finish.held]. rewrite Nat.sub_diag.
       eapply then_step;[exact M|apply parent;assumption|].
       rewrite <- R. constructor.
     * split;[reflexivity|]. split;[exact R|]. split.
       -- eapply fewer; [exact (parent true _ _ B G)|cbn [load one negb];lia|].
          apply sides;assumption.
       -- change (load e + load f = kept p + kept q). lia.
Qed.
Print Assumptions assign.

Lemma walk_length x y z : walk x y z ->
 length z+1=length x+length y.
Proof. induction 1;cbn [length] in *;lia. Qed.
Lemma give_length a b : length (give a b)=a.
Proof. induction a;cbn [give length];lia. Qed.
Lemma nodes h : tree_size (S h) = 1+tree_size h+tree_size h.
Proof.
 unfold tree_size. replace (S h+1) with (S (h+1)) by lia.
 rewrite Nat.pow_succ_r by lia. pose proof (Nat.pow_nonzero 2 (h+1) ltac:(lia)). lia.
Qed.
Lemma duration h p x : plan h p x ->
 length x+Finish.held p=2*tree_size h+1.
Proof.
 induction 1 as [k|h p q x y z k P I Q J W].
 - destruct k;reflexivity.
 - unfold finish. rewrite app_length. cbn [length]. rewrite give_length,nodes.
   pose proof (walk_length _ _ _ W).
   pose proof (counts k (sound_load P) (sound_load Q)) as (_&_&T&_).
   unfold Finish.top in *. lia.
Qed.

Lemma bounded a b xs : frames a b xs -> forall s,
 (forall u,In u xs -> u<=s) -> trip s a (length xs-1) b.
Proof.
 induction 1;intros s B.
 - constructor.
 - destruct (front _ _ _ H0) as [r ->].
   cbn [length]. replace (S (S (length r))-1) with (S (length r)) by lia.
   eapply go;[exact H|apply B;right;now left|].
   specialize (IHframes s ltac:(intros;apply B;now right)).
   cbn [length] in IHframes. replace (S (length r)-1) with (length r) in IHframes by lia;assumption.
Qed.
Require Import Early Fill CleanFill.
Lemma all_below h v : v<tree_size h ->
 needs (heap_kids (tree_size h)) 0 v.
Proof. rewrite tree_size_odd. apply heap_all_needed. Qed.
Lemma child h v : v<tree_size h -> v<>0 ->
 exists c, In c (heap_kids (tree_size h) 0) /\ needs (heap_kids (tree_size h)) c v.
Proof. intros V N. pose proof (all_below h v V) as H; inversion H;subst;[contradiction|eauto]. Qed.
Lemma no_repeat h s ms :
 let n:=tree_size h in
 legal n (heap_kids n) s empty ms -> ready 0 (heap_kids n) (run empty ms) ->
 length ms+held n (run empty ms)+2=2*n -> once ms /\ ~In 0 ms.
Proof.
 intros n L R E. assert (pos:0<n) by (unfold n;rewrite tree_size_odd;lia).
 pose proof (proj1 (@before_root n 0 _ pos (child h) s ms L R)) as U.
 assert (I:incl ms (seq 0 n)).
 { intros v V;apply in_seq. pose proof (legal_lt n _ s empty ms v L V);lia. }
 destruct (balanced ms (seq 0 n)) as [P Q].
 rewrite (@counted ms (seq 0 n) (seq_NoDup n 0) I) in P,Q.
 unfold used in U. unfold held in E.
 split.
 - intro v. destruct (in_dec Nat.eq_dec v ms) as [V|V].
   + apply Q;[lia|now apply I].
   + rewrite occ_In in V;lia.
 - intro Root. assert (F:forall u,In u (seq 0 n) -> active empty ms u=true).
   { intros u A. apply in_seq in A. apply touched_active.
     eapply closure;[exact L|discriminate|exact Root|apply all_below;lia]. }
   rewrite filter_full,seq_length in P by exact F. lia.
Qed.


Theorem prepare h spare s :
 let n:=tree_size (S h) in Plan.room h spare s ->
 exists ms,legal n (heap_kids n) (s-spare) empty ms /\
  ready 0 (heap_kids n) (run empty ms) /\ held n (run empty ms)<s /\
  once ms /\ ~In 0 ms.
Proof.
 intros n (p&q&xs&ys&z&P&Q&_&_&T&W&B).
 destruct (assign _ _ _ P 1) as (x&u&A&X&C&_).
 destruct (assign _ _ _ Q 2) as (y&v&D&Y&F&_).
 pose proof (mix _ _ _ W _ _ _ _ A D) as M.
 pose proof (bounded _ _ _ M (s-spare) ltac:(intros a I;specialize (B a I);lia)) as H.
 destruct (recover (S h) _ empty _ _ H) as (ms&L&N&V).
 assert (R:ready 0 (heap_kids n) (run empty ms)).
 { unfold ready, heap_kids. destruct (_ <? n);[|contradiction].
   cbn [view] in V. injection V as _ V1 V2.
   intros c [<-|[<-|[]]].
   - rewrite <-(roots h 1),V1. exact X.
   - rewrite <-(roots h 2),V2. exact Y. }
 assert (Z:held n (run empty ms)=Finish.held p+Finish.held q).
 { unfold n. rewrite <-total_view,V. change (load x+load y=Finish.held p+Finish.held q). lia. }
 exists ms. split;[exact L|]. split;[exact R|].
 split;[unfold Finish.top in T;lia|].
 apply (no_repeat (S h) _ _ L R).
 pose proof (duration _ _ _ P) as I. pose proof (duration _ _ _ Q) as J.
 pose proof (walk_length _ _ _ W).
 destruct (front _ _ _ M) as [tail E].
 assert (0<length z) by (rewrite E;simpl;lia).
 unfold n in Z. rewrite Z. rewrite nodes. lia.
Qed.

Definition visits h s :=
 let n:=tree_size (S h) in
 exists xs,legal n (heap_kids n) s empty xs /\ run empty xs 0=true /\ length xs+s=2*n.
Definition cleans h s :=
 let n:=tree_size (S h) in
 exists xs,legal n (heap_kids n) s empty xs /\ alone n 0 (run empty xs) /\ length xs+2*s+1=4*n.

Theorem visit h s : s<=tree_size (S h) -> Plan.room h 0 s -> visits h s.
Proof.
 intros B H. destruct (prepare h 0 s H) as (ms&L&R&U&F&N).
 rewrite Nat.sub_0_r in L.
 apply (proj2 (@reach_exact _ _ _ 0 (all_below (S h)) B)).
 exists (ms++[0]). split.
 - rewrite legal_app. split;[exact L|].
   split;[|exact I]. split;[rewrite tree_size_odd;lia|]. split;[exact R|auto].
 - split.
   + rewrite run_app. change (negb (run empty ms 0)=true).
     now rewrite run_untouched by assumption.
   + intro v. rewrite split_count. destruct v.
     * rewrite occ_In in N. cbn [occ one Nat.eqb];lia.
     * specialize (F (S v)). cbn [occ one Nat.eqb]. lia.
Qed.
Theorem clean h s : s<=tree_size (S h) -> Plan.room h 1 s -> cleans h s.
Proof.
 intros B H. destruct (prepare h 1 s H) as (ms&L&R&U&F&N).
 destruct s as [|s];[lia|].
 replace (S s-1) with s in L by lia.
 assert (proper:forall v,~In v (heap_kids (tree_size (S h)) v)).
 { intro v. unfold heap_kids. destruct (_ <? _);simpl;intuition lia. }
 apply (proj2 (@clean_exact (tree_size (S h)) s 0 _ proper ltac:(rewrite tree_size_odd;lia)
        (heap_root_not_kid _) (child (S h)) B)).
 exists ms. auto.
Qed.
Print Assumptions prepare.
Print Assumptions visit.
Print Assumptions clean.

Require Import Totals.
Definition clocks h v c := visits h v /\ cleans h c.
Theorem witness h v c : v<=tree_size (S h) -> c<=tree_size (S h) ->
 minimum h 0 v /\ minimum h 1 c -> clocks h v c.
Proof.
 intros V C [[P _] [Q _]]. split.
 - apply visit;[exact V|]. now apply room_test.
 - apply clean;[exact C|]. now apply room_test.
Qed.
Theorem all_seven :
 clocks 0 3 3 /\ clocks 1 4 5 /\ clocks 2 6 7 /\ clocks 3 8 9 /\
 clocks 4 13 13 /\ clocks 5 18 19 /\ clocks 6 26 27.
Proof.
 split;[apply witness;[vm_compute;lia|vm_compute;lia|exact height1]|].
 split;[apply witness;[vm_compute;lia|vm_compute;lia|exact height2]|].
 split;[apply witness;[vm_compute;lia|vm_compute;lia|exact height3]|].
 split;[apply witness;[vm_compute;lia|vm_compute;lia|exact height4]|].
 split;[apply witness;[vm_compute;lia|vm_compute;lia|exact height5]|].
 split;[apply witness;[vm_compute;lia|vm_compute;lia|exact height6]|].
 apply witness;[vm_compute;lia|vm_compute;lia|exact height7].
Qed.
Print Assumptions all_seven.
