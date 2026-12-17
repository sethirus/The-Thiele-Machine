(* Project a clean, possibly interleaved play. One more mark always
   suffices to separate the branches at no extra cost in ticks. *)
From Coq Require Import Arith Lia List Bool.
Require Import ch22_toll.
Import ListNotations ConfinedPlay ReservedBranch RelativeBranch LastPennyFloor.

Section Hold.
Variable pred : nat -> list nat.
Variable k x : nat.
Definition locked C X := forall u:nat, In u X <-> x=u \/ In u C.
Definition skip := branch_trace (fun y=> negb (y=?x)).
Definition saved := branch_marks (fun y=>y=?x).

Lemma retain C w p D (P:gplay pred k C w p D) :
 (forall m, In m w -> ~ In x (pred (sq m))) ->
 forall X, NoDup X -> locked C X ->
 exists Y r, gplay pred (S k) X (skip w) r Y /\ NoDup Y /\ locked D Y /\ r+saved w=p.
Proof.
 induction P as [C|C m B i w p D move rest IH];intros safe X nd E.
 - exists X,0;split;[constructor|auto].
 - specialize (IH ltac:(intros u I;apply safe;right;auto)).
   pose proof (safe m (or_introl eq_refl)) as guard.
   destruct (Nat.eq_dec (sq m) x) as [same|other].
   + assert (locked B X) as L.
     { intro u; rewrite (E u). destruct move;cbn [sq] in same;subst;
       cbn [In];try rewrite in_del;destruct (Nat.eq_dec x u);intuition congruence. }
     destruct (IH X nd L) as (Y&r&G&N&A&cost).
     exists Y,r. unfold skip,branch_trace in *;cbn [filter]. rewrite same,Nat.eqb_refl.
     split;[exact G|]. split;[exact N|]. split;[exact A|].
     destruct move;cbn [sq] in same;subst;unfold saved in *;
       cbn [branch_marks];try rewrite Nat.eqb_refl;lia.
   + assert (H:forall u, In u (pred (sq m)) -> (covered pred X u <-> covered pred C u)).
     { intros u I;unfold covered;rewrite (E u);intuition congruence. }
     assert (size:length X <= S (length C)).
     { change (length X<=length (x::C));apply NoDup_incl_length;auto.
       intros u U;apply (proj1 (E u)) in U;exact U. }
     assert (next:exists Z, gmstep pred (S k) X m Z i /\ locked B Z).
     { destruct move as [C v V F W R|C v I W|C v I W];cbn [sq] in *.
       - exists (v::X);split.
         + constructor;[auto|rewrite (E v);intuition|intros u U;apply (H u U),W,U|lia].
         + intro u;cbn [In];rewrite (E u);tauto.
       - exists (del v X);split.
         + constructor;[rewrite (E v);auto|intros u U;apply (H u U),W,U].
         + intro u;rewrite !in_del,(E u);intuition congruence.
       - exists (del v X);split.
         + apply gmstep_merge;[rewrite (E v);auto|].
           destruct W as (u&U&N);exists u;split;[auto|rewrite (H u U);auto].
         + intro u;rewrite !in_del,(E u);intuition congruence. }
     destruct next as (Z&T&L).
     destruct (IH Z (gmstep_nodup _ _ _ _ _ _ T nd) L) as (Y&r&G&N&A&cost).
     exists Y,(i+r);unfold skip,branch_trace in *;cbn [filter].
     apply Nat.eqb_neq in other;rewrite other;split;[econstructor;eauto|].
     split;[exact N|]. split;[exact A|].
     destruct m;unfold saved in *;cbn [branch_marks sq] in *;try rewrite other;lia.
Qed.

Lemma short C w p D (P:gplay pred k C w p D) :
 In x C -> ~In x D -> length (skip w)<length w.
Proof.
 induction P as [C|C m B i w p D step rest IH];intros I F;[tauto|].
 unfold skip,branch_trace in *;cbn [filter length].
 destruct (negb (sq m=?x)) eqn:U.
 - cbn [length]. apply -> Nat.succ_lt_mono;apply IH;auto.
   apply negb_true_iff,Nat.eqb_neq in U. destruct step;cbn [sq] in U;
     try rewrite in_del;cbn [In];intuition congruence.
 - apply Nat.lt_succ_r,filter_length_le.
Qed.
End Hold.

Definition lane b := branch_trace (inside b).
Definition bill b := branch_marks (inside b).
Definition cells b (C:list nat) := filter (inside b) C.
Definition local b w := Forall (fun m=>inside b (sq m)=true) w.

Lemma separate b w :
 length (lane b w)+length (lane (negb b) w)<=length w.
Proof.
 induction w as [|m w IH];[cbn;lia|]. unfold lane,branch_trace in *.
 cbn [filter length]. destruct (inside b (sq m)) eqn:E.
 - rewrite (apart _ _ E);cbn [length];lia.
 - destruct (inside (negb b) (sq m));cbn [length];lia.
Qed.

Lemma turn_space b C k : length C<S k -> In (root (negb b)) C ->
 length (cells b C)<k.
Proof.
 intros room I. pose proof (opposite_reserves b C (occ_root _ _ I)).
 pose proof (count_split (inside b) C). unfold cells;lia.
Qed.

Lemma tail_reserve b B post : throughout (memb 1) (1::B) post ->
 reserved (inside b) 1 (1::B) post.
Proof.
 intro T. apply (reserve_if _ _ _ _ _ T).
 intros C H. apply memb_spec in H. unfold outside_count.
 assert (K:In 1 (filter (fun v=>negb (inside b v)) C)).
 { apply filter_In. rewrite root_off. auto. }
 destruct (filter _ C);cbn in *;[contradiction|lia].
Qed.

Lemma no_key h b w : forall m,In m (lane b w) ->
 ~In (root b) (tpreds (S h) (sq m)).
Proof.
 intros m I. apply filter_In in I as [_ E].
 assert (sq m<>1) by (intro H;rewrite H,root_off in E;discriminate).
 unfold tpreds. destruct (_ || _)%bool;[cbn;tauto|].
 destruct (_ <? _);destruct b;cbn [In root];lia.
Qed.

Lemma end_locked x Y : NoDup Y -> locked x [] Y -> Y=[x].
Proof.
 intros N H. destruct Y as [|z Z].
 - specialize (H x);cbn in H;tauto.
 - assert (x=z) by (specialize (H z);cbn in H;tauto).
   subst z. inversion N;subst. destruct Z as [|a Z];auto.
   specialize (H a);cbn in *;intuition congruence.
Qed.

Section Children.
Variables h k:nat.
Local Notation graph := (tpreds (S h)).

Lemma cut_tail b B post q :
 gplay graph (S k) (1::B) post q [1] ->
 throughout (memb 1) (1::B) post ->
 gplay graph k (cells b B) (lane b post) (bill b post) [].
Proof.
 intros P T. pose proof (held_outside_reduces_room _ _ (local_feeder h b)
   _ _ _ _ _ _ P (tail_reserve b B post T)) as G.
 cbn [filter] in G. rewrite root_off in G. replace (S k-1) with k in G by lia. exact G.
Qed.

Lemma kept_job b pre p B post q :
 gplay graph (S k) [] pre p B -> In (root b) B ->
 gplay graph (S k) (1::B) post q [1] ->
 throughout (memb 1) (1::B) post ->
 exists L a, gplay graph (S k) [] L a [root b] /\ local b L /\
 length L < length (lane b pre) + length (lane b post) /\
 a + saved (root b) (lane b post) = bill b pre + bill b post.
Proof.
 intros P I Q T.
 pose proof (restrict_play _ _ (local_feeder h b) _ _ _ _ _ P) as F.
 change (gplay graph (S k) [] (lane b pre) (bill b pre) (cells b B)) in F.
 pose proof (cut_tail b B post q Q T) as G.
 assert (X:In (root b) (cells b B)) by (apply filter_In;split;[auto|apply is_root]).
 assert (E:locked (root b) (cells b B) (cells b B)).
 { intros u;intuition congruence. }
 destruct (retain _ _ _ _ _ _ _ G (no_key h b post) _
    (gplay_nodup _ _ _ _ _ _ F (NoDup_nil _)) E) as (Y&r&W&N&Z&paid).
 rewrite (end_locked _ _ N Z) in W.
 exists (lane b pre ++ skip (root b) (lane b post)),(bill b pre + r).
 split;[eapply gplay_join;eauto|].
 split.
 - unfold local;apply Forall_app;split;[apply trace_inside|].
   apply Forall_forall. intros m K. apply filter_In in K as [K _].
   apply filter_In in K;tauto.
 - pose proof (short _ _ _ _ _ _ _ G X ltac:(cbn;auto)).
   rewrite app_length;split;lia.
Qed.

(* Occupied at the turn in k-1 places leaves one free place for
   the parent alongside the first child's retained answer. *)
Definition jobs m t :=
 exists b L a R c U d B,
 gplay graph (S k) [] L a [root (negb b)] /\ local (negb b) L /\
 gplay graph k [] R c B /\ local b R /\ In (root b) B /\ length B<k /\
 gplay graph k B U d [] /\ local b U /\
 a+c+d+1<=m /\ length L+length R+length U+2<=t.

Lemma both_lengths b w :
 length (lane (negb b) w)+length (lane b w)<=length w /\
 bill (negb b) w + bill b w <= branch_marks (fun _=>true) w.
Proof.
 pose proof (separate b w). pose proof (disjoint_spending _ _ (apart b) w).
 unfold bill;split;lia.
Qed.

Lemma projected_jobs pre B p post q :
 gplay graph (S k) [] pre p B -> length B<S k -> (forall b,In (root b) B) ->
 gplay graph (S k) (1::B) post q [1] -> throughout (memb 1) (1::B) post ->
 exists b, jobs (p+q+1-saved (root (negb b)) (lane (negb b) post))
                (length pre+1+length post).
Proof.
 intros P size roots Q T.
 assert (Z:both B=true) by (apply andb_true_iff;split;apply occ_root,roots).
 destruct (split_at_empty _ _ _ _ _ _ P eq_refl Z) as
 (b&u&s&C&m&D&i&v&z&E&M&H&F&one&rest&live&_).
 assert (segment:gplay graph (S k) C (m::v) (i+z) B) by (econstructor;eassumption).
 pose proof (held_outside_reduces_room _ _ (local_feeder h b)
   _ _ _ _ _ _ segment (reserve_if _ _ _ _ _ live (opposite_reserves b))) as R.
 rewrite (filtered_empty _ _ F) in R. replace (S k-1) with k in R by lia.
 destruct (kept_job (negb b) pre p B post q P (roots _) Q T) as (L&a&G&O&len&cost).
 exists b. exists b,L,a,(lane b (m::v)),(bill b (m::v)),(lane b post),(bill b post),(cells b B).
 split;[exact G|]. split;[exact O|]. split;[exact R|]. split;[apply trace_inside|].
 split;[apply filter_In;split;[apply roots|apply is_root]|].
 split.
 - apply turn_space;auto.
 - split;[exact (cut_tail _ _ _ _ Q T)|]. split;[apply trace_inside|].
   destruct (both_lengths b pre) as [A J].
   destruct (both_lengths b post) as [K W].
   rewrite (count_all _ _ _ _ _ _ P) in J. rewrite (count_all _ _ _ _ _ _ Q) in W.
   assert (D1:length (lane b (m::v))<=length (lane b pre)).
   { rewrite E. unfold lane,branch_trace. rewrite filter_app,app_length;lia. }
   assert (D2:bill b (m::v)<=bill b pre) by (rewrite E;apply marks_tail).
   split;lia.
Qed.

Theorem one_more w p : gplay graph (S k) [] w p [1] -> jobs (p+1) (length w).
Proof.
 intro P.
 destruct (last_bad_board _ _ _ _ _ _ P (memb 1) eq_refl) as [Z|F].
 - pose proof (throughout_start _ _ _ Z);discriminate.
 - destruct F as (pre&B&a&m&D&i&post&c&E&cost&H&off&step&Q&T).
   pose proof (throughout_start _ _ _ T) as on. apply memb_spec in on.
   assert (~In 1 B) as N by (rewrite <- memb_spec;congruence).
   rewrite E,app_length. destruct step as [B x V F W R|B x I W|B x I W].
   + destruct on as [eq|bad];[subst x|tauto].
     destruct (projected_jobs _ _ _ _ _ H R (has_roots _ _ W) Q T)
      as (b&e&L&aa&v&cc&u&dd&C&A&B0&G&D&J&K&Y&O&bill0&size).
     exists e,L,aa,v,cc,u,dd,C. cbn [length]. repeat split;auto;lia.
   + apply in_del in on;tauto.
   + apply in_del in on;tauto.
Qed.
End Children.
Print Assumptions projected_jobs.
Print Assumptions one_more.

Section Assembly.
Variables h k : nat.
Local Notation graph := (tpreds (S h)).

Lemma frame b x C w p D X :
 inside b x=false -> graph x<>[] -> gplay graph k C w p D ->
 local b w -> NoDup X -> locked x C X ->
 exists Y, gplay graph (S k) X w p Y /\ NoDup Y /\ locked x D Y.
Proof.
 intros out real G O N H.
 assert (J:forall m,In m w -> ~In x (graph (sq m))).
 { intros m I R. apply Forall_forall with (x:=m) in O;auto.
   destruct (local_feeder h b _ _ O R);congruence. }
 destruct (retain _ _ _ _ _ _ _ G J X N H) as (Y&r&F&Y1&Y2&cost).
 assert (A:skip x w=w /\ saved x w=0).
 { clear G J F cost. induction O as [|m w inside0 more [E V]];[split;auto|].
   assert (Q:(sq m=?x)=false) by (apply Nat.eqb_neq;intro L;rewrite L in inside0;congruence).
   unfold skip,branch_trace,saved in *. split.
   - cbn [filter]. rewrite Q,E. reflexivity.
   - destruct m;cbn [sq branch_marks] in *;auto. rewrite Q;auto. }
 destruct A as [E V]. rewrite E in F. rewrite V,Nat.add_0_r in cost. subst r. exists Y;auto.
Qed.

Lemma all_local b C w p D :
 gplay graph k C w p D -> local b w ->
 (forall x,In x C -> inside b x=true) ->
 forall x,In x D -> inside b x=true.
Proof.
 induction 1 as [C|C m B i w p D G P IH];intros L F;auto.
 inversion L as [|? ? head tail];subst. apply IH;auto.
 intros x X. destruct G;cbn [sq] in head.
 - destruct X as [E|I];[congruence|auto].
 - apply in_del in X;apply F;tauto.
 - apply in_del in X;apply F;tauto.
Qed.

Theorem assemble m t : 0<h -> jobs h k m t ->
 exists w p, gplay graph (S k) [] w p [1] /\ p<=m /\ length w<=t.
Proof.
 intros pos (b&L&a&R&c&U&d&B&left&OL&out&OR&hit&small&back&OU&fee&time).
 set (x:=root (negb b)).
 assert (X:inside b x=false).
 { unfold x. pose proof (apart _ _ (proj1 (is_root (negb b)))) as E.
   rewrite negb_involutive in E;exact E. }
 assert (hi:4<=2^(S h)) by (rewrite Nat.pow_succ_r by lia;pose proof (Nat.pow_gt_1 2 h ltac:(lia) ltac:(lia));lia).
 assert (z:1<2^(S (S h))) by (apply Nat.pow_gt_1;lia).
 assert (xr:graph x<>[]) by (apply tpreds_stored;unfold x,root;destruct b;cbn [negb];rewrite Nat.pow_succ_r by lia;lia).
 assert (xn:x<>1) by (unfold x,root;destruct b;discriminate).
 assert (stored: graph 1<>[]) by (apply tpreds_stored;lia).
 assert (nd:NoDup [x]) by (constructor;[cbn;tauto|constructor]).
 destruct (frame b x _ _ _ _ [x] X xr out OR nd ltac:(intro u;cbn;tauto)) as (Y&P&N&E).
 assert (own:forall u,In u B->inside b u=true) by (eapply all_local;[exact out|exact OR|cbn;tauto]).
 assert (not1:~In 1 Y).
 { rewrite (E 1). intros [A|A];[congruence|]. specialize (own 1 A);rewrite root_off in own;congruence. }
 assert (space:length Y<S k).
 { assert (length Y<=length (x::B)) by (apply NoDup_incl_length;[auto|intros u I;apply (E u);auto]).
   cbn [length] in *;lia. }
 assert (both0:forall e,In (root e) Y).
 { intro e;apply (E _). unfold x;destruct b,e;cbn [negb];auto. }
 assert (place:gmstep graph (S k) Y (Place 1) (1::Y) 0).
 { constructor;auto.
   destruct (tpreds_cases _ _ stored) as [_ [[_ H]|[V _]]];[|lia].
   rewrite H;intros u [<-|[<-|[]]];right;[apply (both0 false)|apply (both0 true)]. }
 assert (miss: exists u,In u (graph x) /\ ~covered graph (1::Y) u).
 { unfold x,root in *;destruct b;cbn [negb] in *.
   - exists 4.
     destruct (tpreds_cases _ _ xr) as [_ [[_ H]|[V _]]];[|lia].
     rewrite H;split;[left;auto|]. unfold covered. intros [no|[A|I]].
     + exact (tpreds_stored (S h) 4 ltac:(rewrite Nat.pow_succ_r by lia;lia) no).
     + discriminate.
     + apply (E 4) in I. destruct I as [A|I];[discriminate|]. specialize (own 4 I);discriminate.
   - exists 6. destruct (tpreds_cases _ _ xr) as [_ [[_ H]|[V _]]];[|lia].
     rewrite H;split;[left;auto|]. unfold covered. intros [no|[A|I]].
     + exact (tpreds_stored (S h) 6 ltac:(rewrite Nat.pow_succ_r by lia;lia) no).
     + discriminate.
     + apply (E 6) in I. destruct I as [A|I];[discriminate|]. specialize (own 6 I);discriminate. }
 set (Z:=del x (1::Y)).
 assert (lift:gmstep graph (S k) (1::Y) (Merge x) Z 1).
 { apply gmstep_merge;auto. right;apply (E x);auto. }
 assert (locked 1 B Z) as F.
 { intro u. unfold Z;rewrite in_del;cbn [In];rewrite (E u).
   assert (~In x B) by (intro I;specialize (own x I);congruence).
   intuition congruence. }
 destruct (frame b 1 _ _ _ _ Z (root_off b) stored back OU
   (gmstep_nodup _ _ _ _ _ _ lift (gmstep_nodup _ _ _ _ _ _ place N)) F) as (W&G&W1&W2).
 rewrite (end_locked _ _ W1 W2) in G.
 assert (suf:gplay graph (S k) Y (Place 1::Merge x::U) (0+(1+d)) [1]).
 { econstructor;[exact place|]. econstructor;eauto. }
 eexists;eexists;split;[exact (gplay_join _ _ _ _ _ _ _ _ _ left
     (gplay_join _ _ _ _ _ _ _ _ _ P suf))|]. rewrite !app_length;cbn [length];lia.
Qed.
End Assembly.
Print Assumptions assemble.

(* Compare the two minimum bills at the same deadline. Heights in
   graph are one larger than h. The game on a leaf needs no paid lift. *)
Definition done_by h k t p :=
 exists w q, gplay (tpreds (S h)) (S k) [] w q [1] /\ q<=p /\ length w<=t.
Definition least (P:nat->Prop) p := P p /\ forall q,P q->p<=q.

Lemma allow h k m t m' t' :
 jobs h k m t -> m<=m' -> t<=t' -> jobs h k m' t'.
Proof.
 intros (b&L&a&R&c&U&d&B&H&O&G&Q&I&K&F&T&J&W) C D.
 exists b,L,a,R,c,U,d,B;repeat split;auto;lia.
Qed.

Theorem bounds h k m t : 0<h ->
 (jobs h k m t -> done_by h k t m) /\
 (done_by h k t m -> jobs h k (m+1) t).
Proof.
 intro H;split;[apply assemble;auto|].
 intros (w&p&G&M&U). eapply allow;[exact (one_more _ _ _ _ G)|lia|auto].
Qed.

Theorem dichotomy h k t m p : 0<h ->
 least (done_by h k t) m -> least (fun a=>jobs h k a t) p ->
 p=m \/ p=m+1.
Proof.
 intros H [M A] [P B].
 pose proof (A p (proj1 (bounds _ _ _ _ H) P)).
 pose proof (B (m+1) (proj2 (bounds _ _ _ _ H) M)). lia.
Qed.

Theorem first_mark h k t : done_by h k t 0 ->
 least (fun a=>jobs h k a t) 1.
Proof.
 intros (w&q&G&M&T). split.
 - eapply allow;[exact (one_more _ _ _ _ G)|lia|auto].
 - intros p (b&L&a&R&c&U&d&B&H&O&F&Q&I&K&P&V&J&W);lia.
Qed.
Print Assumptions bounds.
Print Assumptions dichotomy.
Print Assumptions first_mark.
