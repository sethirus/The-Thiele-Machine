(* The last lift may be omitted while the final board is short of
   its allowed supply. The peak before editing need not be preserved. *)
From Coq Require Import Arith Lia List Bool.
Require Import ch22_tree_floors Early Recover.
Import ListNotations.
Set Implicit Arguments.

Lemma counted xs dom : NoDup dom -> incl xs dom ->
 total (occ xs) dom=length xs.
Proof.
 intros N. induction xs as [|v xs IH];intros F.
 - clear N F. induction dom;simpl;auto.
 - specialize (IH (fun u I => F u (in_cons _ _ _ I))).
   assert (V:In v dom) by (apply F;now left).
   pose proof (total_eqb_le_one v dom N) as U.
   assert (P:0<total (fun u=>one (v=?u)) dom).
   { clear - V. induction dom as [|u dom IH];[contradiction|].
     cbn [total]. destruct V as [<-|V].
     - rewrite Nat.eqb_refl;cbn [one];lia.
     - specialize (IH V);lia. }
   assert (D:forall l,total (occ (v::xs)) l=
      total (fun u=>one (v=?u)) l + total (occ xs) l).
   { induction l as [|u l IHl];[auto|]. cbn [total]. rewrite IHl.
     cbn [occ];lia. }
   rewrite D,IH. simpl;lia.
Qed.

Lemma point xs v :
 2*one (active empty xs v)<=occ xs v+one (run empty xs v) /\
 (2*one (active empty xs v)=occ xs v+one (run empty xs v) <-> occ xs v<=2).
Proof.
 unfold active;rewrite run_parity.
 destruct (occ xs v) as [|[|[|k]]];[cbn;lia|cbn;lia|cbn;lia|].
 assert (Q:(0 <? S (S (S k)))=true) by reflexivity. rewrite Q,orb_true_l. cbn [one].
 lia.
Qed.

Lemma balanced xs dom :
 2*length (filter (active empty xs) dom) <=
 total (occ xs) dom + length (filter (run empty xs) dom) /\
 (2*length (filter (active empty xs) dom) =
 total (occ xs) dom + length (filter (run empty xs) dom) <->
 forall v, In v dom -> occ xs v<=2).
Proof.
 induction dom as [|u dom [A B]].
 - simpl. intuition.
 - rewrite !length_filter_cons. cbn [total].
   destruct (point xs u) as [P Q]. split;[lia|].
   split.
   + intros K v [<-|V];[apply Q;lia|]. apply B;[lia|auto].
   + intros T.
     assert (U:occ xs u<=2) by (apply T;now left).
     apply Q in U.
     pose proof (proj2 B (fun v I => T v (in_cons _ _ _ I))). lia.
Qed.

Section Full.
Variables n s:nat.
Variable kids:nat -> list nat.
Notation ok := (legal n kids s).
Notation load := (held n).
Definition used xs := length (filter (active empty xs) (seq 0 n)).

Theorem equality xs : ok empty xs ->
 (2*used xs=length xs+s <-> once xs /\ load (run empty xs)=s).
Proof.
 intro L. unfold used.
 assert (I:incl xs (seq 0 n)).
 { intros v V;apply in_seq. pose proof (legal_lt n kids s empty xs v L V);lia. }
 destruct (balanced xs (seq 0 n)) as [P Q].
 rewrite (@counted xs (seq 0 n) (seq_NoDup n 0) I) in P,Q.
 assert (C:load (run empty xs)<=s).
 { apply (capacity n kids s _ _ L). unfold held;rewrite filter_empty;lia. }
 unfold held in *. split.
 - intro E. split;[|lia]. intro v. destruct (in_dec Nat.eq_dec v xs) as [V|V].
   + apply Q;[lia|now apply I].
   + rewrite occ_In in V;lia.
 - intros [O A]. rewrite <-A. apply Q. intros;apply O.
Qed.

Fixpoint rises (b:board) (xs:list nat) :=
 match xs with
 | [] => True
 | v::ys => b v=false /\ rises (toggle v b) ys
 end.

Lemma final_lift b xs : rises b xs \/
 exists p v q, xs=p++v::q /\ run b p v=true /\ rises (toggle v (run b p)) q.
Proof.
 revert b;induction xs as [|w xs IH];intros b;[left;exact I|].
 destruct (IH (toggle w b)) as [H|(p&v&q&D&B&R)].
 - destruct (b w) eqn:W;[right;exists [],w,xs;auto|left;now split].
 - right;exists (w::p),v,q;subst;rewrite run_cons;auto.
Qed.

Lemma kept b xs : rises b xs ->
 forall v, In v xs \/ b v=true -> run b xs v=true.
Proof.
 revert b;induction xs as [|w xs IH];intros b R v I.
 - destruct I as [[]|I];exact I.
 - destruct R as [A R]. rewrite run_cons. apply IH;auto. unfold toggle.
   destruct (Nat.eqb_spec v w);subst;[rewrite A;auto|]. simpl in I. intuition congruence.
Qed.

Lemma rising_bound b xs : ok b xs -> rises b xs -> load b+length xs<=load (run b xs).
Proof.
 revert b;induction xs as [|v xs IH];intros b L R.
 - rewrite Nat.add_0_r;apply le_n.
 - destruct L as [[V _] L];destruct R as [B R].
   specialize (IH _ L R). rewrite run_cons. simpl length.
   pose proof (put_more n b v V B);lia.
Qed.

Lemma feed b c v xs : ok c xs -> missing v b c -> ~In v xs ->
 load b+length xs<=s -> ok b xs /\ missing v (run b xs) (run c xs).
Proof.
 revert b c. induction xs as [|w xs IH]; intros b c T M N H;[now split|].
 destruct T as [[W [K _]] T]. destruct M as (B&C&E).
 assert (A:v<>w) by (intro F;apply N;now left).
 simpl length in H.
 assert (J:missing v (toggle w b) (toggle w c)).
 { unfold missing,toggle. rewrite (proj2 (Nat.eqb_neq v w) A).
   repeat split;auto. intros k I;now rewrite E. }
 specialize (IH _ _ T J ltac:(intro I;apply N;now right)
   ltac:(pose proof (held_toggle n b w);lia)).
 rewrite !run_cons. split;[split;[|tauto]|tauto].
 split;auto. split;[|lia]. intros k I. destruct (Nat.eq_dec k v);[now subst|].
 rewrite <-E;auto.
Qed.

Lemma gain v b c :
 v<n -> missing v b c -> load b=S (load c).
Proof.
 intros V (B&C&E).
 assert (T:forall u,b u=toggle v c u).
 { intro u;unfold toggle;destruct (Nat.eqb_spec u v);[subst;now rewrite B,C|now rewrite E]. }
 assert (Q:load b=load (toggle v c)).
 { unfold held;f_equal. induction (seq 0 n);[auto|]. simpl;now rewrite T,IHl. }
 rewrite Q. pose proof (put_more n c v V C). pose proof (held_toggle n c v);lia.
Qed.

Lemma omit p v q :
 ok empty (p++v::q) -> once (p++v::q) -> run empty p v=true ->
 rises (toggle v (run empty p)) q ->
 load (run empty (p++v::q)) < s ->
 ok empty (p++q) /\ once (p++q) /\
 used (p++q)=used (p++v::q) /\
 load (run empty (p++q))=S (load (run empty (p++v::q))) /\
 forall u,run empty (p++v::q) u=true -> run empty (p++q) u=true.
Proof.
 intros L O H R F.
 apply legal_app in L as [A [[V _] T]].
 assert (I:In v p) by (apply (run_changed p empty v);rewrite H;discriminate).
 assert (N:~In v q).
 { apply occ_In in I;rewrite occ_In. specialize (O v).
   rewrite split_count in O;cbn [occ] in O;rewrite Nat.eqb_refl in O;cbn [one] in O;lia. }
 assert (M:missing v (run empty p) (toggle v (run empty p))).
 { unfold missing,toggle. rewrite Nat.eqb_refl,H.
   repeat split. intros u U;now rewrite (proj2 (Nat.eqb_neq u v) U). }
 rewrite run_app,run_cons in F.
 destruct (@feed _ _ _ q T M N ltac:(pose proof (@rising_bound _ q T R);pose proof (@gain v _ _ V M);lia)) as [G J].
 split;[apply legal_app;auto|]. split.
   + intro u. specialize (O u). rewrite split_count in O|-*. cbn [occ] in O;lia.
   + split.
     * unfold used. f_equal. induction (seq 0 n) as [|a dom IH];[auto|].
   assert (D:active empty (p++q) a=active empty (p++v::q) a).
   { destruct (Nat.eq_dec a v) as [->|Y].
       -- rewrite !touched_active;auto;apply in_or_app;auto.
       -- unfold active;rewrite !run_parity,!split_count.
       cbn [occ]. now rewrite (proj2 (Nat.eqb_neq v a) (not_eq_sym Y)). }
   simpl. rewrite D,IH;auto.
     * rewrite !run_app,run_cons. split;[exact (@gain v _ _ V J)|].
   destruct J as (X&_&E). intros u U. destruct (Nat.eq_dec u v);[now subst|].
   rewrite <-E;auto.
Qed.

(* Work with the exact offered room. The original play may have
   needed strictly less. Preserve each requested occupied spot. *)
Theorem fill xs :
 ok empty xs -> once xs -> s<=used xs ->
 exists ys, ok empty ys /\ once ys /\ used ys=used xs /\
   load (run empty ys)=s /\ length ys+s=2*used xs /\ incl ys xs /\
   forall u,run empty xs u=true -> run empty ys u=true.
Proof.
 assert (B:forall d xs,load (run empty xs)+d=s ->
   ok empty xs -> once xs -> s<=used xs ->
   exists ys,ok empty ys /\ once ys /\ used ys=used xs /\
    load (run empty ys)=s /\ length ys+s=2*used xs /\ incl ys xs /\
    forall u,run empty xs u=true -> run empty ys u=true).
 { induction d as [|d IH];intros t F L O G.
   - exists t. rewrite Nat.add_0_r in F.
     pose proof (proj2 (@equality t L) (conj O F)). intuition auto using incl_refl.
   - destruct (final_lift empty t) as [D|(p&v&q&->&H&R)].
     + assert (U:used t=load (run empty t)).
       { unfold used,held. f_equal. induction (seq 0 n) as [|a dom J];[auto|].
         assert (K:active empty t a=run empty t a).
         { unfold active. destruct (0 <? occ t a) eqn:M;[|reflexivity].
           apply Nat.ltb_lt,occ_In in M. symmetry. exact (@kept empty t D a (or_introl M)). }
         simpl. now rewrite K,J. }
       lia.
     + destruct (@omit p v q L O H R ltac:(lia)) as (A&C&U&E&K).
       destruct (IH (p++q) ltac:(lia) A C ltac:(lia)) as (ys&P&Q&T&Y&Z&M&V).
       exists ys. rewrite <-U. repeat split;auto.
       intros u I. apply M in I. apply in_app_or in I. apply in_or_app.
       destruct I;[auto|right;now right]. }
 intros L O G.
 assert (C:load (run empty xs)<=s).
 { apply (capacity n kids s _ _ L). unfold held;rewrite filter_empty;lia. }
 exact (B (s-load (run empty xs)) xs ltac:(lia) L O G).
Qed.

(* Any finite graph on which every node is needed by the target. *)
Theorem reach_exact root :
 (forall v,v<n -> needs kids root v) -> s<=n ->
 ((exists xs, ok empty xs /\ run empty xs root=true /\ length xs+s=2*n) <->
  (exists xs, ok empty xs /\ run empty xs root=true /\ once xs)).
Proof.
 intros D S.
 assert (U:forall xs,ok empty xs -> run empty xs root=true -> used xs=n).
 { intros xs L A. unfold used. rewrite filter_full,seq_length;auto.
   intros v V. apply in_seq in V. apply touched_active.
   eapply closure;[exact L| | |apply D;lia].
   - discriminate.
   - apply (run_changed xs empty root);rewrite A;discriminate. }
 split;intros (xs&L&A&E).
 - exists xs. split;[exact L|]. split;[exact A|].
   pose proof (@equality xs L) as K. rewrite (U xs L A) in K.
   apply K;lia.
 - specialize (U xs L A).
   destruct (@fill xs L E ltac:(lia)) as (ys&Y&_&_&_&Z&_&V).
   exists ys. split;[exact Y|]. split;[auto|lia].
Qed.
End Full.
Print Assumptions equality.
Print Assumptions omit.
Print Assumptions fill.
Print Assumptions reach_exact.
