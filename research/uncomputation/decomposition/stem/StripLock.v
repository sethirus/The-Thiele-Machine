(** A free return in eight slots can never lift the last upper penny.
    Until then the folded tree alone still has only seven slots. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll LongBoard StepProof Footprint Two.
Import ListNotations TriangleFive ConfinedPlay ReservedBranch.

Definition below v := v <? 100.
Definition bottom C := filter below C.
Definition up C := exists v, In v C /\ 100<=v.

Lemma footprint_flags C : flags (bottom C) cells=clear 0 (flags C cells).
Proof.
 assert (E:forall x,memb x (bottom C)= if below x then memb x C else false).
 { intro x. unfold bottom. destruct (below x) eqn:B.
   - destruct (memb x C) eqn:T.
     + apply memb_spec, filter_In;split;[apply memb_spec|];auto.
     + apply memb_false. rewrite filter_In. apply memb_false in T. tauto.
   - apply memb_false;rewrite filter_In. intros [_ H];congruence. }
 change (map (fun x=>memb x (bottom C)) cells=clear 0 (flags C cells)).
 rewrite (map_ext (fun x=>memb x (bottom C)) _ E).
 reflexivity.
Qed.
Lemma high v C : 138<=v<=146 -> In v C -> top 0 (flags C cells)=true.
Proof.
 intros N I. apply memb_spec in I.
 assert (P:forall i xs, i+length xs<=9 -> In true xs ->
   forall ys,top i (xs++ys)=true).
 { intros i xs;revert i. induction xs as [|x xs IH];intros i L U ys;[contradiction|].
   cbn [length] in L. cbn [app top]. rewrite (proj2 (Nat.ltb_lt i 9) ltac:(lia)).
   rewrite andb_true_r,orb_true_iff. destruct U;[auto|right;apply IH;auto;lia]. }
 change (top 0 (flags C (rev (seq 138 9)++skipn 9 cells))=true).
 unfold flags;rewrite map_app;apply P;[rewrite map_length,rev_length,seq_length;lia|].
 apply in_map_iff;exists v;split;auto. rewrite <-in_rev,in_seq;lia.
Qed.
Definition root_test n i t := follow (i+n) true (fold_left (fun t i=>follow i false t) (seq i n) t).
Lemma run_low n i t bs :
 reads i (repeat false n++bs) t=reads (i+n) bs
    (fold_left (fun t i=>follow i false t) (seq i n) t).
Proof.
 revert i t. induction n as [|n IH];intros i t.
 - rewrite Nat.add_0_r;reflexivity.
 - cbn [repeat app reads seq fold_left];rewrite IH. replace (i+S n) with (S i+n) by lia;reflexivity.
Qed.
Lemma impossible n i t bs :
 root_test n i t=Leaf false ->
 reads i (repeat false n++true::bs) t<>true.
Proof.
 unfold root_test. intros A. rewrite run_low.
 remember (fold_left (fun t i=>follow i false t) (seq i n) t) as a.
 cbn [reads]. rewrite A,reads_leaf. discriminate.
Qed.
Lemma no_root t C : root_test 47 0 t=Leaf false -> admits t (bottom C) -> ~In 1 C.
Proof.
 unfold admits;rewrite footprint_flags. intros T H I. apply memb_spec in I.
 assert (eq:clear 0 (flags C cells)=repeat false 47++memb 1 C::flags C (skipn 48 cells))
    by reflexivity.
 rewrite eq,I in H. exact (impossible 47 0 t (flags C (skipn 48 cells)) T H).
Qed.
Lemma below_only C : admits two0 (bottom C) -> ~In 1 C.
Proof. apply no_root. vm_compute;reflexivity. Qed.
Lemma isolated t C v : shed 62 0 7 false t two0=true -> length C<=7 -> 138<=v<=146 -> In v C ->
 admits t C -> admits two0 (bottom C).
Proof.
 intros chk L G V A. unfold admits;rewrite footprint_flags.
 pose proof (flags_space _ distinct C) as B.
 apply (shed_ok (flags C cells) 0 7 false t two0);[|exact (high v C G V)|lia|exact A].
 unfold flags;rewrite map_length. exact chk.
Qed.

Lemma inputs v u : below v=true -> In u (graph v) -> graph u=[] \/ below u=true.
Proof.
 unfold below;intros V. assert (A:forallb (fun v=>forallb below (graph v)) (seq 0 100)=true)
 by (vm_compute;reflexivity).
 apply forallb_forall with (x:=v) in A;[|apply Nat.ltb_lt in V;apply in_seq;lia].
 intro I;right;apply forallb_forall with (x:=u) in A;auto.
Qed.
Lemma space C : up C -> 1<=outside_count below C.
Proof.
 intros (v&I&G). assert (E:In v (filter (fun x=> negb (below x)) C)).
 { apply filter_In;split;auto. apply negb_true_iff,Nat.ltb_ge;auto. }
 unfold outside_count. destruct (filter _ C);[contradiction|simpl;lia].
Qed.

Lemma hold C m D : up C -> ~In 1 C -> gmstep graph 8 C m D 0 -> up D.
Proof.
 intros (v&I&V) B F.
 inversion F as [C0 u U R A E|C0 u U R|];subst.
 - exists v;split;auto;right;auto.
 - destruct (Nat.eq_dec v u) as [eq|different].
   + subst u. unfold graph at 1 in R.
     rewrite (proj2 (Nat.ltb_ge v 100) V) in R.
     destruct (v=?100) eqn:H.
     * exfalso;apply B. destruct (R 1 (or_introl eq_refl));[discriminate|auto].
     * apply Nat.eqb_neq in H.
       exists (v-1);split;[|lia]. rewrite in_del;split;[|lia].
       destruct (R (v-1) (or_introl eq_refl)) as [X|X];auto.
       unfold graph in X. rewrite (proj2 (Nat.ltb_ge (v-1) 100) ltac:(lia)) in X.
       destruct (v-1=?100);discriminate.
   + exists v;rewrite in_del;auto.
Qed.

Lemma stay t C ms w D : stable t=true -> gplay graph 7 C ms w D ->
 w=0 -> length C<=7 -> admits t C -> admits t D.
Proof.
 intros S P; induction P as [|C m B k ms M D single R IH];[auto|].
 intros cost L H. assert (k=0) by lia;subst k.
 apply IH;[lia| |exact (zero _ _ _ _ S single L H)].
 inversion single;subst;try pose proof (del_length_le v C);cbn [length];lia.
Qed.

Lemma keep_low C m D : up C -> length C<=8 -> gmstep graph 8 C m D 0 ->
 stable two0=true -> admits two0 (bottom C) -> admits two0 (bottom D).
Proof.
 intros U L H stable0 A.
 assert (P:gplay graph 8 C [m] 0 D).
 { eapply gplay_cons with (w:=0) (M:=0);[exact H|constructor]. }
 assert (K:reserved below 1 C [m]).
 { cbn [reserved]. split;[destruct m;auto;intro;exact (space C U)|destruct m;auto]. }
 pose proof (held_outside_reduces_room graph below inputs _ _ _ _ _ _ P K) as Q.
 pose proof (count_split below C). pose proof (space C U).
 assert (Y:length (bottom C)<=7) by (unfold bottom;lia).
 eapply stay;[exact stable0|exact Q| |exact Y|exact A].
 destruct m;[reflexivity|reflexivity|inversion H].
Qed.

Theorem trapped C ms w D : stable two0=true -> gplay graph 8 C ms w D ->
 w=0 -> up C -> length C<=8 -> admits two0 (bottom C) -> up D.
Proof.
 intros S P. induction P as [|C m B k ms M D single R IH];[intros;assumption|].
 intros cost U L H. assert (k=0) by lia;subst k.
 apply IH;[lia|exact (hold _ _ _ U (below_only C H) single)| |exact (keep_low _ _ _ U L single S H)].
 inversion single;subst;try pose proof (del_length_le v C);cbn [length];lia.
Qed.

Lemma level (pick:nat->diagram) :
 (forall i,i<=2 -> stable (pick i)=true) ->
 (forall i,i<2 -> discard (pick i) (pick (S i))=true) ->
 forall C ms w D,gplay graph 7 C ms w D -> length C<=7 ->
 forall i,i+w<=2 -> admits (pick i) C -> length D<=7 /\ exists j,j<=2 /\ admits (pick j) D.
Proof.
 intros keep charge C ms w D G.
 induction G as [C|C m B k ms w D H R IH];intros room i bound A.
 - split;auto. exists i;split;auto;lia.
 - assert (L:length B<=7) by (inversion H;subst;try (pose proof (del_length_le v C));simpl;lia).
   destruct k.
   + exact (IH L i ltac:(lia) (zero _ _ _ _ (keep i ltac:(lia)) H room A)).
   + inversion H;subst. destruct (in_dec Nat.eq_dec v cells) as [X|X].
     * apply (IH L (S i));[lia|]. eapply paid;[apply (charge i);lia|exact X|assumption|exact room|exact A].
     * apply (IH L i);[lia|]. unfold admits;rewrite (outside_on cells _ _ v X (lift_member C v));auto.
Qed.
Definition layers j := match j with 0=>two0 | 1=>two1 | _=>two2 end.
Lemma all_shed j : shed 62 0 7 false (layers j) two0=true.
Proof. destruct j as [|[|j]];[vm_compute;reflexivity|vm_compute;reflexivity|exact foot_test]. Qed.
Lemma folded_closed :
 (forall i,i<=2 -> stable (layers i)=true) ->
 (forall i,i<2 -> discard (layers i) (layers (S i))=true) ->
 forall C ms w v, gplay graph 7 [] ms w C -> w<=2 -> 138<=v<=146 -> In v C ->
 forall ns D,gplay graph 8 C ns 0 D -> up D.
Proof.
 intros keep charge C ms w v P W B V ns D R.
 assert (start:admits (layers 0) []) by (vm_compute;reflexivity).
 destruct (level layers keep charge _ _ _ _ P ltac:(simpl;lia) 0 W start) as (L&j&J&H).
 eapply trapped;[exact (keep 0 ltac:(lia))|exact R|reflexivity|exists v;split;[exact V|lia]|lia|].
 exact (isolated _ _ _ (all_shed j) L B V H).
Qed.
Print Assumptions folded_closed.
