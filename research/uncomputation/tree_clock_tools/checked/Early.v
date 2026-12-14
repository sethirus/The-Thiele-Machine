From Coq Require Import Arith Bool List Lia.
Require Import ch22_tree_floors.
Import ListNotations.
Set Implicit Arguments.

Section Earlier.
Variable n : nat.
Variable kids : nat -> list nat.
Variable room : nat.
Notation ok := (legal n kids room).
Notation possible := (can_toggle n kids room).

Fixpoint puts (b:board) (ms:list nat) :=
 match ms with
 | []=>[]
 | v::xs=>let rest:=puts (toggle v b) xs in if b v then rest else v::rest
 end.
(* For each placement, count the moves yet to come. Pulling a lift
   across any placement strictly decreases this natural number. *)
Fixpoint weight (b:board) (ms:list nat) :=
 match ms with
 | []=>0
 | v::xs=>(if b v then 0 else length xs)+weight (toggle v b) xs
 end.
Definition agrees (b c:board) := forall k, b k=c k.
Lemma held_le b c :
 (forall k, c k=true -> b k=true) -> held n c<=held n b.
Proof.
 intros L. unfold held. apply NoDup_incl_length;[apply NoDup_filter,seq_NoDup|].
 intros u H;apply filter_In in H as [A B]. apply filter_In;auto.
Qed.
Lemma transfer b c v :
 (forall k, c k=true -> b k=true) ->
 c v=b v -> (forall k, In k (kids v)->c k=b k) ->
 possible b v -> possible c v.
Proof.
 intros D E F (N&A&B). split;auto. split.
 - intros k K;rewrite F;auto.
 - rewrite E. intro H; specialize (B H);pose proof (held_le b c D);lia.
Qed.
Lemma identical xs b c :
 agrees b c -> ok b xs ->
 ok c xs /\ agrees (run b xs) (run c xs) /\
 puts b xs=puts c xs /\ weight b xs=weight c xs.
Proof.
 revert b c;induction xs as [|w xs IH];intros b c F H.
 - cbn. auto.
 - destruct H as [P H].
   assert (G:agrees (toggle w b) (toggle w c)) by (intro;unfold toggle;rewrite F;auto).
   destruct (IH _ _ G H) as (O&A&B&C). cbn [legal puts weight]. rewrite !run_cons.
   rewrite B,C,(F w). repeat split;auto.
   + exact (proj1 P).
   + intros k K. rewrite <- F. exact (proj1 (proj2 P) k K).
   + rewrite <- F. intros U. eapply Nat.le_lt_trans;[apply held_le|apply (proj2 (proj2 P));exact U].
     intros k T;rewrite F;exact T.
Qed.

Definition quiet v mid := forall w, In w mid -> w<>v /\ ~In v (kids w).
Definition missing (v:nat) b c := b v=true /\ c v=false /\ forall k, k<>v -> c k=b k.
Lemma move_before v mid suffix b c :
 quiet v mid -> missing v b c -> ok b (mid++v::suffix) ->
 ok c (mid++suffix) /\
 agrees (run b (mid++v::suffix)) (run c (mid++suffix)) /\
 puts b (mid++v::suffix)=puts c (mid++suffix) /\
 weight b (mid++v::suffix)=weight c (mid++suffix)+length (puts b mid).
Proof.
 revert b c; induction mid as [|w mid IH];intros b c Q (U&V&F) H.
 - simpl in H. destruct H as [_ H]. cbn [app puts weight]. rewrite run_cons,U,Nat.add_0_r.
   apply identical;auto. intro k. unfold toggle. destruct (Nat.eqb_spec k v);subst;[now rewrite U,V|now rewrite F].
 - assert (Q1:quiet v mid) by (intros t T;apply Q;now right).
   destruct (Q w (or_introl eq_refl)) as [N K].
   assert (A:missing v (toggle w b) (toggle w c)).
   { unfold missing,toggle. rewrite (proj2 (Nat.eqb_neq v w) (not_eq_sym N)).
     repeat split;auto. intros k I;now rewrite F. }
   destruct H as [P H]. destruct (IH _ _ Q1 A H) as (O&B&C&D).
   cbn [app legal weight puts]. rewrite !run_cons.
   split.
   + split;[|exact O]. eapply (transfer (b:=b));[|apply F;auto| |exact P].
     * intros k T. destruct (Nat.eq_dec k v);[now subst|now rewrite F in T].
     * intros k I. apply F;intro E;subst;contradiction.
   + split;[exact B|]. rewrite C,D,(F w N),!app_length. destruct (b w);simpl;split;[auto|lia|auto|lia].
Qed.

Lemma split_count p q w : occ (p++q) w = occ p w + occ q w.
Proof. induction p;simpl;lia. Qed.

Definition once (xs:list nat) := forall v, occ xs v<=2.
Lemma before p mid suffix v :
 ok empty (p++mid++v::suffix) -> once (p++mid++v::suffix) ->
 run empty p v=true -> possible (run empty p) v.
Proof.
 intros L O H. apply legal_app in L as [A B].
 apply legal_app in B as [_ [[N [K _]] _]].
 split;[exact N|]. split;[|congruence].
 intros k I. specialize (K k I).
 assert (V:In v p) by (apply (run_changed p empty v); rewrite H;discriminate).
 assert (T:In k p).
 { destruct (in_dec Nat.eq_dec k p);auto. exfalso.
   pose proof (kid_held n kids room empty p v k A V I n0). discriminate. }
 apply occ_In in T.
 rewrite !run_parity in K. rewrite run_parity. unfold empty in *. simpl in *.
 specialize (O k);rewrite !split_count in O.
 assert (D:occ p k=1 \/ (occ p k=2 /\ occ mid k=0)) by lia.
 destruct D as [D|[D E]];[now rewrite D|rewrite D,E in K;discriminate].
Qed.

Definition normal xs := forall p mid v s,
 xs=p++mid++v::s -> run empty p v=true -> quiet v mid ->
 puts (run empty p) mid=[].

Lemma paste p b u w : length u=length w ->
 ok (run b p) w ->
 agrees (run (run b p) u) (run (run b p) w) ->
 puts (run b p) u=puts (run b p) w ->
 weight (run b p) w < weight (run b p) u ->
 ok b (p++u) -> ok b (p++w) /\ agrees (run b (p++u)) (run b (p++w)) /\
 puts b (p++u)=puts b (p++w) /\ weight b (p++w)<weight b (p++u).
Proof.
 revert b. induction p as [|a p IH];intros b E W A P D L;[auto|].
 destruct L as [L T]. rewrite run_cons in W,A,P,D.
 destruct (IH _ E W A P D T) as (Q&B&C&F). cbn [app legal weight puts].
 rewrite !run_cons,C,!app_length,E. repeat split;auto;try lia;apply L.
Qed.
Lemma preserves p mid v s :
 once (p++mid++v::s) -> once (p++v::mid++s).
Proof.
 intros O u. specialize (O u);rewrite !split_count in O.
 rewrite split_count. cbn [occ] in *. rewrite split_count;lia.
Qed.
Lemma earlier p mid v s :
 ok empty (p++mid++v::s) -> once (p++mid++v::s) ->
 run empty p v=true -> quiet v mid -> puts (run empty p) mid<>[] ->
 ok empty (p++v::mid++s) /\ agrees (run empty (p++mid++v::s)) (run empty (p++v::mid++s)) /\
 puts empty (p++mid++v::s)=puts empty (p++v::mid++s) /\
 weight empty (p++v::mid++s)<weight empty (p++mid++v::s).
Proof.
 intros L O H Q U. pose proof (@before p mid s v L O H) as T.
 pose proof (proj1 (legal_app _ _ _ _ _ _) L) as [_ B].
 assert (M:missing v (run empty p) (toggle v (run empty p))).
 { unfold missing,toggle. rewrite Nat.eqb_refl,H. repeat split;auto.
   intros t N; now rewrite (proj2 (Nat.eqb_neq t v) N). }
 destruct (@move_before v mid s _ _ Q M B) as (G&F&C&D).
 eapply paste;[| | | | |exact L].
 - simpl. rewrite !app_length. simpl. lia.
 - split;assumption.
 - now rewrite (run_cons _ v).
 - cbn [puts]; now rewrite H.
 - cbn [weight]. rewrite H,D. destruct (puts (run empty p) mid);simpl in *;[tauto|lia].
Qed.

Lemma split_test (xs:list nat) : forall (P:list nat -> list nat -> Prop),
 (forall a b, P a b \/ ~P a b) ->
 (exists a b, xs=a++b /\ P a b) \/ (forall a b, xs=a++b -> ~P a b).
Proof.
 induction xs as [|x xs IH];intros P D.
 - destruct (D [] []) as [A|A].
   + left;exists [],[];auto.
   + right. intros [|t a] b E;[simpl in E;now subst|discriminate].
 - destruct (D [] (x::xs)) as [A|A].
   + left;exists [],(x::xs);auto.
   + destruct (IH (fun a b=>P (x::a) b) ltac:(intros;apply D)) as [(a&b&E&H)|B].
     * left;exists (x::a),b;split;[simpl;now rewrite E|auto].
     * right. intros [|t a] b E.
       -- simpl in E;now subst.
       -- inversion E;subst;now apply B.
Qed.

Definition wrong (b:board) mid rest :=
 match rest with
 | []=>False
 | v::_=>b v=true /\ quiet v mid /\ puts b mid<>[]
 end.
Lemma mistake b mid rest : wrong b mid rest \/ ~wrong b mid rest.
Proof.
 destruct rest as [|v rest];simpl;[tauto|].
 destruct (list_eq_dec Nat.eq_dec (puts b mid) []) as [->|K];[tauto|].
 destruct (b v);[|right;intros [E _];discriminate].
 assert (D:forall w,{w<>v /\ ~ In v (kids w)}+{~(w<>v /\ ~ In v (kids w))}).
 { intro w. destruct (Nat.eq_dec w v);destruct (in_dec Nat.eq_dec v (kids w));tauto. }
 destruct (Forall_dec (fun w=>w<>v /\ ~In v (kids w)) D mid) as [A|A].
 - rewrite Forall_forall in A. left;split;[auto|]. split;assumption.
 - right. intros (_&Q&_). apply A. rewrite Forall_forall;exact Q.
Qed.

Lemma opportunity xs :
 normal xs \/ exists p mid v s, xs=p++mid++v::s /\ wrong (run empty p) mid (v::s).
Proof.
 pose (P:=fun p q=> exists mid rest, q=mid++rest /\ wrong (run empty p) mid rest).
 assert (D:forall p q, P p q \/ ~P p q).
 { intros p q. destruct (split_test q (wrong (run empty p)) (mistake (run empty p))) as [A|A].
   - now left.
   - right; intros (m&r&E&B). exact (A m r E B). }
 destruct (split_test xs P D) as [(p&q&->&m&[|v s]&->&A)|N].
 - contradiction.
 - right. exists p,m,v,s;auto.
 - left;intros p mid v s E H Q.
   destruct (list_eq_dec Nat.eq_dec (puts (run empty p) mid) []) as [I|I];auto.
   exfalso;apply (N _ _ E). exists mid,(v::s);split;[auto|]. unfold wrong;auto.
Qed.
Theorem normalize : forall xs, ok empty xs -> once xs ->
 exists ys, ok empty ys /\ once ys /\ normal ys /\
  length ys=length xs /\ agrees (run empty xs) (run empty ys) /\
  puts empty xs=puts empty ys.
Proof.
 assert (B:forall d xs, weight empty xs<d -> ok empty xs -> once xs ->
   exists ys, ok empty ys /\ once ys /\ normal ys /\
   length ys=length xs /\ agrees (run empty xs) (run empty ys) /\
   puts empty xs=puts empty ys).
 { induction d as [|d IH];intros xs W L O;[lia|].
   destruct (opportunity xs) as [Q|(p&mid&v&s&->&H&Q&U)].
   - exists xs. repeat split;auto.
   - destruct (@earlier p mid v s L O H Q U) as (K&A&P&F).
     destruct (IH _ ltac:(exact (Nat.lt_le_trans _ _ _ F (proj1 (Nat.lt_succ_r _ _) W)))
                   K (@preserves p mid v s O)) as (ys&M&C&Z&D&E&T).
     exists ys. repeat split;auto.
     + rewrite D,!app_length; simpl. rewrite app_length;lia.
     + intro k. rewrite A. apply E.
     + now rewrite P.
 }
 intros xs;apply (B (S (weight empty xs)));lia.
Qed.

(* For a node with one parent, the final toggle of the parent is
   followed by the child's lift before any further placement. *)
Theorem by_parent xs v w :
 ok empty xs -> once xs -> normal xs ->
 In v (kids w) -> (forall u,In v (kids u) -> u=w) -> In w xs ->
 forall p s, xs=p++v::s -> run empty p v=true ->
 exists a mid, p=a++w::mid /\ ~In w (mid++s) /\
   puts (run empty (a++[w])) mid=[].
Proof.
 intros L O R K Q I p s E H. subst xs.
 assert (W:w<>v).
 { intro A;subst w. assert (U:In v p) by (apply (run_changed p empty v);rewrite H;discriminate).
   destruct (in_split v p U) as (m&z&->).
   apply legal_app in L as [L _]. apply legal_app in L as [_ [[_ [C _]] _]].
   specialize (C v K). specialize (O v).
   rewrite !split_count in O. rewrite !run_parity in H.
   cbn [occ] in O. rewrite !Nat.eqb_refl in O. cbn [one] in O.
   assert (M:In v m) by (apply (run_changed m empty v);rewrite C;discriminate).
   apply occ_In in M;lia. }
 assert (A:In v p) by (apply (run_changed p empty v);rewrite H;discriminate).
 specialize (O v). rewrite split_count in O. cbn [occ] in O;rewrite Nat.eqb_refl in O.
 cbn [one] in O. apply occ_In in A.
 assert (S:~In v s) by (rewrite occ_In;lia).
 assert (N:~In w s).
 { intro U. apply legal_app in L as [_ [_ T]].
   pose proof (kid_held n kids room _ s w v T U K S) as B.
   unfold toggle in B;rewrite Nat.eqb_refl,H in B;discriminate. }
 apply in_app_or in I. destruct I as [I|[I|I]];try congruence.
 destruct (last_split w p I) as (a&mid&->&M).
 exists a,mid. split;auto. split;[intro U;apply in_app_or in U;tauto|].
 apply legal_app in L as [L _]. apply legal_app in L as [_ [[_ [C _]] _]].
 specialize (C v K). assert (G:In v a) by (apply (run_changed a empty v);rewrite C;discriminate).
 apply occ_In in G. rewrite split_count in O;cbn [occ] in O.
 assert (B:~In v mid) by (rewrite occ_In;lia).
 eapply (@R (a++[w]) mid v s).
 - rewrite <- !app_assoc;reflexivity.
 - rewrite run_app. cbn [run fold_left]. unfold toggle.
   now rewrite (proj2 (Nat.eqb_neq v w) (not_eq_sym W)),C.
 - intros u U;split;[congruence|]. intro F. specialize (Q u F);congruence.
Qed.
End Earlier.
Print Assumptions normalize.
Print Assumptions by_parent.
