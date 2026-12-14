(* A placement boundary is a cut just before a placement, or at the end.
   Decide exactly which previously touched nodes are waiting for a lift.
   A parent may still be unplaced at such a cut. *)
From Coq Require Import Arith Bool List Lia.
Require Import ch22_tree_floors Early Finish.
Import ListNotations.
Set Implicit Arguments.

Definition gap_end p q :=
 match q with [] => True | w::_ => run empty p w=false end.

Lemma pending_status p q v :
 once (p++q) -> In v p ->
 (In v q -> run empty p v=true /\ run empty (p++q) v=false) /\
 (~ In v q -> run empty p v=run empty (p++q) v).
Proof.
 intros O I;split.
 - intro J. specialize (O v). rewrite split_count in O.
   apply occ_In in I;apply occ_In in J.
   assert (A:occ p v=1) by lia. assert (B:occ q v=1) by lia.
   rewrite !run_parity,split_count,A,B. now split.
 - intro N. now rewrite run_app,(run_untouched q _ v N).
Qed.

Section Cut.
Variable (n room:nat) (kids:nat -> list nat).
Hypothesis unique : forall v x y, In v (kids x) -> In v (kids y) -> x=y.
Notation ok := (legal n kids room empty).

Theorem next_lift p q w v :
 ok (p++q) -> once (p++q) -> normal kids (p++q) -> gap_end p q ->
 In v (kids w) -> In v p ->
 (In v q <-> run empty (p++q) v=false /\ In w q).
Proof.
 intros L O R E K I.
 destruct (pending_status p q v O I) as [A B].
 split.
 - intro V;destruct (A V) as [H F]. split;auto.
   destruct (in_dec Nat.eq_dec w q) as [W|W];[assumption|exfalso].
   destruct (in_split v q V) as (m&s&D). subst q.
   assert (Q:quiet kids v m).
   { intros u U;split.
     - intros ->. specialize (O v). rewrite !split_count in O.
       apply occ_In in I;apply occ_In in U. cbn [occ] in O.
       rewrite Nat.eqb_refl in O;cbn [one] in O;lia.
     - intro J. pose proof (unique v u w J K);subst u.
       apply W,in_or_app;auto. }
   specialize (R p m v s eq_refl H Q).
   destruct m as [|a m];simpl in E;[congruence|].
   simpl in R. rewrite E in R;discriminate.
 - intros [F W]. destruct (in_dec Nat.eq_dec v q) as [V|V];auto.
   apply legal_app in L as [_ T].
   rewrite <- (B V) in F.
   pose proof (kid_held n kids room _ q w v T W K V). congruence.
Qed.

Lemma touched p q r v :
 ok (p++q) -> In r p -> needs kids r v -> In v p.
Proof.
 intros L I J. apply legal_app in L as [T _].
 eapply closure;[exact T| |exact I|exact J]. discriminate.
Qed.

Theorem done_below p q r :
 ok (p++q) -> once (p++q) -> normal kids (p++q) -> gap_end p q ->
 In r p -> ~In r q ->
 forall v, needs kids r v -> ~In v q /\ run empty p v=run empty (p++q) v.
Proof.
 intros L O R E I N v D.
 assert (B:~In v q).
 { revert N I. induction D as [|w a v K D IH];intros N I;auto.
   assert (J:In a p) by (eapply touched;[exact L|exact I|eapply needs_kid;eauto using needs_here]).
   apply IH;auto. rewrite (next_lift p q w a L O R E K J). tauto. }
 split;auto. apply (proj2 (pending_status p q v O (touched p q L I D)));auto.
Qed.

(* Comparing two cuts with an identical final board on the same play:
   any parent still needed at both cuts has the same child history
   outstanding, provided that child has already appeared. *)
Lemma same_child p q a b r v :
 p++q=a++b ->
 ok (p++q) -> once (p++q) -> normal kids (p++q) ->
 gap_end p q -> gap_end a b ->
 In v p -> In v a -> In v (kids r) ->
 (In r q <-> In r b) ->
 (In v q <-> In v b) /\ run empty p v=run empty a v.
Proof.
 intros D L O R E T I J K H.
 pose proof (next_lift p q r v L O R E K I) as U.
 destruct (pending_status p q v O I) as [X Y].
 rewrite D in L,O,R,U,X,Y.
 pose proof (next_lift a b r v L O R T K J) as V.
 destruct (pending_status a b v O J) as [G F].
 rewrite H in U. split;[tauto|].
 destruct (in_dec Nat.eq_dec v q);[rewrite (proj1 (X i)),(proj1 (G ltac:(tauto)))|rewrite Y,F];tauto.
Qed.

Theorem same_below p q a b r :
 p++q=a++b ->
 ok (p++q) -> once (p++q) -> normal kids (p++q) ->
 gap_end p q -> gap_end a b -> In r p -> In r a ->
 (In r q <-> In r b) ->
 forall v, needs kids r v ->
 (In v q <-> In v b) /\ run empty p v=run empty a v.
Proof.
 intros D L O R E T I J H v K.
 assert (M:ok (a++b)) by now rewrite <- D.
 assert (G:In v q <-> In v b).
 { revert I J H. induction K as [|w c v C F IH];intros I J H;auto.
   assert (A:needs kids w c) by (eapply needs_kid;eauto using needs_here).
   pose proof (touched p q L I A) as P. pose proof (touched a b M J A) as Q.
   exact (IH P Q (proj1 (same_child p q a b w c D L O R E T P Q C H))). }
 split;auto. destruct (pending_status p q v O (touched p q L I K)) as [U V].
 rewrite D in O,U,V.
 destruct (pending_status a b v O (touched a b M J K)) as [X Y].
 destruct (in_dec Nat.eq_dec v q);[rewrite (proj1 (U i)),(proj1 (X ltac:(tauto)))|rewrite V,Y];tauto.
Qed.

(* A placement followed by lifts alone. No parent requiring this new
   penny can have appeared before the next cut. *)
Lemma no_new b g u :
 puts b g=[] -> In u g -> b u=true.
Proof.
 revert b. induction g as [|v g IH];intros b H I;[contradiction|].
 simpl in H. destruct (b v) eqn:B;[|discriminate].
 destruct (Nat.eq_dec u v) as [->|N];auto.
 destruct I as [I|I];[congruence|].
 specialize (IH _ H I). unfold toggle in IH. now rewrite (proj2 (Nat.eqb_neq u v) N) in IH.
Qed.

Lemma required_later p g b w h :
 ok ((p++w::g)++b) -> once ((p++w::g)++b) ->
 run empty p w=false -> puts (toggle w (run empty p)) g=[] ->
 In w (kids h) -> h<>w -> In h ((p++w::g)++b) ->
 In h b.
Proof.
 intros L O Z P J N I.
 assert (V:~In w p).
 { intro X. apply occ_In in X. specialize (O w);rewrite !split_count in O.
   cbn [occ] in O;rewrite Nat.eqb_refl in O;cbn [one] in O.
   assert (W:occ p w=1) by lia. rewrite run_parity,W in Z;discriminate. }
 apply legal_app in L as [L _]. apply legal_app in L as [L _].
 assert (A:~In h p).
 { intro X;pose proof (kid_held n kids room _ p h w L X J V);discriminate. }
 apply in_app_or in I. destruct I as [I|I];auto.
 apply in_app_or in I;destruct I as [I|[I|I]];try congruence;try contradiction.
 pose proof (no_new _ _ _ P I) as Y. unfold toggle in Y.
 rewrite (proj2 (Nat.eqb_neq h w) N) in Y.
 exfalso. apply A. apply (run_changed p empty h);rewrite Y;discriminate.
Qed.

Theorem root_still_down p g b w :
 ok ((p++w::g)++b) -> once ((p++w::g)++b) ->
 run empty p w=false -> puts (toggle w (run empty p)) g=[] ->
 (run empty ((p++w::g)++b) w=true \/
  exists h, In w (kids h) /\ h<>w /\ In h ((p++w::g)++b)) ->
 run empty (p++w::g) w=true.
Proof.
 intros L O Z P H.
 assert (I:In w (p++w::g)) by (apply in_or_app;right;now left).
 destruct (pending_status _ _ _ O I) as [A B].
 destruct (in_dec Nat.eq_dec w b) as [V|V];[apply (proj1 (A V))|].
 destruct H as [H|(h&J&N&T)];[now rewrite B|].
 pose proof (required_later p g b L O Z P J N T) as U.
 apply legal_app in L as [_ L]. exact (kid_held n kids room _ b h w L U J V).
Qed.

(* Compute the board on all descendants from its state before w was
   placed, and the final board. No shape or ordering of lifts assumed. *)
Theorem subtree_after p g b w r v :
 ok ((p++w::g)++b) -> once ((p++w::g)++b) ->
 normal kids ((p++w::g)++b) ->
 run empty p w=false -> gap_end (p++w::g) b -> run empty (p++w::g) w=true ->
 In r (kids w) -> needs kids r v ->
 run empty (p++w::g) v =
   if run empty ((p++w::g)++b) w then run empty ((p++w::g)++b) v
   else run empty p v.
Proof.
 intros L O R Z E W K T.
 assert (I:In w (p++w::g)) by (apply in_or_app;right;now left).
 destruct (pending_status _ _ _ O I) as [U V].
 destruct (run empty ((p++w::g)++b) w) eqn:H.
 - assert (X:~In w b) by (intro X;destruct (U X);congruence).
   exact (proj2 (done_below _ _ L O R E I X (needs_kid kids w r v K T))).
 - assert (X:In w b) by (destruct (in_dec Nat.eq_dec w b) as [D0|D0];auto;specialize (V D0);congruence).
   assert (D:p++w::(g++b)=(p++w::g)++b) by now rewrite <- app_assoc.
   rewrite <-D in L,O,R.
   assert (Y:gap_end p (w::(g++b))) by exact Z.
   assert (J:In r p).
   { apply legal_app in L as [_ [[_ [C _]] _]].
     apply (run_changed p empty r). rewrite (C r K);discriminate. }
   assert (A:In r (p++w::g)) by (apply in_or_app;auto).
   pose proof (same_child _ _ _ _ w r D L O R Y E J A K ltac:(simpl;tauto)) as [B _].
   symmetry. exact (proj2 (same_below _ _ _ _ D L O R Y E J A B T)).
Qed.

(* A list counts exactly its own sites. For a binary tree use the
   duplicate-free enumerations of the left and right subtrees. *)
Definition tally (b:board) (sites:list nat) := length (filter b sites).
Definition record_at (b final:board) sites := Load (tally b sites) (tally final sites).

Lemma on_sites f g xs :
 (forall v, In v xs -> f v=g v) -> tally f xs=tally g xs.
Proof.
 intros E. unfold tally. f_equal. induction xs as [|a xs IH];auto.
 simpl. rewrite (E a ltac:(now left)),IH;auto.
 intros v I;apply E;now right.
Qed.

Theorem handoff p g b w left right :
 ok ((p++w::g)++b) -> once ((p++w::g)++b) ->
 normal kids ((p++w::g)++b) ->
 run empty p w=false -> puts (toggle w (run empty p)) g=[] ->
 gap_end (p++w::g) b ->
 (run empty ((p++w::g)++b) w=true \/
  exists h, In w (kids h) /\ h<>w /\ In h ((p++w::g)++b)) ->
 (forall v, In v (left++right) -> exists r, In r (kids w) /\ needs kids r v) ->
 let final:=run empty ((p++w::g)++b) in
 let x:=record_at (run empty p) final left in
 let y:=record_at (run empty p) final right in
 tally (toggle w (run empty p)) (w::left++right)=top x y /\
 record_at (run empty (p++w::g)) final (w::left++right)=after (final w) x y.
Proof.
 intros L O R Z P E H J final x y.
 pose proof (root_still_down p g b L O Z P H) as W.
 assert (A:forall v,In v (left++right) -> In v p).
 { intros v I. destruct (J v I) as (r&K&T).
   rewrite <- app_assoc in L. apply legal_app in L as [U [[_ [C _]] _]].
   assert (D:In r p) by (apply (run_changed p empty r);rewrite (C r K);discriminate).
   eapply closure;[exact U| |exact D|exact T]. discriminate. }
 assert (U:tally (toggle w (run empty p)) (left++right)=tally (run empty p) (left++right)).
 { apply on_sites. intros v I. unfold toggle. destruct (Nat.eqb_spec v w) as [->|];auto.
   specialize (A w I). apply occ_In in A. specialize (O w).
   rewrite !split_count in O;cbn [occ] in O;rewrite Nat.eqb_refl in O;cbn [one] in O.
   assert (G:occ p w=1) by lia. rewrite run_parity,G in Z;discriminate. }
 assert (F:tally (run empty (p++w::g)) (left++right)=
          tally (if final w then final else run empty p) (left++right)).
 { apply on_sites. intros v I. destruct (J v I) as (r&K&T).
   rewrite (@subtree_after p g b w r v L O R Z E W K T).
   unfold final. now destruct (run empty ((p++w::g)++b) w). }
 unfold x,y,record_at,top,after,tally in *. cbn [held kept filter].
 assert (D:toggle w (run empty p) w=true) by (unfold toggle;rewrite Nat.eqb_refl,Z;reflexivity).
 rewrite D,W. cbn [length]. rewrite U,F. destruct (final w);cbn [length];rewrite !filter_app,!app_length;split;reflexivity.
Qed.
End Cut.
Lemma single_parent size v x y :
 In v (heap_kids size x) -> In v (heap_kids size y) -> x=y.
Proof.
 unfold heap_kids. destruct (_ <? size), (_ <? size);simpl;intuition lia.
Qed.

(* On a completed visit, every nonroot node has a parent that was
   touched. Thus no extra availability promise is needed. *)
Theorem heap_handoff h room p g b w left right :
 let size:=tree_size h in
 let kids:=heap_kids size in
 let moves:=(p++w::g)++b in
 let final:=run empty moves in
 let x:=record_at (run empty p) final left in
 let y:=record_at (run empty p) final right in
 legal size kids room empty moves -> once moves -> normal kids moves ->
 run empty p w=false -> puts (toggle w (run empty p)) g=[] ->
 gap_end (p++w::g) b -> final 0=true ->
 (forall v, In v (left++right) -> exists r, In r (kids w) /\ needs kids r v) ->
 tally (toggle w (run empty p)) (w::left++right)=Finish.top x y /\
 record_at (run empty (p++w::g)) final (w::left++right)=after (final w) x y.
Proof.
 intros size kids moves final x y L O R Z P E A T.
 eapply (@handoff size room kids (single_parent size) p g b w left right);
   [exact L|exact O|exact R|exact Z|exact P|exact E| |exact T].
 destruct (Nat.eq_dec w 0) as [->|N];[now left|right].
 assert (I:In 0 moves) by (apply (run_changed moves empty 0);unfold final in A;rewrite A;discriminate).
 assert (W:w<size).
 { unfold moves in L. apply legal_app in L as [L _]. apply legal_app in L as [_ [[B _] _]];exact B. }
 assert (Q:size=2*(2^h-1)+1) by apply tree_size_odd.
 assert (B:forall v,v<size -> In v moves).
 { intros v V. eapply closure;[exact L| |exact I|];[discriminate|].
   unfold kids. rewrite Q in V |- *. now apply heap_all_needed. }
 exists ((w-1)/2). split.
 - unfold kids, heap_kids. destruct (_ <? size) eqn:F.
   + cbn [In]. pose proof (Nat.div_mod (w-1) 2 ltac:(lia)).
     pose proof (Nat.mod_upper_bound (w-1) 2 ltac:(lia)). lia.
   + apply Nat.ltb_ge in F. pose proof (Nat.div_mod (w-1) 2 ltac:(lia)). lia.
 - pose proof (Nat.div_mod (w-1) 2 ltac:(lia)). split;[lia|apply B;lia].
Qed.

Print Assumptions next_lift.
Print Assumptions done_below.
Print Assumptions same_below.
Print Assumptions root_still_down.
Print Assumptions subtree_after.
Print Assumptions handoff.
Print Assumptions heap_handoff.
