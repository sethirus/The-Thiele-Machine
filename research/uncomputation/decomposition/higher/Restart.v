(** After a child has emptied, one last mark cannot buy the whole
    climb again from a bare strip. *)
From Coq Require Import List Lia Arith Bool.
Require Import ch22_toll Cut Track Mixed Release Retained Stranded BackCut ForwardCut TallLimit Anchor Signals.
Import ListNotations RelativeBranch LastPennyFloor ReservedBranch ConfinedPlay TwoGuards.

Lemma relight h n C ms w B :
 5<=h -> 69<=S h+n -> both C=false ->
 gplay (tpreds (S h)) (S h+2) C ms w B -> length B<S h+2 ->
 (forall b,In (root b) B) -> w<=1 ->
 forall r D v, moves (S h) (1::B) (repeat false n) r D v ->
 w+r<=1 -> top (held D) v=true -> back (S h) D v -> False.
Proof.
 intros T total off G space roots cost r D v M budget goal home.
 destruct (last_branch_play _ _ _ _ _ _ G off roots) as
   (b&pre&s&F&tail&t&ns&z&Q&E&sum&A&P&empty&kept&sub&less&hit).
 replace (S h+2-1) with (h+2) in sub by lia.
 pose proof (single_budget b tail);rewrite (count_all _ _ _ _ _ _ P) in H.
 pose proof (no_free_root_above_five h T _ _ _ sub hit).
 assert (zero:r=0) by lia;subst r.
 destruct (extract _ _ _ _ _ _ b 1 P (reserve_if _ _ _ _ _ kept (opposite_reserves b)))
   as (xs&k&Y&play&bound&img).
 rewrite (filtered_empty _ _ empty) in play;cbn [map nodup] in play.
 replace (S h+2-1) with (h+2) in play by lia.
 assert (I:linked b (1::B) Y).
 { unfold linked;cbn [filter];rewrite root_off;exact img. }
 pose proof (gplay_nodup _ _ _ _ _ _ play (NoDup_nil _)) as nd.
 assert (L:held Y=true) by (apply memb_spec;exact (image_root _ _ _ img (roots b))).
 assert (slot:length Y+1<=h+2).
 { pose proof (width b (1::B) Y [] I nd (no_escape _ _ _ _ _ _ T M eq_refl goal home)).
   change (length Y+1+1<=S (length B)+0) in H1;lia. }
 destruct (outward h b _ _ _ _ _ T M ltac:(lia) goal home ltac:(intros;lia) Y nd I)
   as (X&a&N&J&path&save&status).
 assert (test:attempt h (S n) (1+(h-6))).
 { exists xs,k,Y;split;auto;split;[lia|split;[apply memb_spec;auto|]].
   eapply (stem_move h Y (false::repeat false n) (true::repeat false n)).
   - rewrite L;constructor.
   - cbn [load];rewrite empty_load;lia.
   - eapply (free_finish h Y _ a X (nest D v));[exact path|lia|exact goal]. }
 pose proof (last_position _ _ T test);lia.
Qed.

Lemma before_relight h n C A ms w : 5<=h -> 69<=S h+n -> both C=false ->
 gplay (tpreds (S h)) (S h+2) C ms w A -> held A=false ->
 forall u k D v, moves (S h) A u k D v -> u=repeat false n ->
 w+k<=1 -> top (held D) v=true -> back (S h) D v -> False.
Proof.
 intros T total off G absent u k D v M. revert ms w G absent.
 induction M as [A u|A u m B a r D v H size tail IH|
  A u t r D v tick size tail IH|A u t r D v tick size tail IH];
   intros ms w G absent E price goal home;subst u.
 - rewrite absent in goal. rewrite (proj1 (unlit _ (empty_load n))) in goal;discriminate.
 - assert (P:gplay (tpreds (S h)) (S h+2) A [m] (a+0) B) by (econstructor;[exact H|constructor]).
   destruct (held B) eqn:hit.
   + apply memb_spec in hit. apply memb_false in absent.
     inversion H as [X y J empty ready space| |];subst.
     * destruct hit as [eq|z];[subst y|tauto].
       eapply relight;[exact T|exact total|exact off|exact G|auto|exact (has_roots _ _ ready)|lia|exact tail|lia|auto|auto].
     * apply in_del in hit;tauto.
     * apply in_del in hit;tauto.
   + eapply IH;[exact (gplay_join _ _ _ _ _ _ _ _ _ G P)|auto|auto|lia|auto|auto].
 - rewrite absent in tick. exact (proj2 (unlit _ (empty_load n)) _ tick).
 - assert (load (repeat false n)>0).
   { remember (repeat false n) as xs;clear - tick;induction tick;cbn;[lia|destruct x;lia]. }
   rewrite empty_load in H;lia.
Qed.
Lemma stays_lit h n C A ms w : 5<=h -> 69<=S h+n -> both C=false ->
 gplay (tpreds (S h)) (S h+2) C ms w A ->
 forall u k D v, moves (S h) A u k D v -> length u=n ->
 w+k<=1 -> top (held D) v=true -> back (S h) D v -> lit A u.
Proof.
 intros T total off G u k D v M len price goal home.
 destruct (held A) eqn:U;[left;auto|].
 destruct (Nat.eq_dec (load u) 0) as [Z|];[|right;lia].
 exfalso;eapply before_relight;[exact T|exact total|exact off|exact G|auto|exact M| |lia|auto|auto].
 subst n;clear - Z;induction u as [|[|] xs IH];cbn in *;[auto|lia|f_equal;auto].
Qed.
Print Assumptions stays_lit.
