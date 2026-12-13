(** Round trips on complete binary trees. Vertices are numbered from 1.
    The outside sign is copied at the cut. Both plays count wipes only. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll.
Import ListNotations LastPenny.
Local Arguments Nat.mul : simpl never.

Definition tour h w z :=
  exists D, In 1 D /\ play h (h+2) [] D w /\ play h (h+2) D [] z.
Definition trip h w := tour h w 1.

Lemma empty_tidy h : tidy h [].
Proof. split; [constructor|intros x []]. Qed.

(** Rebuild the whole right subtree stack with the missing left root's
    spare slot. This is the part of the proof for which direction matters. *)
Lemma right_stack h k m :
  4 <= k <= 5 -> h=k+S m -> h<=133 ->
  tidy h (spineB m 3 []) /\ length (spineB m 3 []) = S m /\
  chain_ok h m 3 (spineB m 3 []) /\
  exists t, treach h (h+2) [] (spineB m 3 []) t.
Proof.
  intros K E H.
  assert (L:at_level h (S (k+m)) 1) by (replace (S (k+m)) with h by lia;apply root_level).
  destruct (frame_step h (k+m) 1 [] L (empty_tidy h) ltac:(intros x []))
    as (_&A&_).
  change (at_level h (k+m) 3) in A.
  destruct (spine_board h k m 3 [] A (empty_tidy h) ltac:(intros x []))
    as (T&N&C).
  cbn [length] in N. split;[exact T|]. split;[lia|]. split;[exact C|].
  eexists. eapply (spine_down h k 3 big_T _ (small_levels h k ltac:(lia))).
  - intros i I. replace (i+3+1) with (i+4) by lia. destruct (Nat.eq_dec i 4) as [->|other].
    + eapply clean_more;[apply (small_levels h 4);lia|lia|vm_compute;lia].
    + apply (tall_levels h 128);lia.
  - exact A.
  - apply empty_tidy.
  - intros x [].
  - simpl;lia.
Qed.

Lemma remove_left h room m (front:list nat) :
  ~In 2 front ->
  play h room (front++spineB (S m) 1 []) (front++spineB m 3 []) 1.
Proof.
  intro fresh. change (play h room (front++spineB m 3 [2]) (front++spineB m 3 []) 1).
  rewrite (spine_append m 3 [2]).
  eapply target; [|apply discard with (v:=2); rewrite !in_app_iff; simpl;auto].
  intro x; rewrite in_del, !in_app_iff.
  assert (In x (spineB m 3 []) -> x<>2).
  { intro I; destruct (spineB_new m 3 [] x I) as [[]|G];lia. }
  cbn [In]; intuition congruence.
Qed.

Lemma free_leg h w p n B z :
  0<n<2^p -> chain_ok h n 1 B -> tidy h B -> length B+p<=h+2 ->
  play h (h+2) [] B w -> play h (h+2) B [] z -> tour h w z.
Proof.
  intros N C T M A Z.
  destruct (climb_free h p n 1 B (h+2) ltac:(lia) C T M) as [t P].
  exists (stops p n 1++B). split.
  - apply in_or_app; left; apply stops_root;auto.
  - split.
    + rewrite <- (Nat.add_0_r w). eapply join;[exact A|eapply free;exact P].
    + replace z with (0+z) by lia.
      eapply join;[eapply free;apply (treach_back h _ _ _ t P T);lia|exact Z].
Qed.

Lemma back_stack h k m :
  4<=k<=5 -> h=k+S m -> h<=133 ->
  play h (h+2) (spineB (S m) 1 []) [] 1.
Proof.
  intros K E H.
  destruct (right_stack h k m K E H) as (_&_&_&t&R).
  exact (join h _ _ _ _ _ _ (remove_left h (h+2) m [] ltac:(intros []))
    (free h _ _ _ _ (treach_back h _ _ _ _ R (empty_tidy h) ltac:(simpl;lia)))).
Qed.

Theorem low_trip h : 5<=h<=35 -> trip h (1+(h-6)).
Proof.
  intro H. set (m:=h-5). assert (E:h=4+S m) by (unfold m;lia).
  assert (L:at_level h (4+S m) 1) by (rewrite <-E;apply root_level).
  destruct (spine_board h 4 (S m) 1 [] L (empty_tidy h) ltac:(intros x [])) as (T&N&C).
  eapply (free_leg h _ 5 (S m) _ 1 ltac:(change (0<S m<32);lia) C T).
  - cbn [length] in N; lia.
  - replace (h-6) with (S m-2) by lia.
    apply (spine_marked h (S m) 1 [] (h+2) ltac:(lia) L (empty_tidy h) ltac:(intros x []));simpl;lia.
  - apply (back_stack h 4 m);lia.
Qed.

(** Clean left four for free, right four at one mark, place
    the parent and erase the two roots. The subplays use 7 and 6. *)
Definition five_word : list nat := [
  32;33;16;32;33;34;35;17;8;17;34;35;36;37;18;36;37;38;39;19;
  9;38;4;9;38;19;32;38;36;39;37;18;34;36;35;37;17;8;17;33;
  16;32;33;34;35;40;41;20;40;41;42;43;21;10;21;40;42;41;20;40;
  41;43;44;45;22;44;45;46;47;23;46;11;47;5;2;5;47;11;46;23;
  47;46;45;44;22;45;44;43;41;40;20;41;42;40;21;10;21;43;42;41;
  40;20;41;40;35;34;33;32;16;33;32;17;8;17;37;35;36;34;18;37;
  36;33;32;16;39;33;38;32;19;38;9;4;38;9;19;39;38;37;36;18;
  37;36;35;34;33;32;16;32;17;8;17;35;34;32;16;33;32;48;49;24;
  48;50;51;25;12;25;48;24;48;49;50;51;52;53;26;52;53;54;55;27;
  13;54;6;13;54;27;48;54;49;55;24;48;49;52;53;26;50;52;51;53;
  25;12;25;48;49;24;48;49;50;51;56;57;28;56;57;58;59;29;14;29;
  56;58;57;28;56;57;59;60;61;30;60;61;62;63;31;62;15;63;7;15;
  3;6;15;7;63;15;62;31;63;62;61;60;30;61;60;59;57;56;28;57;
  58;56;29;14;29;59;58;57;56;28;57;56;1;2;3].

Lemma foot_five h : clean_with h 5 7 3.
Proof.
  assert (trace:CountedPlays.replay (tpreds 5) 7 [] five_word=Some (3,[1]))
    by (vm_compute;reflexivity).
  destruct (CountedPlays.replay_sound _ _ _ _ _ _ trace) as (ms&P&_).
  intros v L room C good clear space X nd eq.
  destruct (Graft.replay h 5 v L C clear _ _ _ _ _ P ltac:(intros x []) X nd eq)
    as (ns&Q&run&endQ).
  assert (0<v) by (destruct L as (i&total&lo&hi);pose proof(Nat.pow_nonzero 2 i ltac:(lia));lia).
  exists ns,Q,3;split;[eapply Crown.more_room;eassumption|]. split;[lia|].
  unfold Graft.board in endQ;cbn [map app] in endQ;rewrite Graft.addr_root in endQ by lia;exact endQ.
Qed.

Lemma five_stack h m c C room :
  5+m<=133 -> at_level h (5+m) c -> tidy h C -> clear_of (5+m) c C ->
  length C+(5+m+2)<=room -> play h room C (spineB m c C) (3+(m-1)).
Proof.
  revert c C room. induction m; intros c C room range level good apart space.
  - rewrite Nat.add_0_r in *;cbn [spineB];eapply foot_five;eauto.
  - replace (5+S m) with (S (5+m)) in level,apart by lia.
    destruct (frame_step h (5+m) c C level good apart) as (A&B&inner&fresh&clr&tid&off).
    assert (step: play h room C (2*c::C) (if m=?0 then 0 else 1)).
    { destruct (m=?0) eqn:Z.
      - apply Nat.eqb_eq in Z. eapply free. apply (small_levels h (5+m) ltac:(lia) _ A);auto;lia.
      - apply Nat.eqb_neq in Z. eapply clean_through_132;eauto;lia. }
    cbn [spineB]. eapply relax.
    + eapply join;[exact step|apply IHm;auto;simpl;lia].
    + destruct m; simpl;lia.
Qed.

Theorem five_trip h : 6<=h<=68 -> trip h (h-3).
Proof.
  intro H. set (m:=h-6). assert (E:h=5+S m) by (unfold m;lia).
  assert (L:at_level h (5+S m) 1) by (rewrite <-E;apply root_level).
  destruct (spine_board h 5 (S m) 1 [] L (empty_tidy h) ltac:(intros x [])) as (T&N&C).
  eapply (free_leg h _ 6 (S m) _ 1 ltac:(change (0<S m<64);lia) C T).
  - cbn [length] in N; lia.
  - replace (h-3) with (3+(S m-1)) by lia.
    apply (five_stack h (S m) 1 [] (h+2) ltac:(lia) L (empty_tidy h) ltac:(intros x []));simpl;lia.
  - apply (back_stack h 5 m);lia.
Qed.

(** Expose the intermediate board from LastPenny.reach_39, before
    its last free climb, so we can prescribe a different return. *)
Lemma post24 h m c B room :
  31<m<=39 -> chain_ok h m c B -> tidy h B -> length B+5<=room ->
  let y:=rspine (m-24) c in
  play h room B (y::B) 1 /\ tidy h (y::B) /\ chain_ok h (m-24) c (y::B).
Proof.
  intros M K good space. set (a:=m-24). set (z:=rspine (a+8) c). set (y:=rspine a c).
  assert (K1:chain_ok h ((a+8)+16) c B) by (replace (a+8+16) with m by (unfold a;lia);auto).
  pose proof (chain_ok_lower h 16 (a+8) c B K1) as bottom. fold z in bottom.
  pose proof (chain_ok_upper h 16 (a+8) c B K1) as middle. fold z in middle.
  pose proof (chain_ok_lower h 8 a c (z::B) middle) as eight. fold y in eight.
  assert (K2:chain_ok h (a+24) c B) by (replace (a+24) with m by (unfold a;lia);auto).
  pose proof (chain_ok_upper h 24 a c B K2) as top. fold y in top.
  destruct (chain_ok_top h 16 z B ltac:(lia) bottom) as [bareZ innerZ].
  destruct (chain_ok_top h 8 y (z::B) ltac:(lia) eight) as [bareY innerY].
  assert (gz:tidy h (z::B)) by (apply tidy_cons;auto;apply (stored_inner h z innerZ)).
  assert (gy:tidy h (y::B)).
  { apply tidy_cons; [auto|intro I;apply bareY;right;auto|apply (stored_inner h y innerY)]. }
  pose proof (bennett_chain h 4 16 ltac:(simpl;lia) room z B bottom good space) as P.
  pose proof (bennett_chain h 3 8 ltac:(simpl;lia) room y (z::B) eight gz ltac:(simpl;lia)) as Q.
  assert (E:sameb (del z (y::z::B)) (y::B)).
  { intro x. rewrite in_del. cbn [In].
    assert (z<>y) by (intro H;apply bareY;left;auto).
    assert (In x B -> x<>z) by congruence. intuition congruence. }
  pose proof (discard h room (y::z::B) z ltac:(simpl;auto)) as mark.
  pose proof (target h _ _ _ _ _ E mark) as drop.
  split; [|split; assumption].
  change 1 with (0+0+1). eapply join; [|exact drop].
  eapply join; eapply free; eassumption.
Qed.

Theorem middle_trip h : 36<=h<=43 -> trip h (h-4).
Proof.
  intro H. set (m:=h-5). assert (E:h=4+S m) by (unfold m;lia).
  assert (L:at_level h (4+S m) 1) by (rewrite <-E;apply root_level).
  destruct (spine_board h 4 (S m) 1 [] L (empty_tidy h) ltac:(intros x [])) as (T&N&C).
  cbn [length] in N.
  destruct (post24 h (S m) 1 _ (h+2) ltac:(lia) C T ltac:(lia)) as (P&G&K).
  eapply (free_leg h _ 4 (S m-24) _ 1 ltac:(change (0<S m-24<16);lia) K G).
  - cbn [length];lia.
  - replace (h-4) with ((1+(S m-2))+1) by lia.
    eapply join; [|exact P].
    apply (spine_marked h (S m) 1 [] (h+2) ltac:(lia) L (empty_tidy h) ltac:(intros x []));simpl;lia.
  - destruct (right_stack h 4 m ltac:(lia) E ltac:(lia)) as (U&V&A&t&R).
    set (y:=rspine (S m-24) 1).
    assert (Y:y=rspine (m-24) 3).
    { unfold y. replace (S m-24) with (S (m-24)) by lia. reflexivity. }
    assert (B:chain_ok h 24 y (spineB m 3 [])).
    { rewrite Y. apply chain_ok_lower. replace (m-24+24) with m by lia. exact A. }
    pose proof (bennett_chain h 5 24 ltac:(simpl;lia) (h+2) y _ B U ltac:(lia)) as Q.
    assert (notleft:~In 2 [y]).
    { cbn [In]. rewrite Y. pose proof (rspine_le (m-24) 3). lia. }
    exact (join h _ _ _ _ _ _ (remove_left h (h+2) m [y] notleft)
      (free h _ _ _ _ (treach_back h _ _ _ _ (treach_trans h _ _ _ _ _ _ R Q)
       (empty_tidy h) ltac:(simpl;lia)))).
Qed.

(** The same cut board really occurs in the two witnesses. *)
Definition paid_trip h w z :=
  exists D up down, In 1 D /\
  gplay (tpreds h) (h+2) [] up w D /\ gplay (tpreds h) (h+2) D down z [].

Theorem realize h b r : tour h b r -> exists w z, paid_trip h w z /\ w<=b /\ z<=r.
Proof.
  intros (D&root&out&back).
  destruct (out [] (NoDup_nil _) (sameb_refl _)) as (u&C&w&U&W&E).
  destruct (back C (gplay_nodup _ _ _ _ _ _ U (NoDup_nil _)) E) as (d&A&z&V&Z&F).
  assert (A=[]).
  { destruct A as [|x xs];auto. exfalso. apply (proj1 (F x)). left;auto. }
  subst A. exists w,z. split;[exists C,u,d;split;[apply E;auto|auto]|auto].
Qed.

Lemma outgoing h ms w C :
  5<=h -> gplay (tpreds h) (h+2) [] ms w C -> In 1 C -> 1+(h-6)<=w.
Proof.
  intros H U I. destruct (Nat.eq_dec h 5) as [->|N].
  - destruct w;[exfalso;exact (TriangleFive.tree_five_needs_a_mark ms C U I)|lia].
  - pose proof (LastPennyFloor.all_height_last_penny_floor h ltac:(lia) ms w C U I);lia.
Qed.

Theorem both_floors h w z : 5<=h -> paid_trip h w z -> 1+(h-6)<=w /\ 1<=z.
Proof.
  intros H (C&u&d&root&U&V).
  split;[eapply outgoing;eauto|].
  destruct z;[|lia].
  pose proof (TwoGuards.tidy_run _ _ _ _ _ _ U (empty_tidy h)) as T.
  pose proof (gplay_within _ _ _ _ _ _ U ltac:(simpl;lia)) as space.
  destruct (gplay_back h _ _ _ _ _ V eq_refl T space [] (NoDup_nil _) (sameb_refl _))
    as (ms&A&P&_&E).
  pose proof (outgoing h ms 0 A H P (proj2 (E 1) root)). lia.
Qed.

Theorem low_exact h : 5<=h<=35 -> paid_trip h (1+(h-6)) 1.
Proof.
  intro H. destruct (realize h _ 1 (low_trip h H)) as (w&z&T&W&Z).
  destruct (both_floors h w z ltac:(lia) T).
  replace (1+(h-6)) with w by lia. replace 1 with z by lia. auto.
Qed.

(** With a height-six foot the upper bound uses two wipes on return.
    First lift the topmost side root, then the foot. *)
Lemma sides h m c C room :
  6+m<=133 -> at_level h (6+m) c -> tidy h C -> clear_of (6+m) c C ->
  length C+(6+m+3)<=room ->
  exists foot D t, spineB m c C=foot::D /\ treach h room C D t.
Proof.
  revert c C room. induction m; intros c C room range L good apart space.
  - exists c,C,0. split;[reflexivity|apply treach_refl].
  - replace (6+S m) with (S (6+m)) in L,apart by lia.
    destruct (frame_step h (6+m) c C L good apart) as (A&B&inner&fresh&clr&tid&off).
    destruct (IHm _ _ room ltac:(lia) B tid off ltac:(simpl;lia)) as (v&D&t&E&P).
    exists v,D,(big_T (6+m)+t). split;[exact E|].
    eapply treach_trans;[|exact P].
    apply (tall_levels h 128 ltac:(lia) (6+m) ltac:(lia) _ A);auto;lia.
Qed.

Lemma remove_foot h room v D :
  tidy h (v::D) -> play h room (v::D) D 1.
Proof.
  intros [N _]. inversion N;subst.
  eapply target; [|apply discard with (v:=v);simpl;auto].
  intro x; rewrite in_del;cbn [In];intuition congruence.
Qed.

Theorem six_tour h : 7<=h<=133 -> tour h (h-3) 2.
Proof.
  intro H. set (m:=h-7). assert (E:h=6+S m) by (unfold m;lia).
  assert (L:at_level h (6+S m) 1) by (rewrite <-E;apply root_level).
  destruct (spine_board h 6 (S m) 1 [] L (empty_tidy h) ltac:(intros x [])) as (T&N&C).
  eapply (free_leg h _ 7 (S m) _ 2 ltac:(change (0<S m<128);lia) C T).
  - cbn [length] in N; lia.
  - replace (h-3) with (3+S m) by lia.
    apply (Crown.six_spine h (S m) 1 [] (h+2) ltac:(lia) L (empty_tidy h) ltac:(intros x []));simpl;lia.
  - replace (6+S m) with (S (6+m)) in L by lia.
    destruct (frame_step h (6+m) 1 [] L (empty_tidy h) ltac:(intros x [])) as (_&A&_).
    change (at_level h (6+m) 3) in A.
    destruct (sides h m 3 [] (h+2) ltac:(lia) A (empty_tidy h) ltac:(intros x []) ltac:(simpl;lia))
      as (v&D&t&F&P).
    destruct (spine_board h 6 m 3 [] A (empty_tidy h) ltac:(intros x [])) as [G _].
    eapply join with (m:=1) (n:=1) (D:=spineB m 3 []).
    + exact (remove_left h (h+2) m [] ltac:(intros [])).
    + rewrite F in G|-*.
      exact (join h _ _ _ _ _ _ (remove_foot h _ _ _ G)
        (free h _ _ _ _ (treach_back h _ _ _ _ P (empty_tidy h) ltac:(simpl;lia)))).
Qed.

(** Turn the constructions into a bound directly on moves in the tree.
    The cut is at a board holding 1. It need not be a clean finish. *)
Theorem return_bounds h :
  5<=h<=133 ->
  exists w z, paid_trip h w z /\ 1<=z /\
    (h<=35 -> w=1+(h-6) /\ z=1) /\
    (36<=h<=43 -> w<=h-4 /\ z=1) /\
    (44<=h<=68 -> w<=h-3 /\ z=1) /\
    (69<=h -> w<=h-3 /\ z<=2).
Proof.
  intros H. destruct (le_dec h 35).
  - exists (1+(h-6)),1. split;[apply low_exact;lia|lia].
  - destruct (le_dec h 43).
    + destruct (realize h _ 1 (middle_trip h ltac:(lia))) as (w&z&P&W&Z).
      pose proof (both_floors h w z ltac:(lia) P).
      exists w,z;split;[exact P|lia].
    + destruct (le_dec h 68).
      * destruct (realize h _ 1 (five_trip h ltac:(lia))) as (w&z&P&W&Z).
        pose proof (both_floors h w z ltac:(lia) P).
        exists w,z;split;[exact P|lia].
      * destruct (realize h _ 2 (six_tour h ltac:(lia))) as (w&z&P&W&Z).
        pose proof (both_floors h w z ltac:(lia) P).
        exists w,z;split;[exact P|lia].
Qed.

Print Assumptions low_exact.
Print Assumptions both_floors.
Print Assumptions middle_trip.
Print Assumptions five_trip.
Print Assumptions six_tour.
Print Assumptions return_bounds.
