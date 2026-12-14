(** After the last placement of the parent, the two children must be
    cleared with that slot out of circulation. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll TreeHome TreePrices Cut.
Import ListNotations LastPennyFloor RelativeBranch ReservedBranch ConfinedPlay TwoGuards.

Definition fixed C := memb 1 C.
Lemma holds b C : fixed C=true -> 1<=outside_count (inside b) C.
Proof.
 unfold fixed;intro R. apply memb_spec in R.
 assert (E:In 1 (filter (fun v=>negb (inside b v)) C)).
 { apply filter_In;split;auto;rewrite root_off;auto. }
 unfold outside_count;destruct (filter _ C);[contradiction|simpl;lia].
Qed.

Lemma clear_child h pre w C ms u D b :
 5<=h -> gplay (tpreds (S h)) (S h+2) [] pre w C ->
 In (root b) C -> gplay (tpreds (S h)) (S h+2) C ms u D ->
 throughout fixed C ms -> sameb D [1] -> 1<=branch_marks (inside b) ms.
Proof.
 intros T P I R F E.
 destruct (extract _ _ _ _ _ _ b 1 R (reserve_if _ _ _ _ _ F (holds b)))
   as (xs&z&B&path&amount&img).
 replace (S h+2-1) with (h+2) in path by lia.
 change (gplay (tpreds h) (h+2) (subboard b C) xs z B) in path.
 assert (B=[]).
 { destruct B as [|x B];auto. exfalso. assert (A:In x (x::B)) by (left;auto).
   apply img in A as (y&Y&_). apply filter_In in Y as [Y J].
   apply E in Y. destruct Y as [<-|[]]. rewrite root_off in J;discriminate. }
 subst B. destruct z;[|lia].
 pose proof (count_split (inside b) C).
 pose proof (holds b C (throughout_start _ _ _ F)).
 pose proof (segment_end_space _ _ _ _ _ _ P (Nat.le_0_l _)).
 pose proof (projected_size b C).
 destruct (gplay_back _ _ _ _ _ _ path eq_refl (projected_tidy _ _ _ _ _ P b)
   ltac:(lia) [] (NoDup_nil _) (sameb_refl _)) as (ys&A&back&_&same).
 pose proof (image_root b C _ (initial_image b C) I) as rootC.
 pose proof (no_free_root_above_five h T _ _ _ back (proj2 (same 1) rootC));lia.
Qed.

Theorem two_to_clean h b : 6<=h -> floor_at h b ->
 forall ms w D,gplay (tpreds h) (h+2) [] ms w D -> sameb D [1] -> b+2<=w.
Proof.
 destruct h as [|h];[lia|]. intros T F ms w D P E.
 assert (fin:fixed D=true) by (apply memb_spec,E;left;auto).
 destruct (last_bad_board _ _ _ _ _ _ P fixed fin) as [bad|cut].
 { pose proof (throughout_start _ _ _ bad);discriminate. }
 destruct cut as (pre&C&a&m&B&z&tail&u&_&sum&Q&off&H&R&live).
 pose proof (throughout_start _ _ _ live) as I. unfold fixed in I,off.
 apply memb_spec in I;apply memb_false in off.
 inversion H as [X j J N ready slot|X j J ready|X j J absent];subst;
   try solve [apply in_del in I;tauto].
 destruct I as [J1|J1];[subst j|contradiction].
 assert (A:gplay (tpreds (S h)) (S h+2) [] (pre++[Place 1]) (a+0) (1::C)).
 { eapply gplay_join;[exact Q|]. eapply gplay_cons with (w:=0) (M:=0);[exact H|constructor]. }
 pose proof (F _ _ _ A (or_introl eq_refl)) as price.
 assert (side:forall x,1<=branch_marks (inside x) tail).
 { intro x;eapply (clear_child h);[lia|exact A|right;exact (has_roots _ _ ready x)|exact R|exact live|exact E]. }
 pose proof (disjoint_spending _ _ (apart true) tail) as cost.
 rewrite (count_all _ _ _ _ _ _ R) in cost.
 specialize (side true) as left. specialize (side false) as right.
 change (branch_marks (inside true) tail+branch_marks (inside false) tail<=u) in cost.
 lia.
Qed.
Print Assumptions two_to_clean.
