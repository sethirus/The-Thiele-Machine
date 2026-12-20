(* The first comparison of mark savings at every height.

   Let t0, t1 and t2 be the least clean times with at most zero, one and
   two marks. Wherever the one-mark time is exact (Splice.exact_time),
   three floors decide the first comparison:
     t0 >= 4N - 1 - 2s     (no marks: every site in one group),
     t1  = 2N - 1 + 2X     (Splice.exact_time),
     t2 >= 2N - 1          (every site placed, every other one lifted).
   So t1 - t2 <= 2X, and t0 - t1 >= 2(N - s - X). Once 3s >= 2a + 1,
   with a = 2^(S h) and N = 2a - 1, we get 2X <= N - s, so the second
   mark saves no more than the first. Once s >= a + 1, one mark already
   reaches the floor and every later saving is zero. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Frontier Splice.
Import ListNotations.

Section Floors.
Variable pred : nat -> list nat.
Variable root room : nat.
Notation play := (gplay pred room).

Lemma all_placed w m v a z b : play [] w m [root] ->
 branch pred root v a -> branch pred root z b ->
 forall x, In x (root::a++b) -> In x (placed w).
Proof.
 intros P L R.
 assert (I:In root (placed w)).
 { destruct (gplay_held _ _ _ _ _ _ _ P (or_introl eq_refl)) as [[]|[I _]];auto. }
 assert (A:forall x y, In x (placed w) -> child pred x y -> In y (placed w)).
 { intros x y X E. destruct (past _ _ _ _ _ _ P x X y E) as [[]|W];auto. }
 destruct L as [_ [H J]]. destruct R as [_ [B U]].
 assert (Y:forall x, In x a -> In x (placed w)) by (apply J;eauto).
 assert (Z:forall x, In x b -> In x (placed w)) by (apply U;eauto).
 intros x [<-|X];[exact I|]. apply in_app_iff in X;destruct X;auto.
Qed.

Lemma enough_placed w m v a z b : play [] w m [root] ->
 branch pred root v a -> branch pred root z b -> NoDup (root::a++b) ->
 length (root::a++b) <= length (nodup Nat.eq_dec (placed w)).
Proof.
 intros P L R D. apply NoDup_incl_length;[exact D|].
 intros x X. apply nodup_In. exact (all_placed w m v a z b P L R x X).
Qed.

(* Every site is placed and every site but the root is lifted. *)
Theorem clean_floor w m v a z b : play [] w m [root] ->
 branch pred root v a -> branch pred root z b -> NoDup (root::a++b) ->
 2*length (root::a++b)-1 <= length w.
Proof.
 intros P L R D.
 pose proof (gplay_counts _ _ _ _ _ _ P (NoDup_nil _)) as C. cbn [length] in C.
 pose proof (enough_placed w m v a z b P L R D) as E.
 pose proof (NoDup_incl_length (NoDup_nodup Nat.eq_dec (placed w))
   (fun x X => proj1 (nodup_In Nat.eq_dec (placed w) x) X)) as F.
 lia.
Qed.

(* With no marks the whole tree is one group, so every site beyond the
   room is placed twice. *)
Theorem unmarked_floor w v a z b : play [] w 0 [root] ->
 branch pred root v a -> branch pred root z b -> NoDup (root::a++b) ->
 4*length (root::a++b)-1-2*room <= length w.
Proof.
 intros P L R D.
 pose proof D as DD. inversion_clear DD as [|? ? N ND]. rewrite in_app_iff in N.
 destruct (disjoint pred root _ _ ND) as (DL&DR&_).
 destruct (single_site pred root room _ _ _ _ P ltac:(lia)) as [F _].
 specialize (F eq_refl).
 set (p:=(root,root::a++b)).
 assert (G:group pred root w p).
 { split;[exact (all_placed w 0 v a z b P L R root (or_introl eq_refl))|].
   split;[exact D|]. cbn [fst snd]. intros x [<-|X];[constructor|].
   apply in_app_iff in X. destruct X as [X|X].
   - exact (left_whole pred root w v a L ltac:(tauto) ltac:(intros;apply F) x X).
   - exact (left_whole pred root w z b R ltac:(tauto) ltac:(intros;apply F) x X). }
 assert (B:NoDup (flat_map body [p])).
 { cbn [flat_map fst snd body]. rewrite app_nil_r. unfold del.
   apply NoDup_filter. exact D. }
 destruct (gap pred room root w 0 [p] P (Forall_cons _ G (Forall_nil _)) B) as [_ K].
 pose proof (enough_placed w 0 v a z b P L R D) as E.
 unfold p in K. unfold deficit in K. cbn [snd length map fold_right] in K. cbn [length] in E |- *. rewrite app_length in *. lia.
Qed.
End Floors.

Section Trees.
Variable h : nat.
Local Notation tree := (tpreds (S h)).
Local Notation a := (2^(S h)).

Lemma left_branch : branch tree 1 2 (nodes h 2).
Proof.
 assert (A:1<2^(S h)) by (apply Nat.pow_gt_1;lia).
 split;[destruct h;left;auto|]. split;[apply kids;auto|].
 apply propagate;[lia|rewrite !Nat.pow_succ_r by lia;lia].
Qed.

Lemma right_branch : branch tree 1 3 (nodes h 3).
Proof.
 assert (A:1<2^(S h)) by (apply Nat.pow_gt_1;lia).
 split;[destruct h;left;auto|]. split;[apply kids;auto|].
 apply propagate;[lia|rewrite !Nat.pow_succ_r by lia;lia].
Qed.

Lemma whole_size : length (1::nodes h 2++nodes h 3) = 2*a-1.
Proof.
 cbn [length]. rewrite app_length.
 pose proof (size h 2). pose proof (size h 3). lia.
Qed.

(* The least clean time with at most m marks in s places. *)
Definition least s m t :=
 (exists w k, gplay tree s [] w k [1] /\ k<=m /\ length w=t) /\
 (forall w k, gplay tree s [] w k [1] -> k<=m -> t<=length w).

Lemma floor_any s m t : least s m t -> 2*(2*a-1)-1<=t.
Proof.
 intros [(w&k&P&_&<-) _]. rewrite <-whole_size.
 exact (clean_floor _ _ _ w k 2 _ 3 _ P left_branch right_branch
         (distinct (S h) 1 ltac:(lia))).
Qed.

Lemma floor_none s t : least s 0 t -> 4*(2*a-1)-1-2*s<=t.
Proof.
 intros [(w&k&P&K&<-) _]. assert (k=0) by lia. subst k. rewrite <-whole_size.
 exact (unmarked_floor _ _ _ w 2 _ 3 _ P left_branch right_branch
         (distinct (S h) 1 ltac:(lia))).
Qed.

Lemma exact_one s t : 0<h -> 2<=s -> targets h s -> least s 1 t -> t=price (S h) s.
Proof.
 intros H S0 T [(w&k&P&K&<-) M].
 destruct (exact_time h s H S0 T) as [(v&j&Q&J&E) B].
 specialize (M v j Q J). specialize (B w k P K). lia.
Qed.

Theorem second_mark_saves_no_more s t0 t1 t2 :
 0<h -> 2<=s -> targets h s -> 2*a+1<=3*s ->
 least s 0 t0 -> least s 1 t1 -> least s 2 t2 ->
 t1-t2 <= t0-t1.
Proof.
 intros H S0 T R L0 L1 L2.
 pose proof (floor_none s t0 L0) as A.
 pose proof (exact_one s t1 H S0 T L1) as B.
 pose proof (floor_any s 2 t2 L2) as C.
 assert (P:4<=a) by (rewrite Nat.pow_succ_r by lia;
   assert (1<2^h) by (apply Nat.pow_gt_1;lia);lia).
 unfold price,one_gap in B. cbv zeta in B.
 destruct (Nat.max_spec (2*2^(S h)-2*s) (2^(S h)+1-s)) as [[_ E]|[_ E]];
   rewrite E in B;lia.
Qed.

(* With a + 1 places one mark reaches the floor, so every later saving
   is zero and every comparison of consecutive savings holds. *)
Theorem every_mark_after_the_first s m t : 0<h -> a+1<=s -> targets h s ->
 1<=m -> least s m t -> t=2*(2*a-1)-1.
Proof.
 intros H S0 T M [(w&k&P&K&<-) B].
 assert (S1:2<=s) by (assert (1<a) by (apply Nat.pow_gt_1;lia);lia).
 destruct (exact_time h s H S1 T) as [(v&j&Q&J&E) _].
 specialize (B v j Q ltac:(lia)).
 pose proof (clean_floor _ _ _ w k 2 _ 3 _ P left_branch right_branch
         (distinct (S h) 1 ltac:(lia))) as F. rewrite whole_size in F.
 unfold price,one_gap in E. cbv zeta in E. lia.
Qed.

Theorem later_savings_vanish s m t0 t1 t2 : 0<h -> a+1<=s -> targets h s ->
 least s m t0 -> least s (S m) t1 -> least s (S (S m)) t2 -> t1-t2 <= t0-t1.
Proof.
 intros H S0 T L0 L1 L2.
 rewrite (every_mark_after_the_first s (S m) t1 H S0 T ltac:(lia) L1).
 rewrite (every_mark_after_the_first s (S (S m)) t2 H S0 T ltac:(lia) L2). lia.
Qed.
End Trees.
Print Assumptions second_mark_saves_no_more.
Print Assumptions later_savings_vanish.
Print Assumptions unmarked_floor.
Print Assumptions clean_floor.
