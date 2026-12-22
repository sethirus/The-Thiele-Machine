(* ReachSplit.v: first visits meet their floor in rooms far below the
   number of leaves.

   On the tree of height h + 1, with p = 2^h, there are 2p leaves and
   N = 4p - 1 sites. ReachRoom.reach_floor shows that every visit to the
   root, with any number of marks, takes at least 2N - min(S, N) moves,
   and ReachRoom.reach_build meets that floor once S >= 2p. Here the
   floor is met with no mark in much smaller rooms, so there too every
   extra mark saves nothing.

   The construction splits the tree at a depth d, with m = 2^d sites at
   that depth and subtrees of height K below them (m * 2^K = 2p). For
   each depth-d site u in turn it places u's whole subtree from the
   bottom up (build), then lifts everything under u from the top down,
   leaving u alone (clear). Then it places the top d levels from the
   highest index down (top). Every site is placed once. The board never
   holds more than max(2m - 1, m - 1 + 2^(K+1) - 1) pennies, and the play
   ends on the 2m - 1 top sites.

   A play whose length is exactly 2N minus its final board places each
   of the N sites once (tight_once). After its last lift come only
   placements of other sites, so dropping that lift is legal whenever the
   final board has a free place (omit). Repeating this fills the final
   board to the room (fill_more). So the construction gives a play of
   exactly 2N - S moves in every room S from its peak up to N.

   With the best depth this covers every room of at least 3 * 2^t - 2
   on a tree of height 2t, and at least 2^(t+2) - 1 on a tree of height
   2t + 1. *)
From Coq Require Import Arith Lia List.
Require Import ch22_toll Gap Frontier Splice Diminish BigRoom LeafDrop ReachRoom.
Import ListNotations.

Section Split.
Variable h : nat.
Hypothesis H1 : 1 <= h.
Local Notation tree := (tpreds (S h)).
Local Notation p := (2^h).
Local Notation N := (4*p-1).

Lemma p_pos : 1 <= p.
Proof. apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia. Qed.

Lemma whole_is : 2*2^(S h)-1 = N.
Proof. rewrite Nat.pow_succ_r'. lia. Qed.

(* ---------- Part 1: filling the final board of a tight play ---------- *)

Fixpoint lifted (ms:list move) : list nat :=
 match ms with
 | [] => []
 | Unplace v :: ms' => v :: lifted ms'
 | _ :: ms' => lifted ms'
 end.

Lemma lifted_in w x : In x (lifted w) -> In (Unplace x) w.
Proof.
 induction w as [|[v|v|v] w IH];cbn [lifted In];intro I.
 - exact I.
 - right;auto.
 - destruct I as [<-|I];[left;reflexivity|right;auto].
 - right;auto.
Qed.

Lemma placed_in w v : In (Place v) w -> In v (placed w).
Proof.
 induction w as [|[u|u|u] w IH];cbn [placed In];intro I;[exact I| | |];
  destruct I as [E|I];try discriminate;auto.
 injection E as ->. left;reflexivity.
Qed.

Lemma no_merge s : forall C w M D, gplay tree s C w M D -> M = 0 ->
 forall y, ~In (Merge y) w.
Proof.
 intros C w M D P. induction P as [C|C m C1 c ms M C2 St P IH];intros Z y I;[exact I|].
 destruct I as [E|I];[subst m;inversion St;subst;lia|].
 apply (IH ltac:(lia) y I).
Qed.

Lemma count_moves w : (forall y, ~In (Merge y) w) ->
 length w = length (placed w) + length (lifted w).
Proof.
 induction w as [|[v|v|v] w IH];intro Z;cbn [length placed lifted];[reflexivity| | |].
 - rewrite IH;[lia|intros y I;apply (Z y);right;exact I].
 - rewrite IH;[lia|intros y I;apply (Z y);right;exact I].
 - exfalso. apply (Z v). left;reflexivity.
Qed.

Lemma last_lift w x : In (Unplace x) w ->
 exists w1 y w2, w = w1 ++ Unplace y :: w2 /\ forall z, ~In (Unplace z) w2.
Proof.
 induction w as [|m w IH] using rev_ind;[intros []|].
 intro I. destruct m as [v|v|v].
 - apply in_app_iff in I. destruct I as [I|[E|[]]];[|discriminate].
   destruct (IH I) as (w1&y&w2&->&Z). exists w1,y,(w2++[Place v]).
   split;[rewrite <-app_assoc;reflexivity|].
   intros z J. apply in_app_iff in J. destruct J as [J|[E|[]]];[exact (Z z J)|discriminate].
 - exists w,v,[]. split;[reflexivity|intros z []].
 - apply in_app_iff in I. destruct I as [I|[E|[]]];[|discriminate].
   destruct (IH I) as (w1&y&w2&->&Z). exists w1,y,(w2++[Merge v]).
   split;[rewrite <-app_assoc;reflexivity|].
   intros z J. apply in_app_iff in J. destruct J as [J|[E|[]]];[exact (Z z J)|discriminate].
Qed.

Lemma nodup_app_out (l1 l2:list nat) x : NoDup (l1++l2) -> In x l1 -> ~In x l2.
Proof.
 induction l1 as [|a l1 IH];cbn;[tauto|].
 intros N [<-|I];inversion N;subst.
 - intro J. apply H2, in_or_app. right;exact J.
 - apply IH;assumption.
Qed.

Lemma same_length C D : NoDup C -> NoDup D -> sameb C D -> length C = length D.
Proof.
 intros A B E. apply Nat.le_antisymm;[apply sameb_length;auto|apply sameb_length;auto].
 apply sameb_sym;exact E.
Qed.

(* Placements only: one more penny held throughout changes nothing but the count. *)
Lemma shift s x : forall w C D, gplay tree s C w 0 D ->
 (forall m, In m w -> exists v, m = Place v /\ v <> x) ->
 NoDup C -> ~In x C -> length D < s ->
 forall C', NoDup C' -> sameb C' (x::C) ->
 exists D', gplay tree s C' w 0 D' /\ sameb D' (x::D).
Proof.
 induction w as [|m w IH];intros C D P A N X L C' N' E.
 - inversion P;subst. exists C'. split;[constructor|exact E].
 - inversion P as [|? ? C1 c ? M ? St Rest];subst.
   destruct (A m (or_introl eq_refl)) as (v&->&V).
   inversion St as [? ? Pv Nv Cv Lv| |];subst.
   assert (M0:M=0) by lia. subst M.
   assert (AllP:forall m, In m w -> exists u, m = Place u /\ u <> x) by (intros m I;apply A;right;exact I).
   assert (NC:NoDup (v::C)) by (constructor;assumption).
   assert (Grow:length D = length (v::C) + length w).
   { pose proof (gplay_counts _ _ _ _ _ _ Rest NC) as G.
     assert (length (placed w) = length w).
     { clear -AllP. induction w as [|m w IH];[reflexivity|].
       destruct (AllP m (or_introl eq_refl)) as (u&->&_). cbn [placed length].
       rewrite IH;[reflexivity|intros n I;apply AllP;right;exact I]. }
     lia. }
   assert (LC:length C' = S (length C)).
   { rewrite (same_length C' (x::C) N' ltac:(constructor;assumption) E). reflexivity. }
   assert (Nv':~In v C') by (intro I;apply E in I;destruct I as [<-|I];[apply V;reflexivity|contradiction]).
   assert (St':gmstep tree s C' (Place v) (v::C') 0).
   { apply gmstep_place;[exact Pv|exact Nv'| |cbn [length] in Grow;lia].
     intros u U. destruct (Cv u U) as [K|K];[left;exact K|right;apply E;right;exact K]. }
   destruct (IH (v::C) D Rest AllP NC ltac:(intros [<-|I];[apply V;reflexivity|contradiction]) L
             (v::C') ltac:(constructor;assumption)
             ltac:(intro y;cbn;rewrite (E y);cbn;tauto)) as (D'&P'&E').
   exists D'. split;[exact (gplay_cons _ _ _ _ _ 0 _ 0 _ St' P')|exact E'].
Qed.

(* Drop the last lift of a play that places nothing twice. *)
Lemma omit s w1 x w2 D : gplay tree s [] (w1 ++ Unplace x :: w2) 0 D ->
 NoDup (placed (w1 ++ Unplace x :: w2)) ->
 (forall m, In m w2 -> exists v, m = Place v) -> length D < s ->
 exists D', gplay tree s [] (w1 ++ w2) 0 D' /\ sameb D' (x::D) /\ ~In x D.
Proof.
 intros P ND A L.
 destruct (gplay_split _ _ _ _ _ _ _ P) as (M1&M2&E&P1&P2&Z).
 inversion P2 as [|? ? C1 c ? M ? St Rest];subst.
 inversion St as [|? ? Xe Ce|];subst.
 assert (M1=0 /\ M=0) as [-> ->] by lia.
 assert (XP:In x (placed w1)).
 { destruct (gplay_held _ _ _ _ _ _ _ P1 Xe) as [[]|[I _]]. exact I. }
 rewrite placed_app in ND. cbn [placed] in ND.
 assert (Out:~In x (placed w2)) by exact (nodup_app_out _ _ _ ND XP).
 assert (A':forall m, In m w2 -> exists v, m = Place v /\ v <> x).
 { intros m I. destruct (A m I) as (v&->). exists v. split;[reflexivity|].
   intros ->. apply Out, placed_in, I. }
 assert (NE:NoDup E) by exact (gplay_nodup _ _ _ _ _ _ P1 (NoDup_nil _)).
 assert (ND1:NoDup (del x E)) by (apply NoDup_filter;exact NE).
 destruct (shift s x w2 (del x E) D Rest A' ND1 ltac:(rewrite in_del;tauto) L E NE
           ltac:(intro y;cbn;rewrite in_del;destruct (Nat.eq_dec y x) as [->|Y];
                 [tauto|split;[tauto|intros [Q|Q];[congruence|tauto]]]))
   as (D'&P'&E').
 exists D'. split;[exact (gplay_join (S h) _ _ _ _ _ _ _ _ P1 P')|split;[exact E'|]].
 intro I. destruct (gplay_held _ _ _ _ _ _ _ Rest I) as [J|[J _]].
 - rewrite in_del in J. tauto.
 - contradiction.
Qed.

Lemma all_placed s w k B : gplay tree s [] w k B -> In 1 B ->
 incl (nodes (S h) 1) (placed w).
Proof.
 intros P I1.
 assert (Held:forall v, In v B -> In v (placed w)).
 { intros v V. destruct (gplay_held _ _ _ _ _ _ _ P V) as [[]|[I _]];auto. }
 assert (A:forall x y, In x (placed w) -> child tree x y -> In y (placed w)).
 { intros x y X E. destruct (past _ _ _ _ _ _ P x X y E) as [[]|W];auto. }
 assert (I:In 1 (placed w)) by (apply Held;exact I1).
 pose proof (left_branch h) as Lb. pose proof (right_branch h) as Rb.
 destruct Lb as [_ [Hb J]]. destruct Rb as [_ [Hb' U]].
 assert (Y:forall x, In x (nodes h 2) -> In x (placed w)) by (apply J;eauto).
 assert (Z:forall x, In x (nodes h 3) -> In x (placed w)) by (apply U;eauto).
 intros x [<-|X];[exact I|]. apply in_app_iff in X;destruct X;auto.
Qed.

Definition tight s w D := gplay tree s [] w 0 D /\ In 1 D /\ length w + length D = 2*N.

Lemma tight_once s w D : tight s w D -> NoDup (placed w) /\ length (placed w) = N.
Proof.
 intros (P&I&L).
 pose proof (gplay_counts _ _ _ _ _ _ P (NoDup_nil _)) as Cn. cbn [length] in Cn.
 pose proof (whole_size h) as Ws. rewrite whole_is in Ws.
 assert (LP:length (placed w) = N) by lia. split;[|exact LP].
 eapply NoDup_incl_NoDup;[exact (distinct (S h) 1 ltac:(lia))| |exact (all_placed s w 0 D P I)].
 change (length (placed w) <= length (1 :: nodes h 2 ++ nodes h 3)). rewrite Ws. lia.
Qed.

Lemma fill_more s : forall k w D, tight s w D -> length D + k <= s -> length D + k <= N ->
 exists w' D', tight s w' D' /\ length D' = length D + k.
Proof.
 induction k as [|k IH];intros w D T Ls Ln;[exists w,D;split;[exact T|lia]|].
 destruct (tight_once s w D T) as [ND LP].
 destruct T as (P&I&L).
 pose proof (no_merge s _ _ _ _ P eq_refl) as NM.
 pose proof (count_moves w NM) as CM.
 destruct (lifted w) as [|x r] eqn:LW;[cbn [length] in CM;lia|].
 assert (Ix:In (Unplace x) w) by (apply lifted_in;rewrite LW;left;reflexivity).
 destruct (last_lift w x Ix) as (w1&y&w2&->&Z).
 assert (A:forall m, In m w2 -> exists v, m = Place v).
 { intros [v|v|v] Im;[exists v;reflexivity|exfalso;exact (Z v Im)|].
   exfalso. apply (NM v). apply in_or_app. right;right;exact Im. }
 destruct (omit s w1 y w2 D P ND A ltac:(lia)) as (D1&P1&E1&Out).
 assert (L1:length D1 = S (length D)).
 { apply (same_length D1 (y::D)).
   - exact (gplay_nodup _ _ _ _ _ _ P1 (NoDup_nil _)).
   - constructor;[exact Out|exact (gplay_nodup _ _ _ _ _ _ P (NoDup_nil _))].
   - exact E1. }
 assert (T1:tight s (w1++w2) D1).
 { split;[exact P1|split;[apply E1;right;exact I|]].
   rewrite app_length in *. cbn [length] in L. lia. }
 destruct (IH (w1++w2) D1 T1 ltac:(lia) ltac:(lia)) as (w'&D'&T'&L').
 exists w',D'. split;[exact T'|lia].
Qed.

(* ---------- Part 2: the split construction ---------- *)

Lemma head_in K v : In v (nodes K v).
Proof. destruct K;left;reflexivity. Qed.

Lemma hd_tl K v : nodes K v = v :: tl (nodes K v).
Proof. destruct K;reflexivity. Qed.

Lemma len_pos K v : 1 <= length (nodes K v).
Proof. destruct K;cbn [nodes length];lia. Qed.

Lemma len_same K u v : length (nodes K u) = length (nodes K v).
Proof. pose proof (size K u). pose proof (size K v). lia. Qed.

Lemma pow_pos K : 1 <= 2^K.
Proof. apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia. Qed.

(* A site whose subtree is K levels deep is a leaf exactly when K = 0. *)
Lemma lift_root sp K v C : 0<v -> 2*p <= v*2^K -> (v+1)*2^K <= 4*p ->
 incl (nodes K v) C -> xreach h sp C (del v C) 1.
Proof.
 intros V A B I. destruct K as [|K].
 - rewrite Nat.pow_0_r in A,B. apply (lift_leaf h H1);[lia|apply I;left;reflexivity].
 - pose proof (pow_pos K). rewrite Nat.pow_succ_r' in A,B.
   apply (lift_int h H1);[nia|apply I;left;reflexivity| |];
    apply I;cbn [nodes];right;apply in_or_app;[left|right];apply head_in.
Qed.

Lemma build sp : forall K u C, 0<u -> 2*p <= u*2^K -> (u+1)*2^K <= 4*p ->
 (forall x, In x (nodes K u) -> ~In x C) -> length C + length (nodes K u) <= sp ->
 xreach h sp C (nodes K u ++ C) (length (nodes K u)).
Proof.
 induction K as [|K IH];intros u C V A B D R.
 - rewrite Nat.pow_0_r in A,B. cbn [nodes app length] in *.
   apply (place_leaf h H1);[lia|apply D;left;reflexivity|lia].
 - pose proof (pow_pos K). rewrite Nat.pow_succ_r' in A,B.
   cbn [nodes] in D,R|-*. cbn [length] in R. rewrite app_length in R.
   assert (DL:forall x, In x (nodes K (2*u)) -> ~In x C) by (intros x X;apply D;right;apply in_or_app;left;exact X).
   assert (DR:forall x, In x (nodes K (2*u+1)) -> ~In x C) by (intros x X;apply D;right;apply in_or_app;right;exact X).
   pose proof (IH (2*u) C ltac:(lia) ltac:(nia) ltac:(nia) DL ltac:(lia)) as XL.
   pose proof (IH (2*u+1) (nodes K (2*u)++C) ltac:(lia) ltac:(nia) ltac:(nia)
     ltac:(intros x X;rewrite in_app_iff;intros [Y|Y];[exact (separate K u V x Y X)|exact (DR x X Y)])
     ltac:(pose proof (len_same K (2*u+1) (2*u));rewrite app_length;lia)) as XR.
   assert (XU:xreach h sp (nodes K (2*u+1) ++ nodes K (2*u) ++ C)
                (u :: nodes K (2*u+1) ++ nodes K (2*u) ++ C) 1).
   { apply (place_int h H1);[nia| | | |pose proof (len_same K (2*u+1) (2*u));rewrite !app_length;lia].
     - rewrite !in_app_iff. intros [X|[X|X]].
       + apply above in X;lia.
       + apply above in X;lia.
       + exact (D u (or_introl eq_refl) X).
     - apply in_app_iff;right;apply in_app_iff;left;apply head_in.
     - apply in_app_iff;left;apply head_in. }
   assert (E:length (u :: nodes K (2*u) ++ nodes K (2*u+1)) =
             length (nodes K (2*u)) + (length (nodes K (2*u+1)) + 1))
     by (cbn [length];rewrite app_length;lia).
   rewrite E.
   refine (xsame h sp _ _ _ _ _ (sameb_refl _) _ (xtrans h H1 _ _ _ _ _ _ XL (xtrans h H1 _ _ _ _ _ _ XR XU))).
   intro y. cbn [In app]. rewrite !in_app_iff. tauto.
Qed.

Lemma clear sp : forall K u R, 0<u -> 2*p <= u*2^K -> (u+1)*2^K <= 4*p ->
 (forall x, In x (tl (nodes K u)) -> ~In x R) ->
 xreach h sp (tl (nodes K u) ++ R) R (length (nodes K u) - 1).
Proof.
 induction K as [|K IH];intros u R V A B D.
 - cbn. apply xnil.
 - pose proof (pow_pos K). rewrite Nat.pow_succ_r' in A,B.
   cbn [nodes tl] in D|-*. cbn [length]. rewrite app_length.
   set (L:=nodes K (2*u)) in *. set (Rt:=nodes K (2*u+1)) in *.
   assert (NL:NoDup L) by (apply distinct;lia).
   assert (NR:NoDup Rt) by (apply distinct;lia).
   assert (EL:L = 2*u :: tl L) by apply hd_tl.
   assert (ER:Rt = (2*u+1) :: tl Rt) by apply hd_tl.
   assert (TL:~In (2*u) (tl L)) by (rewrite EL in NL;inversion NL;assumption).
   assert (TR:~In (2*u+1) (tl Rt)) by (rewrite ER in NR;inversion NR;assumption).
   assert (UL:~In (2*u) Rt) by (intro X;apply above in X;lia).
   assert (UR:~In (2*u+1) L) by (intro X;apply (separate K u V (2*u+1) X), head_in).
   assert (DU:~In (2*u) R) by (apply D, in_or_app;left;apply head_in).
   assert (DV:~In (2*u+1) R) by (apply D, in_or_app;right;apply head_in).
   set (B0:=L++Rt++R).
   pose proof (lift_root sp K (2*u) B0 ltac:(lia) ltac:(nia) ltac:(nia)
     ltac:(intros x X;apply in_app_iff;left;exact X)) as X1.
   pose proof (lift_root sp K (2*u+1) (del (2*u) B0) ltac:(lia) ltac:(nia) ltac:(nia)
     ltac:(intros x X;apply in_del;split;[apply in_app_iff;right;apply in_app_iff;left;exact X|
           intros ->;exact (UL X)])) as X2.
   pose proof (IH (2*u) (tl Rt ++ R) ltac:(lia) ltac:(nia) ltac:(nia)
     ltac:(intros x X;rewrite in_app_iff;intros [Y|Y];
           [apply (separate K u V x);[rewrite (hd_tl K (2*u));right;exact X|
                                       rewrite (hd_tl K (2*u+1));right;exact Y]|
            apply (D x);[apply in_or_app;left;rewrite EL;right;exact X|exact Y]])) as X3.
   pose proof (IH (2*u+1) R ltac:(lia) ltac:(nia) ltac:(nia)
     ltac:(intros x X;apply D, in_or_app;right;rewrite ER;right;exact X)) as X4.
   unfold B0, L, Rt in *.
   pose proof (len_pos K (2*u)) as P1. pose proof (len_pos K (2*u+1)) as P2.
   match goal with |- xreach _ _ _ _ ?k =>
     replace k with (1 + (1 + (length (nodes K (2*u)) - 1 + (length (nodes K (2*u+1)) - 1)))) by lia end.
   refine (xsame h sp _ _ _ _ _ _ (sameb_refl _)
     (xtrans h H1 _ _ _ _ _ _ X1 (xtrans h H1 _ _ _ _ _ _
       (xsame h sp _ _ _ _ _ (sameb_refl _) _ X2) (xtrans h H1 _ _ _ _ _ _ X3 X4)))).
   + intro y. rewrite !in_app_iff. tauto.
   + intro y. rewrite !in_del. rewrite !in_app_iff.
     split.
     * intros [[[Y|[Y|Y]] Y1] Y2].
       -- rewrite EL in Y. destruct Y as [<-|Y];[lia|left;exact Y].
       -- rewrite ER in Y. destruct Y as [<-|Y];[lia|right;left;exact Y].
       -- right;right;exact Y.
     * intros [Y|[Y|Y]].
       -- split;[split;[left;rewrite EL;right;exact Y|]|];intros ->;
          [exact (TL Y)|exact (UR ltac:(rewrite EL;right;exact Y))].
       -- split;[split;[right;left;rewrite ER;right;exact Y|]|];intros ->;
          [exact (UL ltac:(rewrite ER;right;exact Y))|exact (TR Y)].
       -- split;[split;[right;right;exact Y|]|];intros ->;[exact (DU Y)|exact (DV Y)].
Qed.

Section Depth.
Variables m K : nat.
Hypothesis M1 : 1 <= m.
Hypothesis MK : m * 2^K = 2*p.
Local Notation T := (length (nodes K m)).

Lemma lower sp : forall i, i <= m -> m - 1 + T <= sp ->
 xreach h sp [] (seq m i) (i * (2*T - 1)).
Proof.
 pose proof (pow_pos K) as PK. pose proof (len_pos K m) as LT.
 induction i as [|i IH];intros I R;[apply xnil|].
 set (u:=m+i). rewrite (len_same K m u) in LT, R|-*.
 assert (A:2*p <= u*2^K) by nia. assert (B:(u+1)*2^K <= 4*p) by nia.
 assert (Out:forall x, In x (nodes K u) -> ~In x (seq m i)).
 { intros x X. rewrite in_seq. destruct (block K u x X) as (j&J1&J2).
   destruct j as [|j];[rewrite Nat.pow_0_r in J1,J2;lia|].
   pose proof (pow_pos j). rewrite Nat.pow_succ_r' in J1. nia. }
 pose proof (build sp K u (seq m i) ltac:(lia) A B Out ltac:(rewrite seq_length;lia)) as Xb.
 pose proof (clear sp K u (u::seq m i) ltac:(lia) A B
   ltac:(intros x X;cbn [In];rewrite in_seq;intros [E|Y];
         [subst x;pose proof (distinct K u ltac:(unfold u;lia)) as Nd;rewrite hd_tl in Nd;
          inversion Nd;contradiction|
          apply (Out x);[rewrite hd_tl;right;exact X|rewrite in_seq;exact Y]])) as Xc.
 pose proof (len_same K m u) as LS.
 pose proof (IH ltac:(lia) ltac:(lia)) as Xi.
 match goal with |- xreach _ _ _ _ ?k =>
   replace k with (i * (2 * T - 1) + (length (nodes K u) + (length (nodes K u) - 1))) by nia end.
 refine (xsame h sp _ _ _ _ _ (sameb_refl _) _
   (xtrans h H1 _ _ _ _ _ _ Xi
     (xtrans h H1 _ _ _ _ _ _ Xb (xsame h sp _ _ _ _ _ _ (sameb_refl _) Xc)))).
 - intro y. cbn [In]. rewrite !in_seq. unfold u. lia.
 - intro y. rewrite !in_app_iff. cbn [In]. rewrite (hd_tl K u) at 1. cbn [In]. tauto.
Qed.

Lemma top sp : 2*m - 1 <= sp -> forall j, j <= m - 1 ->
 xreach h sp (seq m m) (seq (m - j) (m + j)) j.
Proof.
 intros R. assert (Mp:m <= 2*p) by (pose proof (pow_pos K);nia).
 induction j as [|j IH];intro J.
 - replace (m-0) with m by lia. replace (m+0) with m by lia. apply xnil.
 - set (v:=m-j-1).
   assert (Xv:xreach h sp (seq (m-j) (m+j)) (v::seq (m-j) (m+j)) 1).
   { apply (place_int h H1);[unfold v;lia| |rewrite in_seq;unfold v;lia|rewrite in_seq;unfold v;lia|
       rewrite seq_length;lia].
     rewrite in_seq. unfold v. lia. }
   rewrite <- Nat.add_1_r.
   refine (xsame h sp _ _ _ _ _ (sameb_refl _) _
     (xtrans h H1 _ _ _ _ _ _ (IH ltac:(lia)) Xv)).
   intro y. cbn [In]. rewrite !in_seq. unfold v. lia.
Qed.

Lemma whole sp : 2*m - 1 <= sp -> m - 1 + T <= sp ->
 xreach h sp [] (seq 1 (2*m-1)) (m*(2*T-1) + (m-1)).
Proof.
 intros R1 R2.
 pose proof (top sp R1 (m-1) ltac:(lia)) as Xt.
 replace (m-(m-1)) with 1 in Xt by lia. replace (m+(m-1)) with (2*m-1) in Xt by lia.
 exact (xtrans h H1 _ _ _ _ _ _ (lower sp m ltac:(lia) R2) Xt).
Qed.

Theorem split_reach s : 2*m - 1 <= s -> m - 1 + T <= s -> s <= N ->
 exists w B, gplay tree s [] w 0 B /\ In 1 B /\ length w = 2*N - s.
Proof.
 intros R1 R2 RN.
 pose proof (size K m) as Sz. rewrite Nat.pow_succ_r' in Sz.
 destruct (play_of h s _ _ (whole s R1 R2)) as (w&D&P&L&ND&E).
 assert (LD:length D = 2*m-1).
 { rewrite (same_length D (seq 1 (2*m-1)) ND (seq_NoDup _ _) E). apply seq_length. }
 assert (T0:tight s w D).
 { split;[exact P|split;[apply E;rewrite in_seq;lia|]]. rewrite L, LD. nia. }
 destruct (fill_more s (s-(2*m-1)) w D T0 ltac:(lia) ltac:(lia)) as (w'&D'&(P'&I'&L')&LD').
 exists w',D'. split;[exact P'|split;[exact I'|lia]].
Qed.

Theorem split_exact s mm : 2*m - 1 <= s -> m - 1 + T <= s -> s <= N ->
 reaches h s mm (2*(2*2^(S h)-1) - Nat.min s (2*2^(S h)-1)).
Proof.
 intros R1 R2 RN. rewrite whole_is. replace (Nat.min s N) with s by lia. split.
 - destruct (split_reach s R1 R2 RN) as (w&B&P&I&L). exists w,0,B.
   split;[exact P|split;[exact I|split;lia]].
 - intros w k B P I _. pose proof (reach_floor h s w k B P I) as F.
   rewrite whole_is in F. lia.
Qed.

Theorem split_savings_vanish s mm t0 t1 t2 : 2*m - 1 <= s -> m - 1 + T <= s -> s <= N ->
 reaches h s mm t0 -> reaches h s (S mm) t1 -> reaches h s (S (S mm)) t2 -> t1-t2 <= t0-t1.
Proof.
 intros R1 R2 RN A0 A1 A2.
 rewrite (reaches_unique _ _ _ _ _ A0 (split_exact s mm R1 R2 RN)).
 rewrite (reaches_unique _ _ _ _ _ A1 (split_exact s (S mm) R1 R2 RN)).
 rewrite (reaches_unique _ _ _ _ _ A2 (split_exact s (S (S mm)) R1 R2 RN)). lia.
Qed.
End Depth.

(* The best depths: half the height, rounded up. *)
Theorem even_height t s mm t0 t1 t2 : S h = 2*t -> 3*2^t - 2 <= s -> s <= N ->
 reaches h s mm t0 -> reaches h s (S mm) t1 -> reaches h s (S (S mm)) t2 -> t1-t2 <= t0-t1.
Proof.
 intros E R RN. pose proof (pow_pos t).
 assert (MK:2^t*2^t = 2*p) by (rewrite <-Nat.pow_add_r, <-Nat.pow_succ_r';f_equal;lia).
 apply (split_savings_vanish (2^t) t ltac:(lia) MK s);[lia| |exact RN].
 pose proof (size t (2^t)) as Sz. rewrite Nat.pow_succ_r' in Sz. lia.
Qed.

Theorem odd_height t s mm t0 t1 t2 : S h = 2*t+1 -> 2^(t+2) - 1 <= s -> s <= N ->
 reaches h s mm t0 -> reaches h s (S mm) t1 -> reaches h s (S (S mm)) t2 -> t1-t2 <= t0-t1.
Proof.
 intros E R RN. pose proof (pow_pos t).
 assert (P2:2^(t+2) = 4*2^t) by (rewrite Nat.pow_add_r;cbn;lia).
 assert (MK:2^(S t)*2^t = 2*p) by (rewrite <-Nat.pow_add_r, <-Nat.pow_succ_r';f_equal;lia).
 rewrite Nat.pow_succ_r' in MK.
 apply (split_savings_vanish (2*2^t) t ltac:(lia) MK s);[lia| |exact RN].
 pose proof (size t (2*2^t)) as Sz. rewrite Nat.pow_succ_r' in Sz. lia.
Qed.
End Split.

Print Assumptions split_reach.
Print Assumptions split_savings_vanish.
Print Assumptions even_height.
Print Assumptions odd_height.
