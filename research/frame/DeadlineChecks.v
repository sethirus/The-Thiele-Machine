(* Find a cut price without expanding a million entries. *)
From Coq Require Import List Arith Lia Sorting.Permutation.
Require Import ch22_toll.
Import ListNotations.

Lemma too_large l v : Forall (le v) l -> below v l = [].
Proof.
  induction 1; [reflexivity|]. unfold below in *. simpl filter.
  rewrite (proj2 (Nat.ltb_ge _ _) H). assumption.
Qed.

Lemma slice v l n : rising l -> length (below v l) <= n ->
  n <= length (below (S v) l) ->
  psum l n = list_sum (below v l) + v * (n - length (below v l)).
Proof.
  revert n. induction l as [|x l IH]; intros n R A B.
  - simpl in B. assert (n=0) by lia. subst n. change (0 = 0 + v * 0). lia.
  - assert (tail := rising_tail _ _ R).
    destruct n as [|n].
    + destruct (below v (x::l)); [rewrite psum_zero; simpl length; rewrite Nat.mul_0_r; reflexivity|simpl in A; lia].
    + assert (X : x <= v).
    { destruct (le_gt_dec x v); auto.
      assert (E : below (S v) (x::l) = []).
      { apply too_large, Forall_forall. intros y Y. destruct Y as [Y|Y]; [lia|]. pose proof (rising_head_in x l y R Y). lia. }
      rewrite E in B. simpl in B. lia. }
    assert (B' : n <= length (below (S v) l)).
    { unfold below in *. simpl filter in B.
      rewrite (proj2 (Nat.ltb_lt _ _) (ltac:(lia) : x < S v)) in B. simpl in B. lia. }
    rewrite psum_cons. unfold below in A |- *. simpl filter in A |- *.
    destruct (x <? v) eqn:E.
    * simpl length in A |- *. rewrite (IH n tail ltac:(unfold below; lia) B').
      change (x + (list_sum (below v l) + v * (n - length (below v l))) = x + list_sum (below v l) + v * (n - length (below v l))).
      unfold below. lia.
    * apply Nat.ltb_ge in E.
      assert (Z : below v l = []).
      { apply too_large, Forall_forall. intros y Y.
        pose proof (rising_head_in x l y R Y). lia. }
      rewrite (IH n tail ltac:(rewrite Z; simpl; lia) B'). unfold below in Z |- *.
      rewrite Z. change (x + (0+v*(n-0)) = 0 + v*(S n-0)). nia.
Qed.

Definition cut_counts B v a b c :=
  length (below v B) = a /\ list_sum (below v B) = b /\ length (below (S v) B) = c.

Lemma counts p M v a b c d f g :
  cut_counts (stack (S p)) v a b c -> cut_counts (raised (prices p)) v d f g ->
  cut_counts (tprices (S p) M) v (a+M*d) (b+M*f) (c+M*g).
Proof.
  intros [<- [<- <-]] [<- [<- <-]].
  pose proof (proj2 (the_price_list_is_the_lists_sorted_together p M)) as P.
  pose proof (below_perm v _ _ P) as A.
  pose proof (below_perm (S v) _ _ P) as B.
  destruct (below_copies v (raised (prices p)) M) as [C D].
  destruct (below_copies (S v) (raised (prices p)) M) as [E F].
  unfold cut_counts. rewrite (Permutation_length A), (list_sum_perm _ _ A),
    (Permutation_length B), !below_app, !app_length, list_sum_app, C,D,E.
  auto.
Qed.

Lemma exact_cut p M v n a b c : cut_counts (tprices (S p) M) v a b c ->
  1<=n -> a<=n -> n<=c ->
  the_fewest_ticks_are (S p) M n (b + v*(n-a)).
Proof.
  intros [<- [<- <-]] H A B.
  rewrite <- slice by (auto; apply the_price_list_is_the_lists_sorted_together).
  assert (L : n <= length (tprices (S p) M)).
  { eapply Nat.le_trans; [exact B|]. generalize (tprices (S p) M).
    unfold below. intro l. induction l as [|x l IH]; simpl; [lia|].
    destruct (x <? S v); simpl; lia. }
  apply read_off_the_list. lia.
Qed.

Definition million := 1000 * 1000.

(* For each price, check the number below it, their total, and the
   number at or below it. Only the two small lists need evaluation. *)
Lemma tags : forall v a b c d f g,
  In (v,a,b,c,d,f,g)
  [(2,10,10,55,0,0,9);
   (4,55,100,175,9,18,37);
   (8,203,748,385,43,166,93);
   (18,642,5*1000+710,707,164,1536,183);
   (44,990,14*1000+772,1002,255,3792,256)] ->
  cut_counts (stack 10) v a b c /\ cut_counts (raised (prices 9)) v d f g.
Proof.
  intros v a b c d f g H. destruct H as [H|[H|[H|[H|[H|[]]]]]];
    inversion H; subst; repeat split; vm_compute; reflexivity.
Qed.

Lemma price_at m t v a b c d f g :
  cut_counts (stack 10) v a b c /\ cut_counts (raised (prices 9)) v d f g ->
  a+m*d <= million -> million <= c+m*g ->
  t = b+m*f + v*(million-(a+m*d)) -> the_fewest_ticks_are 10 m million t.
Proof.
  intros [A B] L U ->. exact (exact_cut 9 m v million _ _ _
    (counts 9 m v a b c d f g A B) ltac:(unfold million; lia) L U).
Qed.

Theorem six_deadlines :
  the_fewest_ticks_are 10 (111*1000+105) million (2*million-10) /\
  the_fewest_ticks_are 10 (55*1000+549) million (3*million-2) /\
  the_fewest_ticks_are 10 (22*1000+467) million (4*million-2) /\
  the_fewest_ticks_are 10 (11*1000+232) million (6*million-172) /\
  the_fewest_ticks_are 10 (5*1000+646) million (10*million-582) /\
  the_fewest_ticks_are 10 (3*1000+903) million (14*million+979*1000+728).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - eapply price_at; [apply (tags 2 10 10 55 0 0 9); now left|..]; unfold million; lia.
  - eapply price_at; [apply (tags 4 55 100 175 9 18 37); now right; left|..]; unfold million; lia.
  - eapply price_at; [apply (tags 8 203 748 385 43 166 93); now right; right; left|..]; unfold million; lia.
  - eapply price_at; [apply (tags 8 203 748 385 43 166 93); now right; right; left|..]; unfold million; lia.
  - eapply price_at; [apply (tags 18 642 (5*1000+710) 707 164 1536 183);
      now right; right; right; left|..]; unfold million; lia.
  - eapply price_at; [apply (tags 44 990 (14*1000+772) 1002 255 3792 256);
      now right; right; right; right; left|..]; unfold million; lia.
Qed.

(* The extra ten ticks above full pace still cannot save one mark. *)
Theorem two_per_link ms m c : play 10 [] ms m c -> In million c ->
  length ms <= 2*million -> 111*1000+105 <= m.
Proof.
  intros P I D. destruct (le_lt_dec (111*1000+105) m); auto.
  pose proof (a_long_chain_pays 9 (111*1000+104) 4 million ms m c P ltac:(lia) I) as L.
  destruct (tags 4 55 100 175 9 18 37 ltac:(now right; left))
    as [[A [B _]] [C [F _]]].
  change (S 9) with 10 in L. rewrite A,B,C,F in L.
  unfold million in D,L. specialize (L ltac:(lia)). lia.
Qed.
