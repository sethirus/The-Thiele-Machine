From Coq Require Import List Arith Bool Lia Sorting.Permutation.
Require Import ch22_tree_floors.
Import ListNotations.

(* The heap and the same board cut into its two branches. *)
Inductive picture :=
| tip (b:bool)
| fork (b:bool) (x y:picture).
Definition top t := match t with tip b | fork b _ _ => b end.
Fixpoint load t :=
  match t with
  | tip b => one b
  | fork b l r => one b + load l + load r
  end.
Inductive tick : picture -> picture -> Prop :=
| leaf b : tick (tip b) (tip (negb b))
| parent b x y : top x = true -> top y = true ->
    tick (fork b x y) (fork (negb b) x y)
| left_step b x x' y : tick x x' -> tick (fork b x y) (fork b x' y)
| right_step b x y y' : tick y y' -> tick (fork b x y) (fork b x y').

Fixpoint places h i :=
  match h with
  | 0 => [i]
  | S k => i :: places k (2*i+1) ++ places k (2*i+2)
  end.
Fixpoint view h i (b:board) :=
  match h with
  | 0 => tip (b i)
  | S k => fork (b i) (view k (2*i+1) b) (view k (2*i+2) b)
  end.

Lemma row h i : Permutation (places (S h) i)
  (places h i ++ seq ((i+1)*2^(S h)-1) (2^(S h))).
Proof.
  revert i. induction h as [|h IH]; intro i.
  - cbn. replace (i+(i+0)+1) with ((i+1)*2-1) by lia.
    replace (i+(i+0)+2) with (S ((i+1)*2-1)) by lia. reflexivity.
  - change (Permutation (i::places (S h) (2*i+1) ++ places (S h) (2*i+2))
       (i::(places h (2*i+1) ++ places h (2*i+2)) ++ seq ((i+1)*2^(S (S h))-1) (2^(S (S h))))).
    apply perm_skip. eapply Permutation_trans; [apply Permutation_app;apply IH|].
    set (k:=2^(S h)). assert (K:0<k) by (unfold k; pose proof (Nat.pow_nonzero 2 (S h) ltac:(lia)); lia).
    replace (2^(S (S h))) with (k+k) by (change (k+k=2*k);lia).
    rewrite seq_app.
    replace ((2*i+1+1)*k-1) with ((i+1)*(k+k)-1) by nia.
    replace ((2*i+2+1)*k-1) with ((i+1)*(k+k)-1+k) by nia.
    rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_swap_app.
Qed.

Lemma all_places h : Permutation (places h 0) (seq 0 (tree_size h)).
Proof.
  induction h as [|h IH]; [reflexivity|].
  eapply Permutation_trans; [apply row|].
  assert (E:tree_size (S h) = tree_size h + 2^(S h)).
  { unfold tree_size. rewrite !Nat.add_1_r.
    pose proof (Nat.pow_nonzero 2 (S h) ltac:(lia)).
    change (2*2^(S h)-1=2^(S h)-1+2^(S h)). lia. }
  rewrite E, seq_app. apply Permutation_app; [exact IH|].
  unfold tree_size. rewrite !Nat.add_1_r, Nat.mul_1_l. reflexivity.
Qed.

Lemma roots h i b : top (view h i b) = b i.
Proof. destruct h; reflexivity. Qed.

Lemma count_view h i b :
  load (view h i b) = length (filter b (places h i)).
Proof.
  revert i. induction h as [|h IH];intro i.
  - cbn. now destruct (b i).
  - cbn [load view places]. rewrite length_filter_cons, filter_app, app_length, !IH. lia.
Qed.

Lemma total_view h b : load (view h 0 b) = held (tree_size h) b.
Proof.
  rewrite count_view. unfold held.
  generalize (all_places h). generalize (seq 0 (tree_size h)),(places h 0).
  intros x y H. induction H.
  - reflexivity.
  - now rewrite !length_filter_cons, IHPermutation.
  - rewrite !length_filter_cons. lia.
  - congruence.
Qed.

Lemma separate (x y:list nat) : NoDup (x++y) ->
  NoDup x /\ NoDup y /\ forall i, In i x -> ~ In i y.
Proof.
  induction x as [|u x IH]; simpl; intro H.
  - split; [constructor|tauto].
  - inversion H as [|? ? U N];subst. rewrite in_app_iff in U.
    destruct (IH N) as [A [B C]]. split;[constructor;tauto|].
    split; [assumption|]. intros i [<-|I]; [tauto|apply C,I].
Qed.

Lemma unchanged h i b v : ~ In v (places h i) ->
  view h i (toggle v b) = view h i b.
Proof.
  revert i. induction h as [|h IH];intros i H; cbn [places In] in H;
    cbn [view];unfold toggle at 1;
    rewrite (proj2 (Nat.eqb_neq i v) ltac:(tauto)); [reflexivity|].
  rewrite !IH; rewrite ?in_app_iff in H;tauto.
Qed.

Lemma local_step h i b n v :
  NoDup (places h i) -> (forall u, In u (places h i) -> u<n) ->
  In v (places h i) ->
  (forall k, In k (heap_kids n v) -> b k = true) ->
  tick (view h i b) (view h i (toggle v b)).
Proof.
  revert i. induction h as [|h IH];intros i N B V T.
  - destruct V as [<-|[]]. cbn [view]. unfold toggle. rewrite Nat.eqb_refl. constructor.
  - cbn [places] in N,B,V. inversion N as [|? ? U W];subst.
    destruct (separate _ _ W) as [L [R D]].
    rewrite in_app_iff in U. cbn [view]. destruct V as [<-|V].
    + rewrite !unchanged by tauto. unfold toggle. rewrite Nat.eqb_refl.
      assert (H:2*i+2<n).
      { apply B. right. apply in_app_iff. right. destruct h; now left. }
      unfold heap_kids in T. rewrite (proj2 (Nat.ltb_lt _ _) H) in T.
      apply parent;rewrite roots; apply T; simpl;auto.
    + assert (E:i<>v) by (intros ->; apply U; now apply in_app_iff).
      unfold toggle at 1. rewrite (proj2 (Nat.eqb_neq _ _) E).
      apply in_app_iff in V. destruct V as [V|V].
      * rewrite (unchanged h (2*i+2)) by (apply D; exact V).
        apply left_step. apply IH;auto. intros u I. apply B. right. apply in_app_iff. auto.
      * rewrite (unchanged h (2*i+1)) by (intro X;exact (D v X V)).
        apply right_step. apply IH;auto. intros u I. apply B. right. apply in_app_iff. auto.
Qed.

Lemma heap_step h room b v :
  can_toggle (tree_size h) (heap_kids (tree_size h)) room b v ->
  tick (view h 0 b) (view h 0 (toggle v b)).
Proof.
  intros [V [T _]]. pose proof (all_places h) as P.
  apply (local_step _ _ _ (tree_size h)).
  - apply (Permutation_NoDup (Permutation_sym P)),seq_NoDup.
  - intros u I. apply (Permutation_in u P) in I. apply in_seq in I;lia.
  - apply (Permutation_in v (Permutation_sym P)), in_seq. lia.
  - exact T.
Qed.
Print Assumptions heap_step.
Print Assumptions total_view.
