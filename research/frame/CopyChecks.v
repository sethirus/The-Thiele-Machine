(* SCOPE NOTE: standalone proof scope. These theorems concern exactly the
   static validator model and the storage and fee schedules printed in
   chapters 18 and 19. They make no claim about deployed clients. *)
From Coq Require Import Reals List ZArith Lra Lia.
From Kernel Require Import CasperFFG CasperForkWitness EVMStorageGas.
Import ListNotations.

Module Weighted.
Open Scope R_scope.
Section Votes.
Variables V H : Type.
Variable members : list V.
Variable w : V -> R.
Hypothesis nonnegative : forall v, 0 <= w v.
Variable decide : forall P:Prop, {P}+{~P}.
Definition share (p:V -> Prop) v := if decide (p v) then w v else 0.
Definition mass l p := fold_right (fun v a => share p v + a) 0 l.
Definition total l := fold_right (fun v a => w v + a) 0 l.
Definition W := total members.
Lemma union_bound l p q :
  mass l p + mass l q <= total l + mass l (fun v => p v /\ q v).
Proof.
  induction l as [|v l I]; [unfold mass,total; simpl; lra|].
  assert (U: share p v + share q v <= w v + share (fun u => p u /\ q u) v).
  { pose proof (nonnegative v). unfold share. repeat match goal with |- context[decide ?q] => destruct (decide q) end; intuition lra. }
  unfold mass,total in *. simpl. lra.
Qed.
Lemma monotone l (p q:V -> Prop) :
  (forall v, p v -> q v) -> mass l p <= mass l q.
Proof.
  intro sub. induction l as [|v l I]; [unfold mass,total; simpl; lra|].
  assert (U: share p v <= share q v).
  { specialize (sub v). pose proof (nonnegative v). unfold share.
    repeat match goal with |- context[decide ?q] => destruct (decide q) end; intuition lra. }
  unfold mass,total in *. simpl. lra.
Qed.
Definition large p := 2*W <= 3*mass members p.
Definition third p := W <= 3*mass members p.
Lemma overlap p q : large p -> large q ->
  exists u, third u /\ (forall v, u v -> p v) /\ (forall v, u v -> q v).
Proof.
  intros P Q. exists (fun v => p v /\ q v). split; [|firstorder].
  unfold large,third,W in *. pose proof (union_bound members p q). lra.
Qed.
Variable parent : H -> H -> Prop.
Variable root : H.
Hypothesis unique : forall a b c, parent b a -> parent c a -> b=c.
Definition board : CasperSetting :=
  {| Validator:=V; Hash:=H; quorum_1:=large; quorum_2:=third;
     quorums_intersection:=overlap; hash_parent:=parent; genesis:=root;
     hash_at_most_one_parent:=unique |}.
Theorem one_third (s:State board) :
  finalization_fork board s -> W <= 3 * mass members (slashed board s).
Proof.
  intro fork. destruct (accountable_safety board s fork) as [q [L U]].
  change (W <= 3*mass members q) in L.
  pose proof (monotone members q (slashed board s) U). lra.
Qed.
End Votes.
End Weighted.

Module Prices.
Open Scope Z_scope.
Definition floor r := if current r =? 0 then 0 else 20000.
Definition empty b := {| original:=0; current:=0; warm:=b; gas:=0; refund:=0 |}.
Definition shift r k := {|original:=original r; current:=current r; warm:=warm r;
                            gas:=gas r-k; refund:=refund r|}.
Lemma commute l r k : run_stores (shift r k) l = shift (run_stores r l) k.
Proof.
  revert r. induction l as [|x l I]; intros r; [reflexivity|].
  change (run_stores (store (shift r k) x) l = shift (run_stores (store r x) l) k).
  replace (store (shift r k) x) with (shift (store r x) k).
  - apply I.
  - unfold shift,store. simpl. f_equal. lia.
Qed.
Lemma preserved l r k : original r = 0 -> net r >= floor r + k ->
  net (run_stores r l) >= floor (run_stores r l) + k.
Proof.
  intros E A. assert (B:net (shift r k)>=floor (shift r k)).
  { unfold net,floor,shift in *. simpl. lia. }
  pose proof (empty_slot_invariant l (shift r k) E B) as H.
  rewrite commute in H. unfold shift,net,STORAGE_SET,floor in *. simpl in H. lia.
Qed.
Theorem storage l b :
  let r := run_stores (empty b) l in
  net r >= floor r + match l with [] => 0 | _::_ => if b then 0 else 2100 end.
Proof.
  destruct l as [|x xs]; [destruct b; vm_compute; discriminate|].
  cbn [run_stores fold_left]. apply preserved; [reflexivity|].
  destruct b,x; vm_compute; discriminate.
Qed.
Definition actual base r := base+gas r-Z.min (refund r) ((base+gas r)/5).
Theorem transaction :
  let r:=run_stores fresh_slot [1;0] in
  gas r = 22200 /\ refund r = 19900 /\ net r = 2300 /\
  21000+gas r = 43200 /\ (21000+gas r)/5 = 8640 /\
  actual 21000 r = 34560 /\ actual 21000 r-21000 = 13560 /\
  gas r/5 = 4440 /\ actual 0 r = 17760.
Proof. vm_compute. repeat split. Qed.

Definition change b g t := b * Z.abs (g-t) / (8*t).
Definition next b g t :=
  if g >? t then b + Z.max 1 (change b g t) else b-change b g t.
Theorem ends t : 0<t ->
  next 800 (2*t) t = 900 /\ next 800 0 t = 700 /\ next 800 t t = 800.
Proof.
  intro T. assert (A: 800*t/(8*t)=100).
  { replace (800*t) with (100*(8*t)) by ring. apply Z.div_mul; lia. }
  unfold next,change. rewrite Z.gtb_ltb, Z.gtb_ltb, Z.gtb_ltb.
  rewrite Z.ltb_irrefl. destruct (Z.ltb_spec t (2*t)); [|lia].
  destruct (Z.ltb_spec t 0); [lia|].
  replace (2*t-t) with t by lia. rewrite Z.sub_diag, Z.abs_eq by lia.
  rewrite Z.abs_neq by lia. replace (-(0-t)) with t by lia.
  rewrite A. rewrite Z.abs_0, Z.mul_0_r, Z.div_0_l by lia. repeat split; reflexivity.
Qed.
Theorem rounding : change 80 99 100=0 /\ change 80 101 100=0 /\
  next 80 99 100=80 /\ next 80 101 100=81.
Proof. vm_compute. repeat split. Qed.
End Prices.

Module Small.
Open Scope nat_scope.
(* Keep the actual Casper vote, justification and slash predicates.
   A single vote suffices with one of one or one of two voters. For
   these examples no positive overlap is presumed or used. *)
Definition setting (V:Type) : CasperSetting.
Proof.
  refine {|Validator:=V; Hash:=FH; hash_parent:=fork_parent; genesis:=HG;
    hash_at_most_one_parent:=fork_at_most_one_parent;
    quorum_1:=fun p => exists v, p v;
    quorum_2:=fun _ => True |}.
  intros. exists (fun _ => False). firstorder.
Defined.
Definition vote1 (_:unit) (h:FH) (t s:nat) :=
  match h,t,s with HA1,1,0 => true | _,_,_ => false end.
Definition single := mkSt (setting unit) vote1.
Theorem only_vote :
  finalized (setting unit) single (fun _ => True) HG 0 HA1 /\
  forall v, ~ slashed (setting unit) single v.
Proof.
  split.
  - split; [reflexivity|]. split; [constructor|].
    split; [exists tt;auto|]. split; [intros;reflexivity|]. split; [|lia].
    exact (nth_ancestor_nth (setting unit) 0 HG HG HA1 (nth_ancestor_0 (setting unit) HG) eq_refl).
  - assert (P:forall v h t s, vote1 v h t s = true -> h=HA1 /\ t=1 /\ s=0).
    { intros v h [|[|t]] [|s] E; destruct h; try discriminate; auto. }
    intros v [[h [g [N [t [i [j [L R]]]]]]]|[h [g [t [u [i [j [L [R D]]]]]]]]].
    + apply P in L. apply P in R. intuition congruence.
    + apply P in L. apply P in R. lia.
Qed.

Definition votes2 (v:bool) := fork_vote (if v then VA else VC).
Definition two := mkSt (setting bool) votes2.
Lemma one a b : fork_parent a b -> nth_ancestor (setting bool) 1 a b.
Proof. intro H. exact (nth_ancestor_nth (setting bool) 0 a a b (nth_ancestor_0 (setting bool) a) H). Qed.
Lemma branch v a b :
  fork_parent HG a -> fork_parent a b ->
  votes2 v a 1 0 = true -> votes2 v b 2 1 = true ->
  finalized (setting bool) two (fun w => w=v) a 1 b.
Proof.
  intros P Q A B. split; [exact Q|]. split.
  - apply (follow (setting bool) two HG 0 (fun w => w=v) a 1); [constructor|].
    split; [exists v; reflexivity|]. split; [intros w ->; exact A|].
    split; [apply one; auto|lia].
  - split; [exists v; reflexivity|]. split; [intros w ->; exact B|].
    split; [apply one; auto|lia].
Qed.
Theorem half_forks : finalization_fork (setting bool) two /\
  forall v, ~slashed (setting bool) two v.
Proof.
  split.
  - exists HA1,HB1,(fun v => v=true),(fun v => v=false),1,1,HA2,HB2.
    split; [apply branch;reflexivity|]. split; [apply branch;reflexivity|].
    split; [exact b1_not_ancestor_a1|]. split; [exact a1_not_ancestor_b1|discriminate].
  - destruct casper_fork_slashable as [_ [_ [_ [_ [A C]]]]].
    intros [|]; [exact A|exact C].
Qed.
Theorem exact_voter : slashed_dbl_vote fork_setting fork_state VB /\
  (forall n, slashed fork_setting fork_state n <-> n=VB) /\
  3 * weight [VB] = total_stake.
Proof.
  assert (B : slashed_dbl_vote fork_setting fork_state VB).
  { exists HA1,HB1. split; [discriminate|]. exists 1,0,0;auto. }
  split; [exact B|]. split; [|reflexivity].
  destruct casper_fork_slashable as [_ [_ [_ [_ [A C]]]]].
  intros [| |]; split; try discriminate; try contradiction; auto. intro. left. exact B.
Qed.
End Small.
