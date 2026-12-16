(** Address and guard calculations for Tour(n,k). Each pattern tests
    an interval low bit first. Codes are unsigned. *)
From Coq Require Import List Bool Arith Lia.
Require Import Spokes Wires RegisterBits WordPath.
Import ListNotations.
Definition read (s d:nat) (w:bank) := value (map w (seq s d)).
Definition bits (s x:nat) : bank := fun i=>Nat.testbit x (i-s).
Definition literal s d x := pattern (bits s x) (seq s d).
Lemma digits d x : x<2^d -> value (map (Nat.testbit x) (seq 0 d))=x.
Proof.
  induction d as [|d ih] in x|-*;intro bound.
  - simpl in *. lia.
  - change (x<2*2^d) in bound.
    replace (seq 0 (S d)) with (0::seq 1 d) by reflexivity.
    rewrite <-(seq_shift d 0). cbn [map value]. rewrite map_map.
    assert (high:map (fun i=>Nat.testbit x (S i)) (seq 0 d)=
        map (Nat.testbit (x/2)) (seq 0 d)).
    { apply map_ext. intros i. now rewrite Nat.div2_bits. }
    rewrite high,ih by (pose proof (Nat.div_mod x 2 ltac:(lia));lia). rewrite Nat.bit0_odd.
    pose proof (Nat.div2_odd x) as e. rewrite Nat.div2_div in e.
    destruct (Nat.odd x);cbn [Nat.b2n] in *;lia.
Qed.
Lemma decode d s x : x<2^d -> read s d (bits s x)=x.
Proof.
  intro h. unfold read. rewrite <-(digits d x h) at 2.
  assert (index:seq s d = map (Nat.add s) (seq 0 d)).
  { clear h. replace s with (s+0) at 1 by lia. generalize 0 as i. induction d;intros;[auto|].
    cbn [seq map]. rewrite <-IHd. now rewrite Nat.add_succ_r. }
  rewrite index,map_map. f_equal. apply map_ext. intros i. unfold bits.
  now replace (s+i-s) with i by lia.
Qed.
Lemma equal_value x y : length x=length y -> value x=value y -> x=y.
Proof.
  induction x as [|p x ih] in y|-*;destruct y as [|q y];simpl;intros;try congruence.
  destruct p,q;f_equal;try lia;apply ih;lia.
Qed.
Lemma guarded w s d x : x<2^d -> (check w (literal s d x)=true <-> read s d w=x).
Proof.
  intro h. unfold literal. rewrite matches. pose proof (decode d s x h) as e.
  unfold read in *. split;[now intros ->|]. intros. apply equal_value;[now rewrite !map_length|congruence].
Qed.
Lemma span s d x i : In i (map fst (literal s d x)) <-> s<=i<s+d.
Proof. unfold literal;rewrite indices;apply in_seq. Qed.
Lemma separate a b s d l :
  s+d<=a -> a<b ->
  (forall i, In i (map fst l) -> i<s \/ b<i) ->
  safe a b (seq s d) l.
Proof.
  intros low high free. split.
  - repeat rewrite NoDup_cons_iff. simpl. rewrite !in_seq.
    pose proof (seq_NoDup d s);intuition lia.
  - rewrite Forall_forall. intros i inside hit. specialize (free i hit).
    simpl in inside. rewrite in_seq in inside. lia.
Qed.

Section Layout.
Variables n k d r:nat.
Hypotheses (positive:1<=n) (real:2<=k) (fit:k<=2^d) (rows:n<2^r).
Let K:=2^d.
Let w:=d+r+2.
Let A:=w+2*d.
Let B:=S A.
Let room:=S B.
Let D:=seq 0 w.
Let C:=seq w d.
Let O:=seq (w+d) d.
Definition word j y:=room+d*(1+j*k+y).
Definition parent j y z :=
  if y <? k then literal (word j y) d z else [].
Definition allowed j y z (s:bank) :=
  if y <? k then read (word j y) d s=z else y=z.
Theorem parent_ok j y z s : j<n -> y<K -> z<K -> (k<=y -> y=z) ->
  (check s (parent j y z)=true <-> allowed j y z s) /\
  safe A B D (parent j y z) /\
  (forall i, In i (map fst (parent j y z)) -> room<=i<room+d*(1+n*k)).
Proof.
  intros hj hy hz padded. unfold allowed,parent. destruct (y<?k) eqn:lt.
  - apply Nat.ltb_lt in lt. split;[now apply guarded|].
    assert (addr:forall i, In i (map fst (literal (word j y) d z)) ->
        room<=i<room+d*(1+n*k)).
    { intros i hi. apply span in hi. unfold word in hi. assert (m:1+j*k+y+1<=1+n*k) by nia. pose proof (Nat.mul_le_mono_l _ _ d m). nia. }
    split;[|exact addr]. apply separate;unfold A,B,room in *;try lia.
    intros i hi. specialize (addr i hi). unfold A in *. lia.
  - apply Nat.ltb_ge in lt. split;[simpl;tauto|]. split;[|simpl;tauto].
    apply separate;unfold A,B;try lia. simpl;tauto.
Qed.
Lemma dial d0 side : d0<2^r*K -> side<2 -> 2*(2*d0+side)+1<2^w.
Proof.
  unfold w,K. rewrite !Nat.pow_add_r. change (2^2) with 4. nia.
Qed.
Definition hub j z := 2*((j+1)*K+z)+1.
Definition down j y := 2*(j*K+y).
Definition sideOne dart:=bits 0 (2*dart+1).
Definition turn h e l :=
  path A B D l (sideOne h) (differences D (sideOne h) (sideOne e)).
Theorem one_turn h e l s : safe A B D l -> 2*h+1<2^w -> 2*e+1<2^w ->
  let v:=exec (turn h e l) s in
  (forall i,w<=i -> v i=s i) /\
  read 0 w v =
    (if check s l then
      if read 0 w s =? 2*h+1 then 2*e+1
      else if read 0 w s =? 2*e+1 then 2*h+1 else read 0 w s
     else read 0 w s).
Proof.
  intros safe_ high low_.
  destruct (exchange _ _ _ _ safe_ (sideOne h) (sideOne e) s)
    as [rest moved]. split.
  - intros i hi. apply rest. unfold D. rewrite in_seq. lia.
  - pose proof (decode w 0 (2*h+1) high) as top.
    pose proof (decode w 0 (2*e+1) low_) as low.
    change (read 0 w (sideOne e)=2*e+1) in low.
    change (read 0 w (sideOne h)=2*h+1) in top.
    unfold read,turn. fold D. unfold read in top,low. fold D in top,low.
    rewrite moved. destruct (check s l);[|auto]. unfold swap.
    assert (testcode:forall p, map s D=map p D <-> value (map s D)=value (map p D)).
    { intros. split;[congruence|apply equal_value;now rewrite !map_length]. }
    destruct (same (map s D) (map (sideOne h) D)) as [eq|ne].
    + rewrite eq,top,Nat.eqb_refl. exact low.
    + rewrite (proj2 (Nat.eqb_neq (value (map s D)) (2*h+1)) ltac:(rewrite <-top;now rewrite <-testcode)).
      destruct (same (map s D) (map (sideOne e) D)) as [eq|ne2].
      * rewrite eq,low,Nat.eqb_refl. exact top.
      * rewrite (proj2 (Nat.eqb_neq (value (map s D)) (2*e+1)) ltac:(rewrite <-low;now rewrite <-testcode)). auto.
Qed.

Theorem layout_bounds j y z : j<n -> y<K -> z<K ->
  2*hub j z+1<2^w /\ 2*down j y+1<2^w.
Proof.
  intros. split.
  - apply dial;nia.
  - replace (down j y) with (2*(j*K+y)+0) by (unfold down;lia).
    apply dial;nia.
Qed.
Theorem hook child : n*K<child -> child<2^r*K ->
  safe A B D [] /\ 2*(2*(n*K))+1<2^w /\ 2*(2*child)+1<2^w.
Proof.
  intros. split;[apply separate;unfold A,B;simpl;auto;lia|].
  split;unfold w;rewrite !Nat.pow_add_r;unfold K in *;change (2^2) with 4;nia.
Qed.
Definition atAddress (y p:nat) (final_row:bool) :=
  literal 0 w (4*(if final_row then n*K else y)+2+p) ++
  (if final_row then [] else literal room d y).
Lemma reading_test y p final_row s : y<K -> p<2 ->
  (check s (atAddress y p final_row)=true <->
    read 0 w s=4*(if final_row then n*K else y)+2+p /\ (final_row=true \/ read room d s=y)).
Proof.
  intros hy hp. unfold atAddress,check. rewrite forallb_app,andb_true_iff.
  assert (small:4*(if final_row then n*K else y)+2+p<2^w).
  { unfold w;rewrite !Nat.pow_add_r;change (2^2) with 4.
    unfold K in *. destruct final_row;nia. }
  rewrite <-guarded by exact small. destruct final_row;[simpl;tauto|].
  rewrite <-guarded by exact hy. unfold check;intuition congruence.
Qed.
Lemma reading_safe y p final_row : apart A B C O (atAddress y p final_row).
Proof.
  split.
  - apply separate;[unfold A;lia|unfold B;lia|].
    unfold atAddress. intros i hi. rewrite map_app,in_app_iff in hi.
    destruct hi as [lo|hi];[apply span in lo;lia|].
    destruct final_row;[inversion hi|]. apply span in hi. unfold room in hi. lia.
  - unfold C,O,B,A. intros i hi. simpl. rewrite !in_seq in *. lia.
Qed.
Definition bells:= (1,true)::literal (2+d) r n.
Theorem counter_test s :
  safe A B C bells /\ (check s bells=true <-> s 1=true /\ read (2+d) r s=n).
Proof.
  split.
  - apply separate;[unfold A;lia|unfold B;lia|].
    intros i hi. change (1=i \/ In i (map fst (literal (2+d) r n))) in hi.
    rewrite span in hi. unfold w;lia.
  - unfold bells,check. cbn [forallb fst snd]. rewrite andb_true_iff,Bool.eqb_true_iff.
    rewrite <-guarded by exact rows. reflexivity.
Qed.
Theorem repair : safe A B O [(0,true)].
Proof.
  apply separate;[unfold A;lia|unfold B;lia|].
  intros i hi. simpl in hi;unfold w;lia.
Qed.
End Layout.
Print Assumptions parent_ok.
Print Assumptions one_turn.
Print Assumptions layout_bounds.
Print Assumptions hook.
Print Assumptions reading_test.
Print Assumptions reading_safe.
Print Assumptions counter_test.
Print Assumptions repair.
