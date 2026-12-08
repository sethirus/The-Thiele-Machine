(* SCOPE NOTE: standalone proof scope. The certificate checker enumerates exactly the stated board moves and checks their successor labels. *)
(** The height-five folded tree with unary positions above its root.
    Certificate lookups are untrusted. Each successor's key and label
    are compared with the move computed here. *)
From Coq Require Import List Bool Arith NArith Lia.
Import ListNotations.
Module Stem.
Definition bit (i:nat) := N.shiftl 1 (N.of_nat i).
Definition cell d i := d * S d / 2 + i.
Definition triangle_row last d := map (fun i =>
  (bit (cell d i), if d =? last then 0%N
   else N.lor (bit (cell (S d) i)) (bit (cell (S d) (S i))))) (seq 0 (S d)).
Inductive scenario := OneMark | TwoMarks | Residue.
Definition budget trial := match trial with TwoMarks=>2 | _=>1 end.
Definition stem_length trial := match trial with OneMark=>31 | TwoMarks=>47 | Residue=>0 end.
Definition last_row trial := match trial with TwoMarks=>4 | _=>5 end.
Definition tree_size trial := cell (S(last_row trial)) 0.
Definition last_bit trial := bit (tree_size trial + stem_length trial - 1).
Definition vertices trial := let last := last_row trial in let base := tree_size trial in
 flat_map (triangle_row last) (seq 0 (S last)) ++
 map (fun j => (bit (base+j), bit (if j =? 0 then 0 else base+j-1))) (seq 0 (stem_length trial)).
Fixpoint positives (p:positive) : nat := match p with
 | xH => 1 | xO q => positives q | xI q => S (positives q) end.
Definition population (b:N) := match b with N0 => 0 | Npos p => positives p end.
Definition held board mask := negb (N.eqb (N.land board mask) 0).
Section Case.
Variable trial:scenario.
Definition board_size b := population (match trial with
 | Residue=>N.land b (N.pred (bit 21)) | _=>b end).
Definition successor b (v:N*N) := let d:=N.lxor b (fst v) in match trial with
 | Residue=>if held d 1 then N.lor d (bit 21) else d
 | _=>d end.
Definition forbidden b := match trial with
 | Residue=>held b (bit 21) && (board_size b <? 2)
 | _=>held b (last_bit trial) end.
Definition legal n board v :=
  let '(mask, guards) := v in
  let on := held board mask in
  let ready := match trial with
    | OneMark | Residue =>N.eqb (N.land board guards) guards
    | TwoMarks=>if N.eqb guards 0 then (n + (if on then 2 else 3) <=? 7)
                else N.eqb (N.land board guards) guards end in
  if on then Some (if ready then 0 else 1)
  else if (n <? 7) && ready then Some 0 else None.

Inductive play : N -> nat -> Prop :=
| empty : play 0 0
| toggle : forall b spent v cost, play b spent -> In v (vertices trial) ->
    legal (board_size b) b v = Some cost ->
    play (successor b v) (spent+cost).

Section Verification.
Variable size:nat.
Variable row:nat -> N * nat.
Variable find:N -> nat.
Definition listed b budget :=
  let i := find b in let '(key,c) := row i in
  (i <? size) && N.eqb b key && (c <=? budget).
Definition row_ok i :=
  let '(board,c) := row i in let n := board_size board in
  negb (forbidden board) && (n <=? 7) && (c <=? budget trial) &&
  forallb (fun v => match legal n board v with
   | None => true
   | Some a => if c+a <=? budget trial then listed (successor board v) (c+a) else true
   end) (vertices trial).
Fixpoint rows_ok n := match n with
 | 0 => true | S m => if row_ok m then rows_ok m else false end.
Definition check := listed 0 0 && rows_ok size.
Lemma every n : rows_ok n=true -> forall i,i<n -> row_ok i=true.
Proof.
 induction n;cbn;intros H i small;[lia|].
 destruct(row_ok n) eqn:R;try discriminate.
 destruct(Nat.eq_dec i n);[congruence|apply IHn;auto;lia].
Qed.
Lemma locate b budget : listed b budget=true ->
 exists i c, i<size /\ row i=(b,c) /\ c<=budget.
Proof.
 unfold listed;destruct(row(find b)) as [k c] eqn:R.
 rewrite !andb_true_iff, Nat.ltb_lt,N.eqb_eq,Nat.leb_le.
 intros [[small ->] cost];eauto 10.
Qed.
Theorem excludes_last : check=true -> forall b w,play b w -> w<=budget trial ->
 forbidden b=false.
Proof.
 unfold check;rewrite andb_true_iff;intros [start all].
 assert (inv:forall b w,play b w -> w<=budget trial -> exists i c,i<size /\ row i=(b,c) /\ c<=w).
 { intros b w P;induction P as [|b w v a P IH A step];intro bound.
   - now apply locate.
   - destruct(IH ltac:(lia)) as (i&c&small&R&cheap).
     pose proof(every _ all i small) as checkrow;unfold row_ok in checkrow;rewrite R in checkrow.
     apply andb_true_iff in checkrow as [_ edges];apply forallb_forall with (x:=v) in edges;auto.
     rewrite step in edges;replace (c+a<=?budget trial) with true in edges by (symmetry;apply Nat.leb_le;lia).
     apply locate in edges as (j&d&sm&rowj&price);exists j,d;repeat split;auto;lia. }
 intros b w P bound;destruct(inv b w P bound) as (i&c&small&R&_).
 pose proof(every _ all i small) as clear;unfold row_ok in clear;rewrite R in clear.
 repeat rewrite andb_true_iff in clear. apply negb_true_iff;tauto.
Qed.
End Verification.
End Case.
Corollary residue_two size row find : check Residue size row find=true ->
 forall b w,play Residue b w -> w<=1 -> held b (bit 21)=true -> 2<=board_size Residue b.
Proof.
 intros ok b w P K seen;pose proof(excludes_last Residue _ _ _ ok _ _ P K) as safe.
 cbn [forbidden] in safe;rewrite seen in safe;apply Nat.ltb_ge;exact safe.
Qed.
End Stem.
Print Assumptions Stem.excludes_last.
