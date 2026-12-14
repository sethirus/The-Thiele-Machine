(** A final paid lift either locks the foot or leaves the strip inside
    the six-penny invariant. The latter cannot get past position 63. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll LongBoard Shared Two Double StepProof Footprint StripLock SixStrip SixLaw SixForward Carry BridgeSix Jump.
Import ListNotations TriangleFive.

Definition ready C := SixForward.safe C \/ (fits C /\ bounded 164 C).

Lemma finish_free C ms w D : gplay graph 7 C ms w D -> length C<=7 -> w=0 ->
 ready C -> ready D.
Proof.
 induction 1 as [|C m B a ms w D H G IH];auto.
 intros L Z K;apply IH;[inversion H;subst;try pose proof (del_length_le v C);simpl;lia|lia|].
 assert (a=0) by lia;subst a.
 destruct (Bool.bool_dec (reads 0 (flags (StripLock.bottom C) cells) two0) true) as [A|A].
 - left;exact (SixForward.safe_step _ _ _ H L A).
 - assert (U:~SixForward.safe C) by exact A.
   destruct K as [K|[X Y]];[tauto|right;split].
   + exact (SixForward.forward _ _ _ H L U X).
   + exact (under 164 _ _ _ _ ltac:(lia) Y (no_high _ X) H).
Qed.

Lemma under_three (pick:nat->diagram) :
 (forall i,i<=2 -> stable (pick i)=true) ->
 (forall i,i<2 -> discard (pick i) (pick (S i))=true) ->
 (forall j,j<=2 -> follow 0 true (pick j)=Leaf false) ->
 (forall j C v,j<=2 -> length C<=7 -> admits (pick j) C -> bounded 147 C -> In v C ->
   fits (del v C) \/ SixForward.safe (del v C)) ->
 forall C ms w D, gplay graph 7 C ms w D -> length C<=7 -> bounded 147 C ->
 forall i,i+w<=3 -> i<=2 -> admits (pick i) C -> ready D \/ bounded 147 D.
Proof.
 intros keep charge absent lift C ms w D G.
 induction G as [C|C m B a ms w D H G IH];intros L U i K J A;auto.
 assert (T:length B<=7) by (inversion H;subst;try pose proof (del_length_le v C);simpl;lia).
 assert (N:~In 146 C).
 { change (reads 0 (flags C (146::tl cells)) (pick i)=true) in A.
   eapply excludes_head;[exact (absent i J)|exact A]. }
 pose proof (under 147 _ _ _ _ ltac:(lia) U N H) as Y.
 destruct a.
 - apply (IH T Y i ltac:(lia) J (zero _ _ _ _ (keep i J) H L A)).
 - inversion H as [| |X v V O];subst.
   destruct (le_dec 2 i) as [last|early].
   + left;eapply finish_free;[exact G|exact T|lia|].
     destruct (lift i C v J L A U V) as [F|F];[right;split;auto|left;exact F].
     intros x I;specialize (Y _ I);lia.
   + destruct (in_dec Nat.eq_dec v cells) as [X|X].
     * apply (IH T Y (S i) ltac:(lia) ltac:(lia)).
       eapply paid;[apply charge;lia|exact X|auto|auto|auto].
     * apply (IH T Y i ltac:(lia) J).
       unfold admits;rewrite (outside_on cells _ _ v X (lift_member C v));auto.
Qed.

Theorem checked64 :
 (forall j C v,j<=2 -> length C<=7 -> admits (layers j) C -> bounded 147 C -> In v C ->
   fits (del v C) \/ SixForward.safe (del v C)) ->
 forall C ms w v,
 gplay graph 7 [] ms w C -> w<=3 -> 163<=v -> In v C ->
 forall ns D, gplay graph 8 C ns 0 D -> up D.
Proof.
 intros third C ms w v G K V I ns D R.
 assert (pre:ready C \/ bounded 147 C).
 { refine (under_three layers _ _ _ _ [] ms w C G (Nat.le_0_l _) ltac:(intros y []) 0 K ltac:(lia) Jump.bottom).
   - intros [|[|[|i]]] H;[exact stable0|exact stable1|exact stable2|lia].
   - intros [|[|i]] H;[exact discard0|exact discard1|lia].
   - exact none.
   - exact third. }
 destruct pre as [[A|[F U]]|U].
 - eapply trapped;[exact stable0|exact R|auto|exists v;split;auto;lia| |auto].
   pose proof (LastPennyFloor.segment_end_space _ _ _ _ _ _ G (Nat.le_0_l _));lia.
 - specialize (U _ I);apply no_high in F. exfalso;apply F;replace 163 with v by lia;auto.
 - specialize (U _ I);lia.
Qed.
