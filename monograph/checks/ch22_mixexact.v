(* SCOPE NOTE: standalone proof scope. A short check written beside the book: it states its own game and conditions as hypotheses and uses only the Coq standard library, so it does not import the foundation chain. *)
(* Chapter twenty-two: the wall of the mixing machine. Registers hold sums of answers. With S >= 2 registers
   and M >= 1 erasures no answer past 2^S - 1 + (M+1) 2^(S-2) is ever whole; with none, none past 2^S - 1.
   And a run gets there, so that is exactly how far the machine goes. One register is done apart, at the end. *)

(* The registers number s + 2 throughout, so S = s + 2 and 2^(S-2) = 2^s. A vector is a binary number and
   square k is its bit k. Square 0 is never asked for; it is counted among the free squares. *)

From Coq Require Import NArith List Lia Bool Arith PeanoNat Sorted Permutation.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* Part 1. Vectors as binary numbers: square k is bit k.              *)
(* ------------------------------------------------------------------ *)

(* Vectors over the field of two elements are binary numbers; square k is bit k. *)
Definition tb (v : N) (k : nat) : bool := N.testbit v (N.of_nat k).
Definition e (k : nat) : N := N.shiftl 1 (N.of_nat k).
Definition lead (v : N) : nat := N.to_nat (N.log2 v).
(* The squares lo, lo+1, ..., lo+len-1. *)
Definition iv (lo len : nat) : N := N.shiftl (N.ones (N.of_nat len)) (N.of_nat lo).

Lemma vext : forall a b, (forall k, tb a k = tb b k) -> a = b.
Proof.
  intros a b H. apply N.bits_inj. intro n. specialize (H (N.to_nat n)).
  unfold tb in H. rewrite N2Nat.id in H. exact H.
Qed.

Lemma tb_0 : forall k, tb 0 k = false.
Proof. intro k. unfold tb. apply N.bits_0. Qed.

Lemma tb_xor : forall a b k, tb (N.lxor a b) k = xorb (tb a k) (tb b k).
Proof. intros. unfold tb. apply N.lxor_spec. Qed.

Lemma tb_ldiff : forall a b k, tb (N.ldiff a b) k = tb a k && negb (tb b k).
Proof. intros. unfold tb. apply N.ldiff_spec. Qed.

Lemma tb_land : forall a b k, tb (N.land a b) k = tb a k && tb b k.
Proof. intros. unfold tb. apply N.land_spec. Qed.

Lemma tb_lor : forall a b k, tb (N.lor a b) k = tb a k || tb b k.
Proof. intros. unfold tb. apply N.lor_spec. Qed.

Lemma tb_e : forall k j, tb (e k) j = Nat.eqb j k.
Proof.
  intros k j. unfold tb, e. destruct (Nat.eqb_spec j k) as [->|Hne].
  - rewrite N.shiftl_spec_high by lia. rewrite N.sub_diag. reflexivity.
  - destruct (Nat.lt_ge_cases j k) as [Hlt|Hge].
    + apply N.shiftl_spec_low. lia.
    + rewrite N.shiftl_spec_high by lia.
      replace (N.of_nat j - N.of_nat k)%N with (N.succ (N.of_nat (j - k - 1))) by lia.
      apply N.bits_above_log2. simpl. lia.
Qed.

Lemma tb_iv : forall lo len k, tb (iv lo len) k = (lo <=? k) && (k <? lo + len).
Proof.
  intros lo len k. unfold tb, iv.
  destruct (Nat.leb_spec lo k) as [Hle|Hlt]; simpl.
  - rewrite N.shiftl_spec_high by lia.
    destruct (Nat.ltb_spec k (lo + len)) as [H1|H1].
    + apply N.ones_spec_low. lia.
    + apply N.ones_spec_high. lia.
  - apply N.shiftl_spec_low. lia.
Qed.

Lemma lead_bit : forall v, v <> 0%N -> tb v (lead v) = true.
Proof.
  intros v Hv. unfold tb, lead. rewrite N2Nat.id. apply N.bit_log2. exact Hv.
Qed.

Lemma tb_above : forall v k, lead v < k -> tb v k = false.
Proof.
  intros v k H. unfold tb. apply N.bits_above_log2. unfold lead in H. lia.
Qed.

Lemma lead_max : forall v k, tb v k = true -> k <= lead v.
Proof.
  intros v k H. destruct (Nat.le_gt_cases k (lead v)) as [|Hgt]; [assumption|].
  rewrite tb_above in H by assumption. discriminate.
Qed.

Lemma tb_nonzero : forall v k, tb v k = true -> v <> 0%N.
Proof. intros v k H ->. rewrite tb_0 in H. discriminate. Qed.

Lemma lead_unique : forall v k, tb v k = true -> (forall j, k < j -> tb v j = false) -> lead v = k.
Proof.
  intros v k Hk Habove. pose proof (lead_max v k Hk) as H1.
  destruct (Nat.eq_dec (lead v) k) as [|Hne]; [assumption|].
  assert (Hlt : k < lead v) by lia.
  specialize (Habove (lead v) Hlt). rewrite (lead_bit v (tb_nonzero v k Hk)) in Habove. discriminate.
Qed.

Lemma lead_e : forall k, lead (e k) = k.
Proof.
  intro k. apply lead_unique.
  - rewrite tb_e. apply Nat.eqb_refl.
  - intros j Hj. rewrite tb_e. apply Nat.eqb_neq. lia.
Qed.

Lemma e_nonzero : forall k, e k <> 0%N.
Proof. intro k. apply (tb_nonzero _ k). rewrite tb_e. apply Nat.eqb_refl. Qed.

Lemma zero_no_bits : forall v, (forall k, tb v k = false) -> v = 0%N.
Proof. intros v H. apply vext. intro k. rewrite H, tb_0. reflexivity. Qed.

Lemma xor_cancel : forall a b, N.lxor (N.lxor a b) b = a.
Proof. intros. rewrite N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_r. reflexivity. Qed.

Lemma xor_cancel_l : forall a b, N.lxor b (N.lxor b a) = a.
Proof. intros. rewrite <- N.lxor_assoc, N.lxor_nilpotent, N.lxor_0_l. reflexivity. Qed.

Lemma xor_eq_0 : forall a b, N.lxor a b = 0%N -> a = b.
Proof. intros a b H. apply N.lxor_eq. exact H. Qed.

#[global] Hint Rewrite tb_0 tb_xor tb_ldiff tb_land tb_lor tb_e tb_iv : tbdb.
Ltac tbs := autorewrite with tbdb in *.

(* ------------------------------------------------------------------ *)
(* Part 2. Boards as lists in a standard form, one list for each set of sums. *)
(* ------------------------------------------------------------------ *)

(* Sums of vectors from a list. *)
Inductive span (B : list N) : N -> Prop :=
| span_0 : span B 0%N
| span_x : forall b v, In b B -> span B v -> span B (N.lxor b v).

Ltac xsolve :=
  apply vext; intro; tbs;
  repeat match goal with |- context [tb ?a ?k] => destruct (tb a k) end; reflexivity.

Lemma span_in : forall B b, In b B -> span B b.
Proof. intros B b H. rewrite <- (N.lxor_0_r b). apply span_x; [exact H | apply span_0]. Qed.

Lemma span_xor : forall B a b, span B a -> span B b -> span B (N.lxor a b).
Proof.
  intros B a b Ha Hb. induction Ha as [|c v Hc Hv IH].
  - rewrite N.lxor_0_l. exact Hb.
  - rewrite N.lxor_assoc. apply span_x; assumption.
Qed.

Lemma span_incl : forall A B v, (forall x, In x A -> span B x) -> span A v -> span B v.
Proof.
  intros A B v H Hv. induction Hv as [|c v Hc Hv IH]; [apply span_0|].
  apply span_xor; [apply H; exact Hc | exact IH].
Qed.

Lemma span_mono : forall A B v, incl A B -> span A v -> span B v.
Proof. intros A B v H. apply span_incl. intros x Hx. apply span_in, H, Hx. Qed.

Lemma span_nil : forall v, span [] v -> v = 0%N.
Proof. intros v H. induction H as [|c v Hc]; [reflexivity | destruct Hc]. Qed.

Lemma span_cons : forall b B v, span (b :: B) v <-> span B v \/ span B (N.lxor v b).
Proof.
  intros b B v. split.
  - intro H. induction H as [|c w Hc Hw IH].
    + left. apply span_0.
    + destruct Hc as [<-|Hc].
      * destruct IH as [IH|IH].
        -- right. replace (N.lxor (N.lxor b w) b) with w by xsolve. exact IH.
        -- left. rewrite N.lxor_comm. exact IH.
      * destruct IH as [IH|IH].
        -- left. apply span_x; assumption.
        -- right. rewrite N.lxor_assoc. apply span_x; assumption.
  - intros [H|H].
    + eapply span_mono; [|exact H]. intros x Hx. right. exact Hx.
    + replace v with (N.lxor b (N.lxor v b)) by xsolve.
      apply span_x; [left; reflexivity|]. eapply span_mono; [|exact H]. intros x Hx. right. exact Hx.
Qed.

Lemma span_shift : forall B a b, span B b -> (span B (N.lxor a b) <-> span B a).
Proof.
  intros B a b Hb. split; intro H.
  - replace a with (N.lxor (N.lxor a b) b) by xsolve. apply span_xor; assumption.
  - apply span_xor; assumption.
Qed.

Lemma span_bit_false : forall B k v, (forall c, In c B -> tb c k = false) -> span B v -> tb v k = false.
Proof.
  intros B k v H Hv. induction Hv as [|c w Hc Hw IH]; tbs; [reflexivity|].
  rewrite (H c Hc), IH. reflexivity.
Qed.

Definition sub (X Y : list N) : Prop := forall v, span X v -> span Y v.
Definition same (X Y : list N) : Prop := forall v, span X v <-> span Y v.

(* A canonical list: leading squares strictly falling, no zero, every vector clear of the others' leading squares. *)
Definition gt_lead (x y : N) : Prop := lead y < lead x.
Definition canonical (B : list N) : Prop :=
  StronglySorted gt_lead B /\ (forall b, In b B -> b <> 0%N) /\
  (forall b c, In b B -> In c B -> b <> c -> tb b (lead c) = false).

Lemma canonical_nil : canonical [].
Proof. repeat split; [constructor | intros b [] | intros b c []]. Qed.

Lemma canonical_tl : forall b B, canonical (b :: B) -> canonical B.
Proof.
  intros b B (Hs & Hn & Hr). repeat split.
  - inversion Hs; assumption.
  - intros c Hc. apply Hn. right. exact Hc.
  - intros c d Hc Hd. apply Hr; right; assumption.
Qed.

Lemma canonical_hd : forall b B, canonical (b :: B) ->
  b <> 0%N /\ forall c, In c B -> lead c < lead b /\ tb b (lead c) = false /\ tb c (lead b) = false.
Proof.
  intros b B (Hs & Hn & Hr). split; [apply Hn; left; reflexivity|].
  intros c Hc. inversion Hs as [|? ? Hs' Hall]; subst.
  rewrite Forall_forall in Hall. pose proof (Hall c Hc) as Hlt. unfold gt_lead in Hlt.
  assert (b <> c) by (intros ->; lia).
  repeat split; [exact Hlt | apply Hr; simpl; auto | apply tb_above; exact Hlt].
Qed.

Lemma span_tl_bit : forall b B v, canonical (b :: B) -> span B v -> forall k, lead b <= k -> tb v k = false.
Proof.
  intros b B v Hc Hv k Hk. apply (span_bit_false B k v); [|exact Hv].
  intros c Hin. apply tb_above. destruct (canonical_hd b B Hc) as [_ H]. destruct (H c Hin) as [Hlt _]. lia.
Qed.

Lemma span_hd_split : forall b B v, canonical (b :: B) ->
  (span B v <-> span (b :: B) v /\ tb v (lead b) = false).
Proof.
  intros b B v Hc. split.
  - intro H. split; [apply span_cons; left; exact H | apply (span_tl_bit b B v Hc H); lia].
  - intros [H Hbit]. apply span_cons in H. destruct H as [H|H]; [exact H|].
    pose proof (span_tl_bit b B _ Hc H (lead b) (Nat.le_refl _)) as Hx. tbs.
    rewrite Hbit, (lead_bit b (proj1 (canonical_hd b B Hc))) in Hx. discriminate.
Qed.

Lemma span_top_bound : forall B v k, canonical B -> span B v -> tb v k = true ->
  exists b, In b B /\ k <= lead b.
Proof.
  intros B v k Hc Hv Hk. induction B as [|b B IH].
  - apply span_nil in Hv. subst. tbs. discriminate.
  - exists b. split; [left; reflexivity|]. destruct (Nat.le_gt_cases k (lead b)) as [|Hgt]; [assumption|].
    exfalso. apply span_cons in Hv. destruct Hv as [Hv|Hv].
    + rewrite (span_tl_bit b B v Hc Hv k) in Hk by lia. discriminate.
    + pose proof (span_tl_bit b B _ Hc Hv k) as Hx. tbs. rewrite Hk, (tb_above b k Hgt) in Hx.
      specialize (Hx ltac:(lia)). discriminate.
Qed.

Lemma leadspan : forall B w, canonical B -> span B w -> w <> 0%N -> exists c, In c B /\ lead w = lead c.
Proof.
  induction B as [|b B IH]; intros w Hc Hw Hne.
  - apply span_nil in Hw. contradiction.
  - apply span_cons in Hw. destruct Hw as [Hw|Hw].
    + destruct (IH w (canonical_tl b B Hc) Hw Hne) as (c & Hin & Heq). exists c. split; [right; exact Hin | exact Heq].
    + exists b. split; [left; reflexivity|]. apply lead_unique.
      * pose proof (span_tl_bit b B _ Hc Hw (lead b) (Nat.le_refl _)) as Hx. tbs.
        rewrite (lead_bit b (proj1 (canonical_hd b B Hc))) in Hx. destruct (tb w (lead b)); [reflexivity | discriminate].
      * intros j Hj. pose proof (span_tl_bit b B _ Hc Hw j ltac:(lia)) as Hx. tbs.
        rewrite (tb_above b j Hj) in Hx. destruct (tb w j); [discriminate | reflexivity].
Qed.

Lemma no_leads_zero : forall B w, canonical B -> span B w -> (forall c, In c B -> tb w (lead c) = false) -> w = 0%N.
Proof.
  intros B w Hc Hw H. destruct (N.eq_dec w 0) as [|Hne]; [assumption|].
  destruct (leadspan B w Hc Hw Hne) as (c & Hin & Heq).
  specialize (H c Hin). rewrite <- Heq, (lead_bit w Hne) in H. discriminate.
Qed.

(* Reducing a vector by a list: clear the leading square of each member in turn. *)
Fixpoint red (B : list N) (v : N) : N :=
  match B with
  | [] => v
  | b :: B' => red B' (if tb v (lead b) then N.lxor v b else v)
  end.

Lemma red_span : forall B v, span B (N.lxor v (red B v)).
Proof.
  induction B as [|b B IH]; intro v; simpl.
  - rewrite N.lxor_nilpotent. apply span_0.
  - destruct (tb v (lead b)).
    + replace (N.lxor v (red B (N.lxor v b))) with (N.lxor b (N.lxor (N.lxor v b) (red B (N.lxor v b)))) by xsolve.
      apply span_x; [left; reflexivity|]. eapply span_mono; [|apply IH]. intros x Hx; right; exact Hx.
    + eapply span_mono; [|apply IH]. intros x Hx; right; exact Hx.
Qed.

Lemma red_bit_keep : forall B v k, (forall c, In c B -> tb c k = false) -> tb (red B v) k = tb v k.
Proof.
  induction B as [|b B IH]; intros v k H; simpl; [reflexivity|].
  rewrite IH by (intros c Hc; apply H; right; exact Hc).
  destruct (tb v (lead b)); [|reflexivity]. tbs. rewrite (H b (or_introl eq_refl)). apply xorb_false_r.
Qed.

Lemma red_noleads : forall B v c, canonical B -> In c B -> tb (red B v) (lead c) = false.
Proof.
  induction B as [|b B IH]; intros v c Hc Hin; [destruct Hin|]. simpl.
  destruct Hin as [<-|Hin].
  - rewrite red_bit_keep.
    + destruct (tb v (lead b)) eqn:E; [|exact E]. tbs. rewrite E, (lead_bit b (proj1 (canonical_hd b B Hc))). reflexivity.
    + intros c Hin. apply (canonical_hd b B Hc). exact Hin.
  - apply IH; [apply (canonical_tl b B Hc) | exact Hin].
Qed.

Lemma red_in_span : forall B v, canonical B -> span B v -> red B v = 0%N.
Proof.
  intros B v Hc Hv. apply (no_leads_zero B); [exact Hc | | intros c Hin; apply red_noleads; assumption].
  replace (red B v) with (N.lxor v (N.lxor v (red B v))) by xsolve.
  apply span_xor; [exact Hv | apply red_span].
Qed.

Lemma red_zero_span : forall B v, red B v = 0%N -> span B v.
Proof. intros B v H. pose proof (red_span B v) as Hs. rewrite H, N.lxor_0_r in Hs. exact Hs. Qed.

Lemma span_dec : forall B v, canonical B -> {span B v} + {~ span B v}.
Proof.
  intros B v Hc. destruct (N.eq_dec (red B v) 0) as [E|E].
  - left. apply red_zero_span. exact E.
  - right. intro H. apply E. apply red_in_span; assumption.
Qed.

(* Putting one more vector into a canonical list. *)
Fixpoint place (r : N) (B : list N) : list N :=
  match B with
  | [] => [r]
  | b :: B' => if lead b <? lead r then r :: b :: B' else b :: place r B'
  end.
Definition fix1 (r b : N) : N := if tb b (lead r) then N.lxor b r else b.
Definition ins (v : N) (B : list N) : list N :=
  let r := red B v in if N.eqb r 0 then B else place r (map (fix1 r) B).

Lemma place_in : forall r B x, In x (place r B) <-> x = r \/ In x B.
Proof.
  induction B as [|b B IH]; intro x; simpl.
  - split; [intros [<-|[]]; auto | intros [->|[]]; auto].
  - destruct (lead b <? lead r); simpl.
    + split; [intros [<-|H]; auto | intros [->|H]; auto].
    + rewrite IH. split; [intros [H|[H|H]]; auto | intros [H|[H|H]]; auto].
Qed.

Lemma length_place : forall r B, length (place r B) = S (length B).
Proof.
  induction B as [|b B IH]; simpl; [reflexivity|].
  destruct (lead b <? lead r); simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma place_sorted : forall r B, StronglySorted gt_lead B -> (forall c, In c B -> lead c <> lead r) ->
  StronglySorted gt_lead (place r B).
Proof.
  induction B as [|b B IH]; intros Hs Hne; simpl.
  - constructor; constructor.
  - inversion Hs as [|? ? Hs' Hall]; subst. rewrite Forall_forall in Hall.
    destruct (Nat.ltb_spec (lead b) (lead r)) as [Hlt|Hge].
    + constructor; [exact Hs|]. rewrite Forall_forall. intros c [<-|Hc]; unfold gt_lead; [exact Hlt|].
      specialize (Hall c Hc). unfold gt_lead in Hall. lia.
    + constructor.
      * apply IH; [exact Hs' | intros c Hc; apply Hne; right; exact Hc].
      * rewrite Forall_forall. intros c Hc. apply place_in in Hc. destruct Hc as [->|Hc].
        -- unfold gt_lead. specialize (Hne b (or_introl eq_refl)). lia.
        -- apply Hall. exact Hc.
Qed.

Lemma map_sorted_key : forall (g : N -> N) B, (forall x, In x B -> lead (g x) = lead x) ->
  StronglySorted gt_lead B -> StronglySorted gt_lead (map g B).
Proof.
  induction B as [|b B IH]; intros Hk Hs; simpl; [constructor|].
  inversion Hs as [|? ? Hs' Hall]; subst. rewrite Forall_forall in Hall. constructor.
  - apply IH; [intros x Hx; apply Hk; right; exact Hx | exact Hs'].
  - rewrite Forall_forall. intros y Hy. apply in_map_iff in Hy. destruct Hy as (x & <- & Hx).
    unfold gt_lead. rewrite (Hk x (or_intror Hx)), (Hk b (or_introl eq_refl)). apply Hall. exact Hx.
Qed.

Lemma fix1_facts : forall B r c, canonical B -> r <> 0%N -> (forall d, In d B -> tb r (lead d) = false) -> In c B ->
  lead (fix1 r c) = lead c /\ fix1 r c <> 0%N /\ tb (fix1 r c) (lead r) = false /\
  (forall d, In d B -> d <> c -> tb (fix1 r c) (lead d) = false).
Proof.
  intros B r c (Hs & Hn & Hr) Hr0 Hnl Hin. unfold fix1.
  pose proof (Hn c Hin) as Hc0. pose proof (lead_bit c Hc0) as Hcl. pose proof (lead_bit r Hr0) as Hrl.
  destruct (tb c (lead r)) eqn:E.
  - assert (Hlt : lead r < lead c).
    { pose proof (lead_max c (lead r) E). assert (lead r <> lead c) by (intro Heq; rewrite Heq, (Hnl c Hin) in Hrl; discriminate). lia. }
    assert (Hlead : lead (N.lxor c r) = lead c).
    { apply lead_unique.
      - tbs. rewrite Hcl, (Hnl c Hin). reflexivity.
      - intros j Hj. tbs. rewrite (tb_above c j Hj), (tb_above r j) by lia. reflexivity. }
    repeat split.
    + exact Hlead.
    + apply (tb_nonzero _ (lead c)). tbs. rewrite Hcl, (Hnl c Hin). reflexivity.
    + tbs. rewrite E, Hrl. reflexivity.
    + intros d Hd Hne. tbs. rewrite (Hr c d Hin Hd (not_eq_sym Hne)), (Hnl d Hd). reflexivity.
  - repeat split; [exact Hc0 | exact E | intros d Hd Hne; apply Hr; auto].
Qed.

Lemma canonical_ins : forall v B, canonical B -> canonical (ins v B).
Proof.
  intros v B Hc. unfold ins. destruct (N.eqb_spec (red B v) 0) as [E|E]; [exact Hc|].
  set (r := red B v) in *.
  assert (Hnl : forall d, In d B -> tb r (lead d) = false) by (intros d Hd; apply red_noleads; assumption).
  pose proof (fun c Hin => fix1_facts B r c Hc E Hnl Hin) as HF.
  destruct Hc as (Hs & Hn & Hr). repeat split.
  - apply place_sorted.
    + apply map_sorted_key; [|exact Hs]. intros x Hx. apply (HF x Hx).
    + intros c Hc. apply in_map_iff in Hc. destruct Hc as (x & <- & Hx).
      destruct (HF x Hx) as (Hl & _). rewrite Hl. intro Heq.
      specialize (Hnl x Hx). rewrite Heq, (lead_bit r E) in Hnl. discriminate.
  - intros b Hb. apply place_in in Hb. destruct Hb as [->|Hb]; [exact E|].
    apply in_map_iff in Hb. destruct Hb as (x & <- & Hx). apply (HF x Hx).
  - intros b c Hb Hc' Hne. apply place_in in Hb. apply place_in in Hc'.
    destruct Hb as [->|Hb]; destruct Hc' as [->|Hc'].
    + congruence.
    + apply in_map_iff in Hc'. destruct Hc' as (x & <- & Hx). destruct (HF x Hx) as (Hl & _). rewrite Hl. apply Hnl. exact Hx.
    + apply in_map_iff in Hb. destruct Hb as (x & <- & Hx). destruct (HF x Hx) as (_ & _ & H3 & _). exact H3.
    + apply in_map_iff in Hb. destruct Hb as (x & <- & Hx). apply in_map_iff in Hc'. destruct Hc' as (y & <- & Hy).
      destruct (HF y Hy) as (Hl & _). rewrite Hl. destruct (HF x Hx) as (_ & _ & _ & H4). apply H4; [exact Hy|]. intros ->. apply Hne. reflexivity.
Qed.

Lemma span_ins : forall v B w, span (ins v B) w <-> span B w \/ span B (N.lxor w v).
Proof.
  intros v B w. unfold ins. pose proof (red_span B v) as Hred.
  destruct (N.eqb_spec (red B v) 0) as [E|E].
  - rewrite E, N.lxor_0_r in Hred. split; [intro H; left; exact H|].
    intros [H|H]; [exact H|]. apply (span_shift B w v Hred). exact H.
  - set (r := red B v) in *.
    assert (H1 : span (place r (map (fix1 r) B)) w <-> span (r :: B) w).
    { split; apply span_incl; intros x Hx.
      - apply place_in in Hx. destruct Hx as [->|Hx]; [apply span_in; left; reflexivity|].
        apply in_map_iff in Hx. destruct Hx as (c & <- & Hc). unfold fix1. destruct (tb c (lead r)).
        + apply span_xor; apply span_in; simpl; auto.
        + apply span_in. right. exact Hc.
      - destruct Hx as [<-|Hx]; [apply span_in, place_in; left; reflexivity|].
        assert (Hf : span (place r (map (fix1 r) B)) (fix1 r x)) by (apply span_in, place_in; right; apply in_map; exact Hx).
        unfold fix1 in Hf. destruct (tb x (lead r)); [|exact Hf].
        replace x with (N.lxor (N.lxor x r) r) by xsolve. apply span_xor; [exact Hf|].
        apply span_in, place_in. left. reflexivity. }
    rewrite H1, span_cons. split; intros [H|H]; auto; right.
    + replace (N.lxor w v) with (N.lxor (N.lxor w r) (N.lxor v r)) by xsolve. apply span_xor; assumption.
    + replace (N.lxor w r) with (N.lxor (N.lxor w v) (N.lxor v r)) by xsolve. apply span_xor; assumption.
Qed.

Lemma ins_in_span : forall v B, canonical B -> span B v -> ins v B = B.
Proof. intros v B Hc Hv. unfold ins. rewrite (red_in_span B v Hc Hv). reflexivity. Qed.

Lemma length_ins_out : forall v B, canonical B -> ~ span B v -> length (ins v B) = S (length B).
Proof.
  intros v B Hc Hv. unfold ins. destruct (N.eqb_spec (red B v) 0) as [E|E].
  - exfalso. apply Hv, red_zero_span, E.
  - rewrite length_place, map_length. reflexivity.
Qed.

Lemma length_ins_le : forall v B, length (ins v B) <= S (length B).
Proof.
  intros v B. unfold ins. destruct (N.eqb (red B v) 0); [lia|]. rewrite length_place, map_length. lia.
Qed.

Lemma length_ins_ge : forall v B, length B <= length (ins v B).
Proof.
  intros v B. unfold ins. destruct (N.eqb (red B v) 0); [lia|]. rewrite length_place, map_length. lia.
Qed.

Definition canon (L : list N) : list N := fold_right ins [] L.

Lemma canonical_canon : forall L, canonical (canon L).
Proof. induction L as [|a L IH]; simpl; [apply canonical_nil | apply canonical_ins; exact IH]. Qed.

Lemma span_canon : forall L w, span (canon L) w <-> span L w.
Proof.
  induction L as [|a L IH]; intro w; simpl; [reflexivity|].
  rewrite span_ins, span_cons, !IH. reflexivity.
Qed.

Lemma length_canon : forall L, length (canon L) <= length L.
Proof. induction L as [|a L IH]; simpl; [lia|]. pose proof (length_ins_le a (canon L)). lia. Qed.

(* Two canonical lists with the same sums are the same list. *)
Lemma sp_ext : forall X Y, canonical X -> canonical Y -> same X Y -> X = Y.
Proof.
  induction X as [|b X IH]; intros Y HX HY Hs.
  - destruct Y as [|c Y]; [reflexivity|]. exfalso.
    apply (proj1 (canonical_hd c Y HY)). apply span_nil, Hs, span_in. left; reflexivity.
  - destruct Y as [|c Y].
    + exfalso. apply (proj1 (canonical_hd b X HX)). apply span_nil, Hs, span_in. left; reflexivity.
    + pose proof (proj1 (canonical_hd b X HX)) as Hb0. pose proof (proj1 (canonical_hd c Y HY)) as Hc0.
      assert (Hbc : lead b = lead c).
      { assert (H1 : lead b <= lead c).
        { destruct (span_top_bound (c :: Y) b (lead b) HY) as (d & Hd & Hle).
          - apply Hs, span_in. left; reflexivity.
          - apply lead_bit, Hb0.
          - destruct Hd as [<-|Hd]; [exact Hle|]. destruct (proj2 (canonical_hd c Y HY) d Hd) as [Hlt _]. lia. }
        assert (H2 : lead c <= lead b).
        { destruct (span_top_bound (b :: X) c (lead c) HX) as (d & Hd & Hle).
          - apply Hs, span_in. left; reflexivity.
          - apply lead_bit, Hc0.
          - destruct Hd as [<-|Hd]; [exact Hle|]. destruct (proj2 (canonical_hd b X HX) d Hd) as [Hlt _]. lia. }
        lia. }
      assert (HXY : X = Y).
      { apply IH; [apply (canonical_tl b X HX) | apply (canonical_tl c Y HY)|].
        intro v. rewrite (span_hd_split b X v HX), (span_hd_split c Y v HY), Hbc, (Hs v). reflexivity. }
      subst Y. f_equal.
      assert (Hd : span X (N.lxor b c)).
      { assert (Hb : span (c :: X) b) by (apply Hs, span_in; left; reflexivity).
        apply span_cons in Hb. destruct Hb as [Hb|Hb]; [|exact Hb].
        pose proof (span_tl_bit c X b HY Hb (lead c) (Nat.le_refl _)) as Hx.
        rewrite <- Hbc, (lead_bit b Hb0) in Hx. discriminate. }
      apply xor_eq_0. apply (no_leads_zero X); [apply (canonical_tl b X HX) | exact Hd|].
      intros d Hd'. tbs.
      destruct (proj2 (canonical_hd b X HX) d Hd') as (_ & H1 & _).
      destruct (proj2 (canonical_hd c X HY) d Hd') as (_ & H2 & _).
      rewrite H1, H2. reflexivity.
Qed.

(* The image of a canonical list under a linear map, made canonical again. *)
Definition linear (g : N -> N) : Prop := g 0%N = 0%N /\ forall a b, g (N.lxor a b) = N.lxor (g a) (g b).
Definition lmap (g : N -> N) (X : list N) : list N := canon (map g X).

Lemma span_map : forall g X w, linear g -> (span (map g X) w <-> exists x, span X x /\ w = g x).
Proof.
  intros g X w [Hg0 Hgx]. split.
  - intro H. induction H as [|b v Hb Hv IH].
    + exists 0%N. split; [apply span_0 | symmetry; exact Hg0].
    + apply in_map_iff in Hb. destruct Hb as (x0 & <- & Hx0). destruct IH as (x1 & Hx1 & ->).
      exists (N.lxor x0 x1). split; [apply span_x; assumption | rewrite Hgx; reflexivity].
  - intros (x & Hx & ->). induction Hx as [|b v Hb Hv IH].
    + rewrite Hg0. apply span_0.
    + rewrite Hgx. apply span_x; [apply in_map; exact Hb | exact IH].
Qed.

Lemma span_lmap : forall g X w, linear g -> (span (lmap g X) w <-> exists x, span X x /\ w = g x).
Proof. intros g X w Hg. unfold lmap. rewrite span_canon. apply span_map. exact Hg. Qed.

Lemma canonical_lmap : forall g X, canonical (lmap g X).
Proof. intros. apply canonical_canon. Qed.

Lemma length_lmap : forall g X, length (lmap g X) <= length X.
Proof. intros g X. unfold lmap. pose proof (length_canon (map g X)). rewrite map_length in H. exact H. Qed.

Lemma linear_ldiff : forall T, linear (fun v => N.ldiff v T).
Proof. intro T. split; [apply N.ldiff_0_l | intros a b; xsolve]. Qed.

Lemma linear_land : forall K, linear (fun v => N.land v K).
Proof. intro K. split; [apply N.land_0_l | intros a b; xsolve]. Qed.

(* The farthest square a canonical list touches. *)
Definition top (X : list N) : nat := match X with [] => 0 | b :: _ => lead b end.
Definition touch (X : list N) (k : nat) : Prop := exists v, span X v /\ tb v k = true.

Lemma touch_le_top : forall X k, canonical X -> touch X k -> k <= top X.
Proof.
  intros X k Hc (v & Hv & Hk). destruct (span_top_bound X v k Hc Hv Hk) as (b & Hb & Hle).
  destruct X as [|c X]; [destruct Hb|]. simpl. destruct Hb as [<-|Hb]; [exact Hle|].
  destruct (proj2 (canonical_hd c X Hc) b Hb) as [Hlt _]. lia.
Qed.

Lemma touch_top : forall b X, canonical (b :: X) -> touch (b :: X) (lead b).
Proof.
  intros b X Hc. exists b. split; [apply span_in; left; reflexivity | apply lead_bit, (canonical_hd b X Hc)].
Qed.

Lemma touch_member : forall X k, touch X k <-> exists b, In b X /\ tb b k = true.
Proof.
  intros X k. split.
  - intros (v & Hv & Hk). destruct (existsb (fun b => tb b k) X) eqn:E.
    + apply existsb_exists in E. exact E.
    + exfalso. rewrite (span_bit_false X k v) in Hk; [discriminate | | exact Hv].
      intros c Hc. destruct (tb c k) eqn:Ec; [|reflexivity].
      assert (existsb (fun b => tb b k) X = true) by (apply existsb_exists; exists c; auto). congruence.
  - intros (b & Hb & Hk). exists b. split; [apply span_in; exact Hb | exact Hk].
Qed.

(* Dimension is length. *)
Lemma canonical_leads_nodup : forall X, canonical X -> NoDup (map lead X).
Proof.
  induction X as [|b X IH]; intro Hc; simpl; [constructor|]. constructor.
  - intro Hin. apply in_map_iff in Hin. destruct Hin as (c & Heq & Hc').
    destruct (proj2 (canonical_hd b X Hc) c Hc') as [Hlt _]. lia.
  - apply IH. apply (canonical_tl b X Hc).
Qed.

Lemma sub_leads : forall X Y, canonical X -> canonical Y -> sub X Y -> incl (map lead X) (map lead Y).
Proof.
  intros X Y HX HY Hs k Hk. apply in_map_iff in Hk. destruct Hk as (b & <- & Hb).
  destruct HX as (_ & Hn & _).
  destruct (leadspan Y b HY (Hs b (span_in X b Hb)) (Hn b Hb)) as (c & Hc & Heq).
  rewrite Heq. apply in_map. exact Hc.
Qed.

Lemma sub_length : forall X Y, canonical X -> canonical Y -> sub X Y -> length X <= length Y.
Proof.
  intros X Y HX HY Hs. rewrite <- (map_length lead X), <- (map_length lead Y).
  apply NoDup_incl_length; [apply canonical_leads_nodup; exact HX | apply sub_leads; assumption].
Qed.

Lemma sub_eq : forall X Y, canonical X -> canonical Y -> sub X Y -> length Y <= length X -> X = Y.
Proof.
  intros X Y HX HY Hs Hlen. apply sp_ext; [exact HX | exact HY|]. intro v. split; [apply Hs|].
  assert (Hincl : incl (map lead Y) (map lead X)).
  { apply NoDup_length_incl; [apply canonical_leads_nodup; exact HX | rewrite !map_length; exact Hlen | apply sub_leads; assumption]. }
  apply span_incl. intros y Hy.
  apply red_zero_span. apply (no_leads_zero Y); [exact HY | |].
  - replace (red X y) with (N.lxor y (N.lxor y (red X y))) by xsolve.
    apply span_xor; [apply span_in; exact Hy | apply Hs, red_span].
  - intros c Hc. assert (Hin : In (lead c) (map lead X)) by (apply Hincl, in_map; exact Hc).
    apply in_map_iff in Hin. destruct Hin as (d & Heq & Hd). rewrite <- Heq. apply red_noleads; assumption.
Qed.

Lemma exists_outside : forall U Z, canonical U -> canonical Z -> sub U Z -> U <> Z ->
  exists z, span Z z /\ ~ span U z.
Proof.
  intros U Z HU HZ Hs Hne.
  destruct (existsb (fun z => negb (N.eqb (red U z) 0)) Z) eqn:E.
  - apply existsb_exists in E. destruct E as (z & Hz & Hr). exists z. split; [apply span_in; exact Hz|].
    intro H. rewrite (red_in_span U z HU H) in Hr. discriminate.
  - exfalso. apply Hne. apply sp_ext; [exact HU | exact HZ|]. intro v. split; [apply Hs|].
    apply span_incl. intros z Hz. apply red_zero_span.
    destruct (N.eqb_spec (red U z) 0) as [E0|E0]; [exact E0|]. exfalso.
    assert (existsb (fun z => negb (N.eqb (red U z) 0)) Z = true).
    { apply existsb_exists. exists z. split; [exact Hz|]. destruct (N.eqb_spec (red U z) 0); [contradiction | reflexivity]. }
    congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 3. The walk of a board: its frozen part, its free squares, its reach. *)
(* ------------------------------------------------------------------ *)

(* ---------- the walk of a board ---------- *)

Definition clr (a : nat) (v : N) : N := N.ldiff v (e a).
(* Clear the farthest square out of every vector. *)
Definition pia (X : list N) : list N := lmap (clr (top X)) X.

Definition is_unit (b : N) : bool := N.eqb b (e (lead b)).
(* The whole answers of a frozen part. *)
Definition pures (P : list N) : list nat := map lead (filter is_unit P).
Definition maxl (l : list nat) : nat := fold_right Nat.max 0 l.
(* Registers to spare. *)
Definition ff (p : nat) (P : list N) : nat := p - length P.
Definition reach (p : nat) (P : list N) : nat := maxl (pures P) + 2 ^ ff p P - 1.
Definition freeb (p : nat) (P : list N) (k : nat) : bool :=
  (k <=? 2 ^ ff p P) || existsb (fun j => (j <? k) && (k <=? j + 2 ^ ff p P)) (pures P).
Definition freem (p : nat) (P : list N) : N :=
  fold_right (fun j m => N.lor (iv (S j) (2 ^ ff p P)) m) (iv 0 (S (2 ^ ff p P))) (pures P).

(* A measure that falls at every step of the walk. *)
Definition sz (X : list N) : nat := match X with [] => 0 | b :: _ => S (lead b) end.

Fixpoint frf (fuel p : nat) (X : list N) : list N :=
  match fuel with
  | 0 => []
  | S fuel' =>
    match X with
    | [] => []
    | w :: X' =>
      let P' := frf fuel' (p - 1) X' in
      if lead w - 1 <=? reach (p - 1) P'
      then frf fuel' p (pia X)
      else ins (N.ldiff w (freem (p - 1) P')) P'
    end
  end.
(* The frozen part. *)
Definition fr (p : nat) (X : list N) : list N := frf (sz X) p X.

Lemma linear_clr : forall a, linear (clr a).
Proof. intro a. apply linear_ldiff. Qed.

Lemma tb_clr : forall a v k, tb (clr a v) k = tb v k && negb (Nat.eqb k a).
Proof. intros. unfold clr. tbs. reflexivity. Qed.

Lemma tb_freem : forall p P k, tb (freem p P) k = freeb p P k.
Proof.
  intros p P k. unfold freem, freeb. induction (pures P) as [|j l IH]; simpl.
  - tbs. simpl. rewrite orb_false_r. unfold Nat.ltb. reflexivity.
  - tbs. rewrite IH. unfold Nat.ltb. simpl.
    destruct (k <=? 2 ^ ff p P); simpl; [rewrite orb_true_r; reflexivity|]. reflexivity.
Qed.

Lemma pow2_pos : forall f, 1 <= 2 ^ f.
Proof. intro f. pose proof (Nat.pow_nonzero 2 f). lia. Qed.

Lemma maxl_ge : forall l j, In j l -> j <= maxl l.
Proof. induction l as [|a l IH]; intros j []; simpl; [subst; lia | specialize (IH j H); lia]. Qed.

Lemma maxl_in : forall l, l <> [] -> In (maxl l) l.
Proof.
  induction l as [|a l IH]; intro H; [contradiction|]. simpl.
  destruct l as [|b l']; [simpl; left; lia|].
  destruct (Nat.max_spec a (maxl (b :: l'))) as [[_ ->]|[_ ->]]; [right; apply IH; discriminate | left; reflexivity].
Qed.

Lemma freeb_le_reach : forall p P k, freeb p P k = true -> k <= reach p P + 1.
Proof.
  intros p P k H. unfold freeb in H. unfold reach. pose proof (pow2_pos (ff p P)).
  apply orb_true_iff in H. destruct H as [H|H].
  - apply Nat.leb_le in H. lia.
  - apply existsb_exists in H. destruct H as (j & Hj & Hb). apply andb_true_iff in Hb. destruct Hb as [_ Hb].
    apply Nat.leb_le in Hb. pose proof (maxl_ge _ _ Hj). lia.
Qed.

Lemma freeb_top : forall p P k, maxl (pures P) < k -> k <= reach p P + 1 -> freeb p P k = true.
Proof.
  intros p P k H1 H2. unfold freeb. unfold reach in H2. pose proof (pow2_pos (ff p P)).
  destruct (pures P) as [|j l] eqn:E.
  - simpl in *. replace (k <=? 2 ^ ff p P) with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
  - apply orb_true_iff. right. apply existsb_exists. exists (maxl (j :: l)).
    split; [apply maxl_in; discriminate|]. apply andb_true_iff. split; [apply Nat.ltb_lt; lia | apply Nat.leb_le; lia].
Qed.

Lemma freeb_0 : forall p P, freeb p P 0 = true.
Proof. intros. unfold freeb. reflexivity. Qed.

Lemma is_unit_spec : forall b, is_unit b = true <-> b = e (lead b).
Proof. intro b. unfold is_unit. apply N.eqb_eq. Qed.

Lemma pures_in : forall P j, In j (pures P) <-> exists b, In b P /\ b = e j.
Proof.
  intros P j. unfold pures. rewrite in_map_iff. split.
  - intros (b & <- & Hb). apply filter_In in Hb. destruct Hb as [Hb Hu]. exists b. split; [exact Hb | apply is_unit_spec; exact Hu].
  - intros (b & Hb & ->). exists (e j). split; [apply lead_e|]. apply filter_In. split; [exact Hb|].
    apply is_unit_spec. rewrite lead_e. reflexivity.
Qed.

Lemma pure_spec : forall P j, canonical P -> (In j (pures P) <-> span P (e j)).
Proof.
  intros P j Hc. rewrite pures_in. split.
  - intros (b & Hb & ->). apply span_in. exact Hb.
  - intro H. destruct (leadspan P (e j) Hc H (e_nonzero j)) as (c & Hin & Heq). rewrite lead_e in Heq.
    exists c. split; [exact Hin|]. symmetry. apply xor_eq_0.
    apply (no_leads_zero P); [exact Hc | apply span_xor; [exact H | apply span_in; exact Hin]|].
    intros d Hd. tbs. destruct (N.eq_dec d c) as [->|Hne].
    + rewrite <- Heq, Nat.eqb_refl, Heq, (lead_bit c). reflexivity. destruct Hc as (_ & Hn & _). apply Hn. exact Hin.
    + destruct Hc as (Hs & Hn & Hr). rewrite (Hr c d Hin Hd (not_eq_sym Hne)).
      destruct (Nat.eqb_spec (lead d) j) as [Hj|Hj]; [|reflexivity]. exfalso.
      assert (Hnd : NoDup (map lead P)) by (apply canonical_leads_nodup; repeat split; assumption).
      clear - Hnd Hin Hd Hne Hj Heq. induction P as [|x P IH]; [destruct Hin|].
      simpl in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
      destruct Hin as [->|Hin]; destruct Hd as [->|Hd].
      * congruence.
      * apply Hni. rewrite <- Hj. apply in_map. exact Hd.
      * apply Hni. rewrite Hj. apply in_map. exact Hin.
      * apply IH; assumption.
Qed.

Lemma pures_le_top : forall P j, canonical P -> In j (pures P) -> j <= top P.
Proof.
  intros P j Hc Hj. apply touch_le_top; [exact Hc|]. exists (e j). split; [apply pure_spec; assumption|].
  tbs. apply Nat.eqb_refl.
Qed.

(* ---------- the measure ---------- *)

Lemma sz_touch : forall X k, canonical X -> touch X k -> k < sz X.
Proof.
  intros X k Hc Ht. pose proof (touch_le_top X k Hc Ht) as H. destruct X as [|b X]; simpl in *.
  - destruct Ht as (v & Hv & Hk). apply span_nil in Hv. subst. tbs. discriminate.
  - lia.
Qed.

Lemma sz_bound : forall X m, canonical X -> (forall k, touch X k -> k < m) -> sz X <= m.
Proof.
  intros X m Hc H. destruct X as [|b X]; simpl; [lia|]. specialize (H (lead b) (touch_top b X Hc)). lia.
Qed.

Lemma sz_tl : forall b X, canonical (b :: X) -> sz X < sz (b :: X).
Proof.
  intros b X Hc. destruct X as [|c X]; simpl; [lia|].
  destruct (proj2 (canonical_hd b (c :: X) Hc) c (or_introl eq_refl)) as [Hlt _]. lia.
Qed.

Lemma touch_lmap_ldiff : forall T X k, touch (lmap (fun v => N.ldiff v T) X) k <-> touch X k /\ tb T k = false.
Proof.
  intros T X k. split.
  - intros (v & Hv & Hk). apply span_lmap in Hv; [|apply linear_ldiff]. destruct Hv as (x & Hx & ->).
    tbs. apply andb_true_iff in Hk. destruct Hk as [Hk1 Hk2]. split; [exists x; auto | destruct (tb T k); [discriminate | reflexivity]].
  - intros [Ht Hk]. apply touch_member in Ht. destruct Ht as (b & Hb & Hbk).
    exists (N.ldiff b T). split; [apply span_lmap; [apply linear_ldiff | exists b; split; [apply span_in; exact Hb | reflexivity]]|].
    tbs. rewrite Hbk, Hk. reflexivity.
Qed.

Lemma touch_pia : forall X k, touch (pia X) k <-> touch X k /\ k <> top X.
Proof.
  intros X k. unfold pia, clr. rewrite touch_lmap_ldiff. tbs.
  destruct (Nat.eqb_spec k (top X)); split; intros [H1 H2]; split; auto; try discriminate; contradiction.
Qed.

Lemma canonical_pia : forall X, canonical (pia X).
Proof. intro X. apply canonical_lmap. Qed.

Lemma sz_pia : forall b X, canonical (b :: X) -> sz (pia (b :: X)) < sz (b :: X).
Proof.
  intros b X Hc. assert (H : sz (pia (b :: X)) <= lead b); [|simpl; lia].
  apply sz_bound; [apply canonical_pia|]. intros k Hk. apply touch_pia in Hk. destruct Hk as [Hk Hne].
  pose proof (touch_le_top _ k Hc Hk). simpl in *. lia.
Qed.

Lemma length_pia : forall X, length (pia X) <= length X.
Proof. intro X. apply length_lmap. Qed.

(* ---------- unfolding the walk ---------- *)

Lemma frf_nil : forall fuel p, frf fuel p [] = [].
Proof. intros [|fuel] p; reflexivity. Qed.

Lemma canonical_frf : forall fuel p X, canonical (frf fuel p X).
Proof.
  induction fuel as [|fuel IH]; intros p X; simpl; [apply canonical_nil|].
  destruct X as [|w X]; [apply canonical_nil|].
  destruct (lead w - 1 <=? reach (p - 1) (frf fuel (p - 1) X)); [apply IH | apply canonical_ins, IH].
Qed.

Lemma canonical_fr : forall p X, canonical (fr p X).
Proof. intros. apply canonical_frf. Qed.

Lemma frf_fuel : forall fuel1 fuel2 p X, canonical X -> sz X <= fuel1 -> sz X <= fuel2 ->
  frf fuel1 p X = frf fuel2 p X.
Proof.
  induction fuel1 as [|f1 IH]; intros fuel2 p X Hc H1 H2.
  - destruct X as [|w X]; [rewrite !frf_nil; reflexivity | simpl in H1; lia].
  - destruct X as [|w X]; [rewrite !frf_nil; reflexivity|].
    destruct fuel2 as [|f2]; [simpl in H2; lia|].
    pose proof (sz_tl w X Hc) as Ht. pose proof (sz_pia w X Hc) as Hp. simpl sz in *.
    simpl. rewrite (IH f2 (p - 1) X (canonical_tl w X Hc)) by lia.
    destruct (lead w - 1 <=? reach (p - 1) (frf f2 (p - 1) X)); [|reflexivity].
    apply IH; [apply canonical_pia | lia | lia].
Qed.

Lemma fr_nil : forall p, fr p [] = [].
Proof. reflexivity. Qed.

Lemma fr_cons : forall p w X, canonical (w :: X) ->
  fr p (w :: X) =
    if lead w - 1 <=? reach (p - 1) (fr (p - 1) X)
    then fr p (pia (w :: X))
    else ins (N.ldiff w (freem (p - 1) (fr (p - 1) X))) (fr (p - 1) X).
Proof.
  intros p w X Hc. unfold fr at 1. simpl sz. cbn [frf].
  pose proof (sz_tl w X Hc) as Ht. pose proof (sz_pia w X Hc) as Hp. simpl sz in Ht, Hp.
  rewrite (frf_fuel (lead w) (sz X) (p - 1) X (canonical_tl w X Hc)) by lia.
  fold (fr (p - 1) X).
  destruct (lead w - 1 <=? reach (p - 1) (fr (p - 1) X)); [|reflexivity].
  unfold fr. apply frf_fuel; [apply canonical_pia | lia | lia].
Qed.

(* ---------- putting a vector on top of a canonical list ---------- *)

Lemma ins_above : forall v P, canonical P -> v <> 0%N -> (forall c, In c P -> lead c < lead v) ->
  ins v P = red P v :: P /\ lead (red P v) = lead v /\ red P v <> 0%N.
Proof.
  intros v P Hc Hv Hlt.
  assert (Hkeep : forall k, lead v <= k -> tb (red P v) k = tb v k).
  { intros k Hk. apply red_bit_keep. intros c Hin. apply tb_above. specialize (Hlt c Hin). lia. }
  assert (Hl : lead (red P v) = lead v).
  { apply lead_unique; [rewrite Hkeep by lia; apply lead_bit, Hv|].
    intros j Hj. rewrite Hkeep by lia. apply tb_above. exact Hj. }
  assert (Hr0 : red P v <> 0%N).
  { apply (tb_nonzero _ (lead v)). rewrite Hkeep by lia. apply lead_bit, Hv. }
  split; [|split; assumption].
  unfold ins. destruct (N.eqb_spec (red P v) 0) as [E|_]; [contradiction|].
  assert (Hmap : map (fix1 (red P v)) P = P).
  { transitivity (map (fun x : N => x) P); [|apply map_id]. apply map_ext_in. intros c Hin. unfold fix1.
    rewrite Hl, (tb_above c (lead v) (Hlt c Hin)). reflexivity. }
  rewrite Hmap. remember (red P v) as r eqn:Er. clear Er Hkeep Hmap Hc.
  destruct P as [|c P]; [reflexivity|]. simpl place.
  rewrite Hl. specialize (Hlt c (or_introl eq_refl)).
  replace (lead c <? lead v) with true by (symmetry; apply Nat.ltb_lt; exact Hlt). reflexivity.
Qed.

Lemma touch_ins : forall z U k, touch (ins z U) k -> touch U k \/ tb z k = true.
Proof.
  intros z U k (v & Hv & Hk). apply span_ins in Hv. destruct Hv as [Hv|Hv].
  - left. exists v. auto.
  - destruct (tb z k) eqn:E; [right; reflexivity|]. left. exists (N.lxor v z). split; [exact Hv|].
    tbs. rewrite Hk, E. reflexivity.
Qed.

Lemma touch_fr : forall p X k, canonical X -> touch (fr p X) k -> touch X k.
Proof.
  intros p X. remember (sz X) as m eqn:Hm. revert p X Hm.
  induction m as [m IH] using lt_wf_ind. intros p X Hm k Hc Ht. subst m.
  destruct X as [|w X]; [rewrite fr_nil in Ht; exact Ht|].
  rewrite (fr_cons p w X Hc) in Ht.
  destruct (lead w - 1 <=? reach (p - 1) (fr (p - 1) X)).
  - apply (IH (sz (pia (w :: X))) (sz_pia w X Hc) p (pia (w :: X)) eq_refl k (canonical_pia _)) in Ht.
    apply touch_pia in Ht. apply Ht.
  - apply touch_ins in Ht. destruct Ht as [Ht|Ht].
    + apply (IH (sz X) (sz_tl w X Hc) (p - 1) X eq_refl k (canonical_tl w X Hc)) in Ht.
      destruct Ht as (v & Hv & Hk). exists v. split; [apply span_cons; left; exact Hv | exact Hk].
    + tbs. apply andb_true_iff in Ht. exists w. split; [apply span_in; left; reflexivity | apply Ht].
Qed.

(* ------------------------------------------------------------------ *)
(* Part 4. Small facts the walk's proofs lean on.                     *)
(* ------------------------------------------------------------------ *)

(* ---------- small facts about lists of vectors ---------- *)

Lemma lmap_id_on : forall g X, linear g -> canonical X -> (forall x, span X x -> g x = x) -> lmap g X = X.
Proof.
  intros g X Hg Hc H. apply sp_ext; [apply canonical_lmap | exact Hc|]. intro v.
  rewrite (span_lmap g X v Hg). split.
  - intros (x & Hx & ->). rewrite (H x Hx). exact Hx.
  - intro Hv. exists v. split; [exact Hv | symmetry; apply H; exact Hv].
Qed.

Lemma lmap_ins : forall g z U, linear g -> lmap g (ins z U) = ins (g z) (lmap g U).
Proof.
  intros g z U Hg. apply sp_ext; [apply canonical_lmap | apply canonical_ins, canonical_lmap|]. intro v.
  rewrite (span_lmap g _ v Hg), span_ins, !(span_lmap g U _ Hg). destruct Hg as [Hg0 Hgx]. split.
  - intros (x & Hx & ->). apply span_ins in Hx. destruct Hx as [Hx|Hx].
    + left. exists x. auto.
    + right. exists (N.lxor x z). split; [exact Hx | rewrite Hgx; reflexivity].
  - intros [(x & Hx & ->)|(x & Hx & Heq)].
    + exists x. split; [apply span_ins; left; exact Hx | reflexivity].
    + exists (N.lxor x z). split; [apply span_ins; right; rewrite xor_cancel; exact Hx|].
      rewrite Hgx, <- Heq. symmetry. apply xor_cancel.
Qed.

Lemma ins_cong : forall v v' B, canonical B -> span B (N.lxor v v') -> ins v B = ins v' B.
Proof.
  intros v v' B Hc H. apply sp_ext; [apply canonical_ins, Hc | apply canonical_ins, Hc|]. intro w.
  rewrite !span_ins. split; intros [Hw|Hw]; auto; right.
  - replace (N.lxor w v') with (N.lxor (N.lxor w v) (N.lxor v v')) by xsolve. apply span_xor; assumption.
  - replace (N.lxor w v) with (N.lxor (N.lxor w v') (N.lxor v v')) by xsolve. apply span_xor; assumption.
Qed.

Lemma ins_comm : forall a b B, canonical B -> ins a (ins b B) = ins b (ins a B).
Proof.
  intros a b B Hc. apply sp_ext; [apply canonical_ins, canonical_ins, Hc | apply canonical_ins, canonical_ins, Hc|].
  intro w. rewrite !span_ins.
  replace (N.lxor (N.lxor w a) b) with (N.lxor (N.lxor w b) a) by xsolve. tauto.
Qed.

Lemma sub_ins : forall z U, sub U (ins z U).
Proof. intros z U v Hv. apply span_ins. left. exact Hv. Qed.

Lemma span_ins_self : forall z U, span (ins z U) z.
Proof. intros z U. apply span_ins. right. rewrite N.lxor_nilpotent. apply span_0. Qed.

Lemma sz_mono : forall X Y, canonical X -> canonical Y -> (forall k, touch X k -> touch Y k) -> sz X <= sz Y.
Proof.
  intros X Y HX HY H. apply sz_bound; [exact HX|]. intros k Hk. apply sz_touch; [exact HY | apply H; exact Hk].
Qed.

Lemma sz_ins_ge : forall z U, canonical U -> sz U <= sz (ins z U).
Proof.
  intros z U Hc. apply sz_mono; [exact Hc | apply canonical_ins, Hc|].
  intros k (v & Hv & Hk). exists v. split; [apply sub_ins; exact Hv | exact Hk].
Qed.

Lemma span_sz_bit : forall X v k, canonical X -> span X v -> sz X <= k -> tb v k = false.
Proof.
  intros X v k Hc Hv Hk. destruct (tb v k) eqn:E; [|reflexivity].
  assert (touch X k) by (exists v; auto). pose proof (sz_touch X k Hc H). lia.
Qed.

Lemma ldiff_sub2 : forall x R R', (forall k, tb R k = true -> tb R' k = true) -> N.ldiff (N.ldiff x R) R' = N.ldiff x R'.
Proof.
  intros x R R' H. apply vext. intro k. tbs. specialize (H k).
  destruct (tb x k), (tb R k), (tb R' k); try reflexivity. discriminate H. reflexivity.
Qed.

Lemma ldiff_agree : forall x R R', (forall k, tb x k = true -> tb R k = tb R' k) -> N.ldiff x R = N.ldiff x R'.
Proof.
  intros x R R' H. apply vext. intro k. tbs. specialize (H k). destruct (tb x k); [rewrite H; reflexivity | reflexivity].
Qed.

Lemma ldiff_xor : forall a b T, N.ldiff (N.lxor a b) T = N.lxor (N.ldiff a T) (N.ldiff b T).
Proof. intros. xsolve. Qed.

Lemma ldiff_zero_bits : forall x R, N.ldiff x R = 0%N -> forall k, tb x k = true -> tb R k = true.
Proof.
  intros x R H k Hk. assert (Hb : tb (N.ldiff x R) k = false) by (rewrite H; apply tb_0).
  tbs. rewrite Hk in Hb. destruct (tb R k); [reflexivity | discriminate].
Qed.

Lemma clr_as_xor : forall a v, tb v a = true -> clr a v = N.lxor v (e a).
Proof.
  intros a v H. apply vext. intro k. rewrite tb_clr. tbs.
  destruct (Nat.eqb_spec k a) as [->|Hne]; [rewrite H; reflexivity | destruct (tb v k); reflexivity].
Qed.

Lemma ldiff_e_out : forall R a, tb R a = false -> N.ldiff (e a) R = e a.
Proof.
  intros R a H. apply vext. intro k. tbs. destruct (Nat.eq_dec k a) as [->|Hne].
  - rewrite Nat.eqb_refl, H. reflexivity.
  - replace (k =? a) with false by (symmetry; apply Nat.eqb_neq; exact Hne). reflexivity.
Qed.

Lemma pia_cons : forall w X, canonical (w :: X) -> pia (w :: X) = ins (clr (lead w) w) X.
Proof.
  intros w X Hc. unfold pia. simpl top.
  assert (E : w :: X = ins w X).
  { apply sp_ext; [exact Hc | apply canonical_ins, (canonical_tl w X Hc)|]. intro v.
    rewrite span_ins, span_cons. reflexivity. }
  rewrite E, (lmap_ins (clr (lead w)) w X (linear_clr _)). f_equal.
  apply lmap_id_on; [apply linear_clr | apply (canonical_tl w X Hc)|].
  intros x Hx. apply vext. intro k. rewrite tb_clr.
  destruct (Nat.eqb_spec k (lead w)) as [->|Hne]; [|apply andb_true_r].
  rewrite (span_tl_bit w X x Hc Hx (lead w) (Nat.le_refl _)). reflexivity.
Qed.

Lemma pow2_mono : forall a b, a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros a b H. apply Nat.pow_le_mono_r; lia. Qed.

Lemma pow2_S : forall a, 2 ^ S a = 2 * 2 ^ a.
Proof. intro a. apply Nat.pow_succ_r'. Qed.

Lemma maxl_lt : forall l b, (forall j, In j l -> j < b) -> 0 < b -> maxl l < b.
Proof.
  intros l b H Hb. destruct l as [|j l'] eqn:E; [simpl; exact Hb|].
  apply H. rewrite <- E. apply maxl_in. rewrite E. discriminate.
Qed.

Lemma pures_fr_lt : forall q Y b j, canonical Y -> sz Y <= b -> In j (pures (fr q Y)) -> j < b.
Proof.
  intros q Y b j Hc Hsz Hj.
  assert (Ht : touch (fr q Y) j).
  { exists (e j). split; [apply pure_spec; [apply canonical_fr | exact Hj] | tbs; apply Nat.eqb_refl]. }
  pose proof (sz_touch Y j Hc (touch_fr q Y j Hc Ht)). lia.
Qed.

Lemma fr_members_lt : forall q Y b c, canonical Y -> sz Y <= b -> In c (fr q Y) -> lead c < b.
Proof.
  intros q Y b c Hc Hsz Hin.
  assert (Hc0 : c <> 0%N) by (destruct (canonical_fr q Y) as (_ & Hn & _); apply Hn; exact Hin).
  assert (Ht : touch (fr q Y) (lead c)) by (exists c; split; [apply span_in; exact Hin | apply lead_bit; exact Hc0]).
  pose proof (sz_touch Y _ Hc (touch_fr q Y _ Hc Ht)). lia.
Qed.

(* ---------- the pinned step ---------- *)

Lemma fr_cons_S : forall p w X, canonical (w :: X) ->
  fr (S p) (w :: X) =
    if lead w - 1 <=? reach p (fr p X)
    then fr (S p) (pia (w :: X))
    else ins (N.ldiff w (freem p (fr p X))) (fr p X).
Proof.
  intros p w X Hc. rewrite (fr_cons (S p) w X Hc). replace (S p - 1) with p by lia. reflexivity.
Qed.

(* Pinned when walked with one register more than p. *)
Definition pinned_at (p : nat) (w : N) (X : list N) : Prop :=
  (lead w - 1 <=? reach p (fr p X)) = false.

Lemma fr_loose_S : forall p w X, canonical (w :: X) -> (lead w - 1 <=? reach p (fr p X)) = true ->
  fr (S p) (w :: X) = fr (S p) (pia (w :: X)).
Proof. intros p w X Hc H. rewrite (fr_cons_S p w X Hc), H. reflexivity. Qed.

Lemma pinned_not_free : forall p w X, pinned_at p w X -> freeb p (fr p X) (lead w) = false.
Proof.
  intros p w X H. unfold pinned_at in H. apply Nat.leb_gt in H.
  destruct (freeb p (fr p X) (lead w)) eqn:E; [|reflexivity].
  apply freeb_le_reach in E. lia.
Qed.

Lemma pinned_shape : forall p w X, canonical (w :: X) -> pinned_at p w X ->
  exists h, fr (S p) (w :: X) = h :: fr p X /\ lead h = lead w /\ h <> 0%N /\
            span (fr p X) (N.lxor h (N.ldiff w (freem p (fr p X)))).
Proof.
  intros p w X Hc Hp. pose proof (pinned_not_free p w X Hp) as Hnf.
  rewrite (fr_cons_S p w X Hc). unfold pinned_at in Hp. rewrite Hp.
  set (P' := fr p X) in *. set (wh := N.ldiff w (freem p P')).
  pose proof (proj1 (canonical_hd w X Hc)) as Hw0.
  assert (Hbit : tb wh (lead w) = true).
  { unfold wh. rewrite tb_ldiff, (lead_bit w Hw0), tb_freem, Hnf. reflexivity. }
  assert (Hlead : lead wh = lead w).
  { apply lead_unique; [exact Hbit|]. intros j Hj. unfold wh. rewrite tb_ldiff, (tb_above w j Hj). reflexivity. }
  assert (Hlt : forall c, In c P' -> lead c < lead wh).
  { intros c Hin. rewrite Hlead. apply (fr_members_lt p X (lead w) c (canonical_tl w X Hc)); [|exact Hin].
    pose proof (sz_tl w X Hc). simpl in H. lia. }
  destruct (ins_above wh P' (canonical_fr _ _) (tb_nonzero _ _ Hbit) Hlt) as (Hins & Hl & Hr0).
  exists (red P' wh). split; [exact Hins|]. split; [rewrite Hl; exact Hlead|]. split; [exact Hr0|].
  rewrite N.lxor_comm. apply red_span.
Qed.

Lemma ff_cons_S : forall p h P, ff (S p) (h :: P) = ff p P.
Proof. intros. unfold ff. simpl. reflexivity. Qed.

Lemma pures_cons : forall h P, pures (h :: P) = if is_unit h then lead h :: pures P else pures P.
Proof. intros. unfold pures. simpl. destruct (is_unit h); reflexivity. Qed.

Lemma freeb_cons_S : forall p h P k,
  freeb (S p) (h :: P) k = freeb p P k || (is_unit h && (lead h <? k) && (k <=? lead h + 2 ^ ff p P)).
Proof.
  intros p h P k. unfold freeb. rewrite ff_cons_S, pures_cons. destruct (is_unit h); simpl.
  - destruct (k <=? 2 ^ ff p P); simpl; [reflexivity|].
    destruct ((lead h <? k) && (k <=? lead h + 2 ^ ff p P)); simpl; [rewrite orb_true_r; reflexivity | rewrite orb_false_r; reflexivity].
  - rewrite orb_false_r. reflexivity.
Qed.

Lemma reach_cons_S : forall p h P, (forall j, In j (pures P) -> j < lead h) ->
  reach (S p) (h :: P) = if is_unit h then lead h + 2 ^ ff p P - 1 else reach p P.
Proof.
  intros p h P H. unfold reach. rewrite ff_cons_S, pures_cons. destruct (is_unit h); [|reflexivity].
  simpl. destruct (pures P) as [|j l] eqn:E; [simpl; lia|].
  assert (maxl (j :: l) < lead h) by (apply H; rewrite <- E; apply maxl_in; rewrite E; discriminate). lia.
Qed.

Lemma unit_head : forall h P, canonical (h :: P) -> span (h :: P) (e (lead h)) -> is_unit h = true.
Proof.
  intros h P Hc Hs. apply (pure_spec (h :: P) (lead h) Hc) in Hs. rewrite pures_cons in Hs.
  destruct (is_unit h); [reflexivity|]. exfalso.
  apply pures_in in Hs. destruct Hs as (b & Hb & Heq).
  destruct (proj2 (canonical_hd h P Hc) b Hb) as [Hlt _]. rewrite Heq, lead_e in Hlt. lia.
Qed.

Lemma unit_head_eq : forall h, is_unit h = true -> h = e (lead h).
Proof. intros h H. apply is_unit_spec. exact H. Qed.

(* What is whole on top of a pinned step: the top vector is a sum of the part behind and free squares. *)
Lemma pure_rho : forall p w X h,
  canonical (w :: X) ->
  (forall v, span (fr p X) v <-> exists x, span X x /\ v = N.ldiff x (freem p (fr p X))) ->
  pinned_at p w X -> lead h = lead w -> is_unit h = true ->
  span (fr p X) (N.lxor h (N.ldiff w (freem p (fr p X)))) ->
  exists x, span X x /\ N.ldiff (N.lxor (clr (lead w) w) x) (freem p (fr p X)) = 0%N.
Proof.
  intros p w X h Hc HI Hp Hl Hu Hs.
  pose proof (pinned_not_free p w X Hp) as Hnf.
  set (R := freem p (fr p X)) in *.
  apply HI in Hs. destruct Hs as (x & Hx & Heq). exists x. split; [exact Hx|].
  rewrite (unit_head_eq h Hu), Hl in Heq.
  rewrite (clr_as_xor (lead w) w (lead_bit w (proj1 (canonical_hd w X Hc)))).
  assert (HnfR : tb R (lead w) = false) by (unfold R; rewrite tb_freem; exact Hnf).
  rewrite !ldiff_xor, (ldiff_e_out R (lead w) HnfR), <- Heq.
  rewrite (N.lxor_comm (e (lead w))). apply N.lxor_nilpotent.
Qed.

(* If the top square is whole after a pinned step, it stays whole when the part behind grows and the budget with it. *)
Lemma pure_carries : forall p q wU U h Z hU hZ,
  canonical (wU :: U) -> canonical (h :: Z) -> lead h = lead wU ->
  span Z (N.lxor h wU) -> sub U Z ->
  (forall v, span (fr p U) v <-> exists x, span U x /\ v = N.ldiff x (freem p (fr p U))) ->
  (forall v, span (fr q Z) v <-> exists x, span Z x /\ v = N.ldiff x (freem q (fr q Z))) ->
  (forall k, freeb p (fr p U) k = true -> freeb q (fr q Z) k = true) ->
  pinned_at p wU U -> lead hU = lead wU ->
  span (fr p U) (N.lxor hU (N.ldiff wU (freem p (fr p U)))) ->
  pinned_at q h Z -> fr (S q) (h :: Z) = hZ :: fr q Z -> lead hZ = lead h ->
  span (fr q Z) (N.lxor hZ (N.ldiff h (freem q (fr q Z)))) ->
  is_unit hU = true -> is_unit hZ = true.
Proof.
  intros p q wU U h Z hU hZ HcU HcZ Hlh HhU Hsub HIU HIZ Hfree HpU HlU HsU HpZ HfrZ HlZ HsZ Hu.
  destruct (pure_rho p wU U hU HcU HIU HpU HlU Hu HsU) as (x & Hx & Hrho).
  pose proof (pinned_not_free q h Z HpZ) as HnfZ.
  set (R' := freem q (fr q Z)) in *. set (R'' := freem p (fr p U)) in *.
  set (b := lead wU) in *.
  assert (HcZ' : canonical (hZ :: fr q Z)) by (rewrite <- HfrZ; apply canonical_fr).
  apply (unit_head hZ (fr q Z) HcZ'). rewrite HlZ, Hlh.
  replace (e b) with (N.lxor hZ (N.lxor hZ (e b))) by (apply xor_cancel_l).
  apply span_x; [left; reflexivity|].
  assert (Hbits : forall k, tb (N.lxor (clr b wU) x) k = true -> tb R' k = true).
  { intros k Hk. unfold R'. rewrite tb_freem. apply Hfree. rewrite <- tb_freem. apply (ldiff_zero_bits _ _ Hrho k Hk). }
  assert (Hz : N.ldiff (N.lxor (clr b wU) x) R' = 0%N).
  { apply zero_no_bits. intro k. rewrite tb_ldiff.
    destruct (tb (N.lxor (clr b wU) x) k) eqn:E; [|reflexivity]. rewrite (Hbits k E). reflexivity. }
  assert (HwUb : tb wU b = true) by (apply lead_bit, (canonical_hd wU U HcU)).
  assert (HnfR : tb R' b = false).
  { unfold R'. rewrite tb_freem, <- Hlh. exact HnfZ. }
  rewrite (clr_as_xor b wU HwUb), !ldiff_xor, (ldiff_e_out R' b HnfR) in Hz. apply xor_eq_0 in Hz.
  assert (Hdecomp : N.lxor hZ (e b) =
     N.lxor (N.lxor hZ (N.ldiff h R')) (N.lxor (N.ldiff (N.lxor h wU) R') (N.ldiff x R'))).
  { rewrite ldiff_xor, <- Hz. generalize (N.ldiff h R') (N.ldiff wU R') (e b). intros A B C. xsolve. }
  apply (span_mono (fr q Z)); [intros y Hy; right; exact Hy|].
  rewrite Hdecomp. apply span_xor; [exact HsZ|]. apply span_xor.
  - apply HIZ. exists (N.lxor h wU). split; [exact HhU | reflexivity].
  - apply HIZ. exists x. split; [apply Hsub; exact Hx | reflexivity].
Qed.

Lemma length_fr : forall p X, canonical X -> length (fr p X) <= length X.
Proof.
  intros p X. remember (sz X) as m eqn:Hm. revert p X Hm.
  induction m as [m IH] using lt_wf_ind. intros p X Hm Hc. subst m.
  destruct X as [|w X]; [rewrite fr_nil; simpl; lia|].
  rewrite (fr_cons p w X Hc).
  destruct (lead w - 1 <=? reach (p - 1) (fr (p - 1) X)).
  - pose proof (IH (sz (pia (w :: X))) (sz_pia w X Hc) p (pia (w :: X)) eq_refl (canonical_pia _)).
    pose proof (length_pia (w :: X)). lia.
  - pose proof (IH (sz X) (sz_tl w X Hc) (p - 1) X eq_refl (canonical_tl w X Hc)).
    pose proof (length_ins_le (N.ldiff w (freem (p - 1) (fr (p - 1) X))) (fr (p - 1) X)). simpl. lia.
Qed.

Lemma lmap_ext : forall g g' X, (forall v, g v = g' v) -> lmap g X = lmap g' X.
Proof. intros g g' X H. unfold lmap. f_equal. apply map_ext. exact H. Qed.

Lemma lmap_lmap : forall g h X, linear g -> linear h -> lmap h (lmap g X) = lmap (fun v => h (g v)) X.
Proof.
  intros g h X Hg Hh.
  assert (Hc : linear (fun v => h (g v))).
  { destruct Hg as [Hg0 Hgx], Hh as [Hh0 Hhx]. split; [rewrite Hg0; exact Hh0 | intros a b; rewrite Hgx, Hhx; reflexivity]. }
  apply sp_ext; [apply canonical_lmap | apply canonical_lmap|]. intro v.
  rewrite (span_lmap h _ v Hh), (span_lmap _ X v Hc). split.
  - intros (y & Hy & ->). apply (span_lmap g X y Hg) in Hy. destruct Hy as (x & Hx & ->). exists x. auto.
  - intros (x & Hx & ->). exists (g x). split; [apply (span_lmap g X _ Hg); exists x; auto | reflexivity].
Qed.

Lemma clr_keep : forall a v, tb v a = false -> clr a v = v.
Proof.
  intros a v H. apply vext. intro k. rewrite tb_clr.
  destruct (Nat.eqb_spec k a) as [->|Hne]; [rewrite H; reflexivity | apply andb_true_r].
Qed.

Lemma clr_xor : forall a u v, clr a (N.lxor u v) = N.lxor (clr a u) (clr a v).
Proof. intros. apply (proj2 (linear_clr a)). Qed.

Lemma tb_clr_true : forall a v k, tb (clr a v) k = true -> tb v k = true.
Proof. intros a v k H. rewrite tb_clr in H. apply andb_true_iff in H. apply H. Qed.

(* ---------- how a canonical list changes when a vector is put in ---------- *)

Lemma ins_tl_new : forall z U h Z', canonical U -> ins z U = h :: Z' -> sz U <= lead h ->
  Z' = U /\ tb z (lead h) = true.
Proof.
  intros z U h Z' Hc Hins Hsz.
  assert (HcZ : canonical (h :: Z')) by (rewrite <- Hins; apply canonical_ins, Hc).
  assert (Hzb : tb z (lead h) = true).
  { pose proof (touch_top h Z' HcZ) as Ht. rewrite <- Hins in Ht. apply touch_ins in Ht.
    destruct Ht as [Ht|Ht]; [|exact Ht]. pose proof (sz_touch U _ Hc Ht). lia. }
  split; [|exact Hzb].
  apply sp_ext; [apply (canonical_tl h Z' HcZ) | exact Hc|]. intro v.
  rewrite (span_hd_split h Z' v HcZ), <- Hins, span_ins. split.
  - intros [[Hv|Hv] Hb]; [exact Hv|]. exfalso.
    pose proof (span_sz_bit U _ (lead h) Hc Hv Hsz) as Hx. tbs. rewrite Hb, Hzb in Hx. discriminate.
  - intro Hv. split; [left; exact Hv | apply (span_sz_bit U v (lead h) Hc Hv Hsz)].
Qed.

Lemma ins_tl_old : forall z wU U h Z', canonical (wU :: U) -> ins z (wU :: U) = h :: Z' -> lead h < sz (wU :: U) ->
  lead h = lead wU /\ Z' = ins (if tb z (lead wU) then N.lxor z wU else z) U /\ span Z' (N.lxor h wU).
Proof.
  intros z wU U h Z' Hc Hins Hsz. simpl in Hsz.
  assert (HcZ : canonical (h :: Z')) by (rewrite <- Hins; apply canonical_ins, Hc).
  pose proof (proj1 (canonical_hd wU U Hc)) as HwU0. pose proof (proj1 (canonical_hd h Z' HcZ)) as Hh0.
  assert (HwUin : span (h :: Z') wU) by (rewrite <- Hins; apply sub_ins, span_in; left; reflexivity).
  assert (Hl : lead h = lead wU).
  { assert (touch (h :: Z') (lead wU)) by (exists wU; split; [exact HwUin | apply lead_bit, HwU0]).
    pose proof (touch_le_top _ _ HcZ H). simpl in H0. lia. }
  split; [exact Hl|].
  assert (Hdiff : span Z' (N.lxor h wU)).
  { apply (span_hd_split h Z' _ HcZ). split.
    - apply span_xor; [apply span_in; left; reflexivity | exact HwUin].
    - tbs. rewrite (lead_bit h Hh0), Hl, (lead_bit wU HwU0). reflexivity. }
  split; [|exact Hdiff].
  apply sp_ext; [apply (canonical_tl h Z' HcZ) | apply canonical_ins, (canonical_tl wU U Hc)|]. intro v.
  rewrite (span_hd_split h Z' v HcZ), <- Hins, span_ins, span_ins, Hl.
  assert (HU : forall x, span U x <-> span (wU :: U) x /\ tb x (lead wU) = false) by (intro x; apply (span_hd_split wU U x Hc)).
  assert (HwUb := lead_bit wU HwU0).
  split.
  - intros [[Hv|Hv] Hb].
    + left. apply HU. auto.
    + right. destruct (tb z (lead wU)) eqn:Ez.
      * apply HU. split.
        -- replace (N.lxor v (N.lxor z wU)) with (N.lxor (N.lxor v z) wU) by xsolve.
           apply span_xor; [exact Hv | apply span_in; left; reflexivity].
        -- tbs. rewrite Hb, Ez, HwUb. reflexivity.
      * apply HU. split; [exact Hv | tbs; rewrite Hb, Ez; reflexivity].
  - intros [Hv|Hv].
    + apply HU in Hv. destruct Hv as [Hv Hb]. split; [left; exact Hv | exact Hb].
    + apply HU in Hv. destruct Hv as [Hv Hb]. destruct (tb z (lead wU)) eqn:Ez.
      * split.
        -- right. replace (N.lxor v z) with (N.lxor (N.lxor v (N.lxor z wU)) wU) by xsolve.
           apply span_xor; [exact Hv | apply span_in; left; reflexivity].
        -- tbs. rewrite Ez, HwUb in Hb. destruct (tb v (lead wU)); [discriminate | reflexivity].
      * split; [right; exact Hv|]. tbs. rewrite Ez in Hb. destruct (tb v (lead wU)); [discriminate | reflexivity].
Qed.

(* Clearing the top square of a list with one more vector in it. *)
Lemma pia_ins_new : forall z U h Z', canonical U -> ins z U = h :: Z' -> sz U <= lead h ->
  pia (h :: Z') = ins (clr (lead h) z) U.
Proof.
  intros z U h Z' Hc Hins Hsz. unfold pia. simpl top. rewrite <- Hins.
  rewrite (lmap_ins (clr (lead h)) z U (linear_clr _)). f_equal.
  apply lmap_id_on; [apply linear_clr | exact Hc|]. intros x Hx. apply vext. intro k. rewrite tb_clr.
  destruct (Nat.eqb_spec k (lead h)) as [->|Hne]; [|apply andb_true_r].
  rewrite (span_sz_bit U x (lead h) Hc Hx Hsz). reflexivity.
Qed.

Lemma pia_ins_old : forall z wU U h Z', canonical (wU :: U) -> ins z (wU :: U) = h :: Z' -> lead h = lead wU ->
  pia (h :: Z') = ins (clr (lead wU) z) (pia (wU :: U)).
Proof.
  intros z wU U h Z' Hc Hins Hl. unfold pia. simpl top. rewrite <- Hins, Hl.
  apply (lmap_ins (clr (lead wU)) z (wU :: U) (linear_clr _)).
Qed.

(* ------------------------------------------------------------------ *)
(* Part 5. The walk's facts, proved together by the farthest square.  *)
(* ------------------------------------------------------------------ *)

(* ---------- the four statements proved together ---------- *)

(* The frozen part is the board with its free squares cleared. *)
Definition SI (X : list N) (p : nat) : Prop :=
  length X <= p -> forall v, span (fr p X) v <-> exists x, span X x /\ v = N.ldiff x (freem p (fr p X)).
(* One more register and one more vector never take a free square away. *)
Definition SII (U : list N) (z : N) (p : nat) : Prop :=
  length U <= p -> forall k, freeb p (fr p U) k = true -> freeb (S p) (fr (S p) (ins z U)) k = true.
(* A vector made of free squares changes nothing, with one more register. *)
Definition SIII (U : list N) (z : N) (p : nat) : Prop :=
  length U <= p -> (forall k, tb z k = true -> freeb p (fr p U) k = true) -> fr (S p) (ins z U) = fr (S p) U.
(* One more register lifts the reach by two to the number of spare registers. *)
Definition SIV (U : list N) (p : nat) : Prop :=
  length U <= p -> reach p (fr p U) + 2 ^ ff p (fr p U) <= reach (S p) (fr (S p) U).

Definition J (m : nat) : Prop :=
  (forall X p, canonical X -> sz X < m -> SI X p) /\
  (forall U z p, canonical U -> sz (ins z U) < m -> SII U z p) /\
  (forall U z p, canonical U -> sz (ins z U) < m -> SIII U z p) /\
  (forall U p, canonical U -> sz U < m -> SIV U p).

Lemma ins_zero : forall U, ins 0%N U = U.
Proof. intro U. unfold ins. assert (H : red U 0%N = 0%N); [|rewrite H; reflexivity].
  induction U as [|b U IH]; simpl; [reflexivity|]. try rewrite tb_0. exact IH. Qed.

Lemma reach_succ : forall p P, reach p P + 1 = maxl (pures P) + 2 ^ ff p P.
Proof. intros. unfold reach. pose proof (pow2_pos (ff p P)). lia. Qed.

Lemma freeb_reach_succ : forall p P, freeb p P (reach p P + 1) = true.
Proof. intros. apply freeb_top; [rewrite reach_succ; pose proof (pow2_pos (ff p P)); lia | lia]. Qed.

Lemma free_sub_reach : forall p P q Q, (forall k, freeb p P k = true -> freeb q Q k = true) -> reach p P <= reach q Q.
Proof.
  intros p P q Q H. pose proof (H _ (freeb_reach_succ p P)) as H1. apply freeb_le_reach in H1. lia.
Qed.

Lemma SI_eq : forall X p, canonical X -> SI X p -> length X <= p ->
  fr p X = lmap (fun v => N.ldiff v (freem p (fr p X))) X.
Proof.
  intros X p Hc HI Hlen. apply sp_ext; [apply canonical_fr | apply canonical_lmap|]. intro v.
  rewrite (span_lmap _ X v (linear_ldiff _)). apply HI. exact Hlen.
Qed.

(* Consequences of the second statement, for boards below the bound of J. *)
Section BelowJ.
  Variable m : nat.
  Hypothesis Hj : J m.

  Lemma J_SI : forall X p, canonical X -> sz X < m -> SI X p.
  Proof. apply Hj. Qed.
  Lemma J_SII : forall U z p, canonical U -> sz (ins z U) < m -> SII U z p.
  Proof. apply Hj. Qed.
  Lemma J_SIII : forall U z p, canonical U -> sz (ins z U) < m -> SIII U z p.
  Proof. apply Hj. Qed.
  Lemma J_SIV : forall U p, canonical U -> sz U < m -> SIV U p.
  Proof. apply Hj. Qed.

  Lemma J_free_up : forall U p, canonical U -> sz U < m -> length U <= p ->
    forall k, freeb p (fr p U) k = true -> freeb (S p) (fr (S p) U) k = true.
  Proof.
    intros U p Hc Hsz Hlen k Hk. pose proof (J_SII U 0%N p Hc) as H. unfold SII in H. rewrite !ins_zero in H. apply (H Hsz Hlen k Hk).
  Qed.

  Lemma J_reach_add : forall U z p, canonical U -> sz (ins z U) < m -> length U <= p ->
    reach p (fr p U) <= reach (S p) (fr (S p) (ins z U)).
  Proof. intros U z p Hc Hsz Hlen. apply free_sub_reach. apply (J_SII U z p Hc Hsz Hlen). Qed.

  Lemma J_reach_up : forall U p, canonical U -> sz U < m -> length U <= p ->
    reach p (fr p U) <= reach (S p) (fr (S p) U).
  Proof. intros U p Hc Hsz Hlen. apply free_sub_reach. apply (J_free_up U p Hc Hsz Hlen). Qed.

  Lemma J_len_add : forall U z p, canonical U -> sz (ins z U) < m -> length U <= p ->
    length (fr (S p) (ins z U)) <= S (length (fr p U)).
  Proof.
    intros U z p Hc Hsz Hlen.
    assert (HszU : sz U < m) by (pose proof (sz_ins_ge z U Hc); lia).
    pose proof (canonical_ins z U Hc) as HcZ.
    assert (HlenZ : length (ins z U) <= S p) by (pose proof (length_ins_le z U); lia).
    rewrite (SI_eq (ins z U) (S p) HcZ (J_SI _ _ HcZ Hsz) HlenZ).
    set (Rp := freem (S p) (fr (S p) (ins z U))).
    rewrite (lmap_ins (fun v => N.ldiff v Rp) z U (linear_ldiff _)).
    assert (E : lmap (fun v => N.ldiff v Rp) U = lmap (fun v => N.ldiff v Rp) (fr p U)).
    { rewrite (SI_eq U p Hc (J_SI _ _ Hc HszU) Hlen) at 1.
      rewrite (lmap_lmap _ _ U (linear_ldiff _) (linear_ldiff _)).
      apply lmap_ext. intro v. symmetry. apply ldiff_sub2. intros k Hk. unfold Rp.
      rewrite tb_freem in *. apply (J_SII U z p Hc Hsz Hlen k Hk). }
    rewrite E. pose proof (length_ins_le (N.ldiff z Rp) (lmap (fun v => N.ldiff v Rp) (fr p U))).
    pose proof (length_lmap (fun v => N.ldiff v Rp) (fr p U)). lia.
  Qed.

  Lemma J_len_up : forall U p, canonical U -> sz U < m -> length U <= p ->
    length (fr (S p) U) <= length (fr p U).
  Proof.
    intros U p Hc Hsz Hlen.
    rewrite (SI_eq U (S p) Hc (J_SI _ _ Hc Hsz) ltac:(lia)).
    set (Rp := freem (S p) (fr (S p) U)).
    assert (E : lmap (fun v => N.ldiff v Rp) U = lmap (fun v => N.ldiff v Rp) (fr p U)).
    { rewrite (SI_eq U p Hc (J_SI _ _ Hc Hsz) Hlen) at 1.
      rewrite (lmap_lmap _ _ U (linear_ldiff _) (linear_ldiff _)).
      apply lmap_ext. intro v. symmetry. apply ldiff_sub2. intros k Hk. unfold Rp.
      rewrite tb_freem in *. apply (J_free_up U p Hc Hsz Hlen k Hk). }
    rewrite E. apply length_lmap.
  Qed.

  (* ----- the first statement, one level up ----- *)
  Lemma step_I : forall X p, canonical X -> sz X < S m -> SI X p.
  Proof.
    intros X p Hc Hsz. destruct (lt_dec (sz X) m) as [Hlt|Hge]; [apply J_SI; assumption|].
    assert (Hm : sz X = m) by lia. clear Hsz Hge. intros Hlen v.
    destruct X as [|w X].
    - rewrite fr_nil. split.
      + intro H. apply span_nil in H. subst. exists 0%N. split; [apply span_0 | reflexivity].
      + intros (x & Hx & ->). apply span_nil in Hx. subst. apply span_0.
    - destruct p as [|p]; [simpl in Hlen; lia|]. simpl in Hlen.
      pose proof (canonical_tl w X Hc) as HcX. pose proof (sz_tl w X Hc) as HszX. pose proof (sz_pia w X Hc) as HszP.
      simpl sz in Hm, HszX, HszP.
      destruct (lead w - 1 <=? reach p (fr p X)) eqn:T.
      + (* loose *)
        rewrite (fr_loose_S p w X Hc T).
        set (Y := pia (w :: X)) in *.
        assert (HlenY : length Y <= S p) by (pose proof (length_pia (w :: X)); simpl in H; unfold Y; lia).
        pose proof (J_SI Y (S p) (canonical_pia _) ltac:(lia) HlenY) as HIY.
        assert (Hfree : freeb (S p) (fr (S p) Y) (lead w) = true).
        { destruct (lead w) as [|a] eqn:Ea; [apply freeb_0|].
          assert (F1 : freeb p (fr p X) (S a) = true).
          { apply freeb_top.
            - apply maxl_lt; [|lia]. intros j Hjj. apply (pures_fr_lt p X (S a) j HcX); [lia | exact Hjj].
            - apply Nat.leb_le in T. lia. }
          unfold Y. rewrite (pia_cons w X Hc), Ea.
          apply (J_SII X (clr (S a) w) p HcX); [|lia | exact F1].
          rewrite <- Ea, <- (pia_cons w X Hc). fold Y. lia. }
        rewrite (HIY v). split.
        * intros (y & Hy & ->). unfold Y, pia in Hy. apply (span_lmap _ _ _ (linear_clr _)) in Hy.
          destruct Hy as (x & Hx & ->). exists x. split; [exact Hx|]. simpl top.
          apply vext. intro k. rewrite !tb_ldiff, tb_clr.
          destruct (Nat.eqb_spec k (lead w)) as [->|Hne]; [|rewrite andb_true_r; reflexivity].
          rewrite tb_freem, Hfree. simpl. rewrite !andb_false_r. reflexivity.
        * intros (x & Hx & ->). exists (clr (lead w) x). split.
          -- unfold Y, pia. apply (span_lmap _ _ _ (linear_clr _)). exists x. split; [exact Hx | reflexivity].
          -- apply vext. intro k. rewrite !tb_ldiff, tb_clr.
             destruct (Nat.eqb_spec k (lead w)) as [->|Hne]; [|rewrite andb_true_r; reflexivity].
             rewrite tb_freem, Hfree. simpl. rewrite !andb_false_r. reflexivity.
      + (* pinned *)
        destruct (pinned_shape p w X Hc T) as (h & Hfr & Hl & Hh0 & Hs).
        rewrite Hfr. set (P' := fr p X) in *. set (R' := freem p P') in *.
        pose proof (J_SI X p HcX ltac:(lia) ltac:(lia)) as HI'. fold P' in HI'. fold R' in HI'.
        assert (Hagree : forall x, span (w :: X) x -> N.ldiff x (freem (S p) (h :: P')) = N.ldiff x R').
        { intros x Hx. apply ldiff_agree. intros k Hk. unfold R'. rewrite !tb_freem, freeb_cons_S.
          assert (Hle : k <= lead w).
          { assert (touch (w :: X) k) by (exists x; auto). apply (touch_le_top _ _ Hc H). }
          replace (lead h <? k) with false by (symmetry; apply Nat.ltb_ge; lia).
          rewrite andb_false_r. simpl. apply orb_false_r. }
        split.
        * intro Hv. apply span_cons in Hv. destruct Hv as [Hv|Hv].
          -- apply HI' in Hv. destruct Hv as (x & Hx & ->). exists x.
             assert (Hx' : span (w :: X) x) by (apply span_cons; left; exact Hx).
             split; [exact Hx' | symmetry; apply Hagree; exact Hx'].
          -- assert (Hv' : span P' (N.lxor v (N.ldiff w R'))).
             { replace (N.lxor v (N.ldiff w R')) with (N.lxor (N.lxor v h) (N.lxor h (N.ldiff w R'))) by xsolve.
               apply span_xor; assumption. }
             apply HI' in Hv'. destruct Hv' as (x & Hx & Heq). exists (N.lxor x w).
             assert (Hx' : span (w :: X) (N.lxor x w)) by (apply span_cons; right; rewrite xor_cancel; exact Hx).
             split; [exact Hx'|]. rewrite (Hagree _ Hx'), ldiff_xor, <- Heq. symmetry. apply xor_cancel.
        * intros (x & Hx & ->). rewrite (Hagree x Hx). apply span_cons in Hx. destruct Hx as [Hx|Hx].
          -- apply span_cons. left. apply HI'. exists x. auto.
          -- apply span_cons. right.
             assert (H1 : span P' (N.ldiff (N.lxor x w) R')) by (apply HI'; exists (N.lxor x w); auto).
             rewrite ldiff_xor in H1.
             replace (N.lxor (N.ldiff x R') h) with (N.lxor (N.lxor (N.ldiff x R') (N.ldiff w R')) (N.lxor h (N.ldiff w R'))) by xsolve.
             apply span_xor; assumption.
  Qed.

  (* ----- the second statement, one level up ----- *)
  Lemma step_II : forall U z p, canonical U -> sz (ins z U) < S m -> SII U z p.
  Proof.
    intros U z p HcU Hsz. destruct (lt_dec (sz (ins z U)) m) as [Hlt|Hge]; [apply J_SII; assumption|].
    assert (Hm : sz (ins z U) = m) by lia. clear Hsz Hge. intros Hlen k Hk.
    pose proof (canonical_ins z U HcU) as HcZ.
    destruct (ins z U) as [|h Z'] eqn:EZ.
    - assert (HU : U = []).
      { pose proof (length_ins_ge z U) as H. rewrite EZ in H. destruct U; [reflexivity | simpl in H; lia]. }
      subst U. rewrite fr_nil in *. unfold freeb, ff, pures in *. simpl in *. rewrite orb_false_r in *.
      apply Nat.leb_le in Hk. apply Nat.leb_le. rewrite Nat.sub_0_r in Hk.
      pose proof (pow2_mono p (S p) ltac:(lia)). simpl in H. lia.
    - simpl sz in Hm. pose proof (sz_tl h Z' HcZ) as HszZ'. pose proof (sz_pia h Z' HcZ) as HszP. simpl sz in HszZ', HszP.
      destruct (le_lt_dec (sz U) (lead h)) as [Hnew|Hold].
      + (* the new vector carries the top square *)
        destruct (ins_tl_new z U h Z' HcU EZ Hnew) as [-> Hzb].
        destruct (lead h - 1 <=? reach p (fr p U)) eqn:T.
        * rewrite (fr_loose_S p h U HcZ T), (pia_ins_new z U h U HcU EZ Hnew).
          apply (J_SII U (clr (lead h) z) p HcU); [|exact Hlen | exact Hk].
          rewrite <- (pia_ins_new z U h U HcU EZ Hnew). lia.
        * destruct (pinned_shape p h U HcZ T) as (h' & Hfr & _). rewrite Hfr, freeb_cons_S, Hk. reflexivity.
      + (* the board already had the top square *)
        destruct U as [|wU U']; [simpl in Hold; lia|].
        destruct (ins_tl_old z wU U' h Z' HcU EZ Hold) as (Hl & HZ' & Hdiff).
        destruct p as [|p]; [simpl in Hlen; lia|]. simpl in Hlen.
        pose proof (canonical_tl wU U' HcU) as HcU'. pose proof (canonical_tl h Z' HcZ) as HcZ'.
        set (z0 := if tb z (lead wU) then N.lxor z wU else z) in *.
        assert (HszZ0 : sz (ins z0 U') < m) by (rewrite <- HZ'; lia).
        assert (HlenU' : length U' <= p) by lia.
        assert (HszU' : sz U' < m) by (pose proof (sz_tl wU U' HcU); simpl in *; lia).
        pose proof (J_SII U' z0 p HcU' HszZ0 HlenU') as HII. rewrite <- HZ' in HII.
        pose proof (J_reach_add U' z0 p HcU' HszZ0 HlenU') as Hreach. rewrite <- HZ' in Hreach.
        pose proof (J_len_add U' z0 p HcU' HszZ0 HlenU') as Hlenadd. rewrite <- HZ' in Hlenadd.
        assert (HlenZ' : length Z' <= S p).
        { pose proof (length_ins_le z (wU :: U')) as H. rewrite EZ in H. simpl in H. lia. }
        assert (Hsub : sub U' Z') by (rewrite HZ'; apply sub_ins).
        destruct (lead wU - 1 <=? reach p (fr p U')) eqn:TU.
        * (* loose in U, so loose in Z *)
          rewrite (fr_loose_S p wU U' HcU TU) in Hk.
          assert (TZ : (lead h - 1 <=? reach (S p) (fr (S p) Z')) = true).
          { apply Nat.leb_le. apply Nat.leb_le in TU. rewrite Hl. lia. }
          rewrite (fr_loose_S (S p) h Z' HcZ TZ), (pia_ins_old z wU U' h Z' HcU EZ Hl).
          apply (J_SII (pia (wU :: U')) (clr (lead wU) z) (S p) (canonical_pia _)); [| |exact Hk].
          -- rewrite <- (pia_ins_old z wU U' h Z' HcU EZ Hl). lia.
          -- pose proof (length_pia (wU :: U')) as H. simpl in H. lia.
        * (* pinned in U *)
          destruct (pinned_shape p wU U' HcU TU) as (hU & HfrU & HlU & HhU0 & HsU).
          rewrite HfrU, freeb_cons_S in Hk.
          assert (Hff : ff p (fr p U') <= ff (S p) (fr (S p) Z')) by (unfold ff; lia).
          pose proof (pow2_mono _ _ Hff) as Hpow.
          pose proof (J_SI U' p HcU' HszU' HlenU') as HIU'.
          assert (TUlt : reach p (fr p U') < lead wU - 1) by (apply Nat.leb_gt; exact TU).
          destruct (lead h - 1 <=? reach (S p) (fr (S p) Z')) eqn:TZ.
          -- (* loose in Z *)
             rewrite (fr_loose_S (S p) h Z' HcZ TZ), (pia_cons h Z' HcZ).
             assert (Ecl : ins (clr (lead h) h) Z' = ins (clr (lead wU) wU) Z').
             { rewrite Hl. apply ins_cong; [exact HcZ'|]. rewrite <- clr_xor, clr_keep; [exact Hdiff|].
               apply (span_tl_bit h Z' _ HcZ Hdiff). lia. }
             rewrite Ecl.
             assert (HszY : sz (ins (clr (lead wU) wU) Z') < m).
             { rewrite <- Ecl, <- (pia_cons h Z' HcZ). lia. }
             apply orb_true_iff in Hk. destruct Hk as [Hk|Hk].
             ++ apply (J_SII Z' (clr (lead wU) wU) (S p) HcZ' HszY HlenZ'). apply HII. exact Hk.
             ++ apply andb_true_iff in Hk. destruct Hk as [Hk Hk3]. apply andb_true_iff in Hk. destruct Hk as [Hu Hk2].
                apply Nat.ltb_lt in Hk2. apply Nat.leb_le in Hk3. rewrite HlU in Hk2, Hk3.
                destruct (pure_rho p wU U' hU HcU HIU' TU HlU Hu HsU) as (x & Hx & Hrho).
                set (rho := N.lxor (clr (lead wU) wU) x) in *.
                assert (Erho : ins (clr (lead wU) wU) Z' = ins rho Z').
                { apply ins_cong; [exact HcZ'|]. unfold rho. rewrite xor_cancel_l. apply Hsub. exact Hx. }
                rewrite Erho in HszY. rewrite Erho.
                assert (Hbits : forall j, tb rho j = true -> freeb (S p) (fr (S p) Z') j = true).
                { intros j Hjb. apply HII. rewrite <- tb_freem. apply (ldiff_zero_bits _ _ Hrho j Hjb). }
                rewrite (J_SIII Z' rho (S p) HcZ' HszY HlenZ' Hbits).
                pose proof (J_SIV Z' (S p) HcZ' ltac:(lia) HlenZ') as HIV.
                apply Nat.leb_le in TZ. rewrite Hl in TZ.
                apply freeb_top.
                ** assert (maxl (pures (fr (S (S p)) Z')) < lead wU); [|lia].
                   apply maxl_lt; [|lia]. intros j Hjj. apply (pures_fr_lt (S (S p)) Z' (lead wU) j HcZ'); [lia | exact Hjj].
                ** lia.
          -- (* pinned in Z *)
             destruct (pinned_shape (S p) h Z' HcZ TZ) as (hZ & HfrZ & HlZ & HhZ0 & HsZ).
             rewrite HfrZ, freeb_cons_S.
             apply orb_true_iff in Hk. destruct Hk as [Hk|Hk]; [rewrite (HII k Hk); reflexivity|].
             apply andb_true_iff in Hk. destruct Hk as [Hk Hk3]. apply andb_true_iff in Hk. destruct Hk as [Hu Hk2].
             apply Nat.ltb_lt in Hk2. apply Nat.leb_le in Hk3.
             pose proof (J_SI Z' (S p) HcZ' ltac:(lia) HlenZ') as HIZ'.
             assert (HuZ : is_unit hZ = true).
             { exact (pure_carries p (S p) wU U' h Z' hU hZ HcU HcZ Hl Hdiff Hsub HIU' HIZ' HII TU HlU HsU TZ HfrZ HlZ HsZ Hu). }
             rewrite HuZ. apply orb_true_iff. right. simpl.
             apply andb_true_iff. split; [apply Nat.ltb_lt; lia | apply Nat.leb_le; lia].
  Qed.

  (* ----- the third statement, one level up ----- *)
  Lemma step_III : forall U z p, canonical U -> sz (ins z U) < S m -> SIII U z p.
  Proof.
    intros U z p HcU Hsz. destruct (lt_dec (sz (ins z U)) m) as [Hlt|Hge]; [apply J_SIII; assumption|].
    assert (Hm : sz (ins z U) = m) by lia. clear Hsz Hge. intros Hlen Hz.
    destruct (span_dec U z HcU) as [Hin|Hout]; [rewrite (ins_in_span z U HcU Hin); reflexivity|].
    pose proof (canonical_ins z U HcU) as HcZ.
    pose proof (span_ins_self z U) as HzZ.
    pose proof (length_ins_out z U HcU Hout) as HlenZ.
    destruct (ins z U) as [|h Z'] eqn:EZ; [simpl in HlenZ; lia|].
    simpl sz in Hm. pose proof (sz_tl h Z' HcZ) as HszZ'. pose proof (sz_pia h Z' HcZ) as HszP. simpl sz in HszZ', HszP.
    destruct (le_lt_dec (sz U) (lead h)) as [Hnew|Hold].
    - (* the new vector carries the top square *)
      destruct (ins_tl_new z U h Z' HcU EZ Hnew) as [-> Hzb].
      assert (T : (lead h - 1 <=? reach p (fr p U)) = true).
      { apply Nat.leb_le. pose proof (freeb_le_reach _ _ _ (Hz _ Hzb)). lia. }
      rewrite (fr_loose_S p h U HcZ T), (pia_ins_new z U h U HcU EZ Hnew).
      apply (J_SIII U (clr (lead h) z) p HcU); [|exact Hlen|].
      + rewrite <- (pia_ins_new z U h U HcU EZ Hnew). lia.
      + intros j Hjb. apply Hz. apply (tb_clr_true _ _ _ Hjb).
    - (* the board already had the top square *)
      destruct U as [|wU U']; [simpl in Hold; lia|].
      destruct (ins_tl_old z wU U' h Z' HcU EZ Hold) as (Hl & HZ' & Hdiff).
      destruct p as [|p]; [simpl in Hlen; lia|]. simpl in Hlen.
      pose proof (canonical_tl wU U' HcU) as HcU'. pose proof (canonical_tl h Z' HcZ) as HcZ'.
      assert (HlenU' : length U' <= p) by lia.
      assert (HszU' : sz U' < m) by (pose proof (sz_tl wU U' HcU); simpl in *; lia).
      assert (HlenZ' : length Z' <= S p) by (simpl in HlenZ; lia).
      pose proof (sz_pia wU U' HcU) as HszPU. simpl sz in HszPU.
      destruct (lead wU - 1 <=? reach p (fr p U')) eqn:TU.
      + (* loose in U *)
        rewrite (fr_loose_S p wU U' HcU TU) in Hz.
        set (z0 := if tb z (lead wU) then N.lxor z wU else z) in *.
        assert (HszZ0 : sz (ins z0 U') < m) by (rewrite <- HZ'; lia).
        pose proof (J_reach_add U' z0 p HcU' HszZ0 HlenU') as Hreach. rewrite <- HZ' in Hreach.
        pose proof (J_reach_up U' p HcU' HszU' HlenU') as Hreach2.
        apply Nat.leb_le in TU.
        assert (TU2 : (lead wU - 1 <=? reach (S p) (fr (S p) U')) = true) by (apply Nat.leb_le; lia).
        assert (TZ : (lead h - 1 <=? reach (S p) (fr (S p) Z')) = true) by (apply Nat.leb_le; rewrite Hl; lia).
        rewrite (fr_loose_S (S p) wU U' HcU TU2), (fr_loose_S (S p) h Z' HcZ TZ), (pia_ins_old z wU U' h Z' HcU EZ Hl).
        apply (J_SIII (pia (wU :: U')) (clr (lead wU) z) (S p) (canonical_pia _)).
        * rewrite <- (pia_ins_old z wU U' h Z' HcU EZ Hl). lia.
        * pose proof (length_pia (wU :: U')) as H. simpl in H. lia.
        * intros j Hjb. apply Hz. apply (tb_clr_true _ _ _ Hjb).
      + (* pinned in U *)
        destruct (pinned_shape p wU U' HcU TU) as (hU & HfrU & HlU & HhU0 & HsU).
        rewrite HfrU in Hz.
        pose proof (pinned_not_free p wU U' TU) as Hnf.
        assert (Hzb : tb z (lead wU) = false).
        { destruct (tb z (lead wU)) eqn:E; [|reflexivity]. specialize (Hz _ E).
          rewrite freeb_cons_S, Hnf, HlU, Nat.ltb_irrefl, andb_false_r in Hz. discriminate. }
        rewrite Hzb in HZ'.
        assert (Hzfree : forall j, tb z j = true -> freeb p (fr p U') j = true).
        { intros j Hjb. pose proof (Hz j Hjb) as Hf. rewrite freeb_cons_S in Hf.
          assert (Hle : j <= lead h).
          { assert (Ht : touch (h :: Z') j) by (exists z; auto). apply (touch_le_top _ _ HcZ Ht). }
          assert (Hne : j <> lead wU) by (intros ->; rewrite Hzb in Hjb; discriminate).
          replace (lead hU <? j) with false in Hf by (symmetry; apply Nat.ltb_ge; lia).
          rewrite andb_false_r, orb_false_r in Hf. exact Hf. }
        assert (HszZ0 : sz (ins z U') < m) by (rewrite <- HZ'; lia).
        pose proof (J_SIII U' z p HcU' HszZ0 HlenU' Hzfree) as Elow. rewrite <- HZ' in Elow.
        assert (Ecl : ins (clr (lead h) h) Z' = ins (clr (lead wU) wU) Z').
        { rewrite Hl. apply ins_cong; [exact HcZ'|]. rewrite <- clr_xor, clr_keep; [exact Hdiff|].
          apply (span_tl_bit h Z' _ HcZ Hdiff). lia. }
        destruct (lead wU - 1 <=? reach (S p) (fr (S p) U')) eqn:TU2.
        * (* loose with one more register *)
          assert (TZ : (lead h - 1 <=? reach (S p) (fr (S p) Z')) = true) by (rewrite Hl, Elow; exact TU2).
          rewrite (fr_loose_S (S p) wU U' HcU TU2), (fr_loose_S (S p) h Z' HcZ TZ).
          rewrite (pia_cons wU U' HcU), (pia_cons h Z' HcZ), Ecl.
          assert (EY : ins (clr (lead wU) wU) Z' = ins z (ins (clr (lead wU) wU) U')).
          { rewrite HZ'. apply ins_comm. exact HcU'. }
          rewrite EY.
          apply (J_SIII (ins (clr (lead wU) wU) U') z (S p) (canonical_ins _ _ HcU')).
          -- rewrite <- EY, <- Ecl, <- (pia_cons h Z' HcZ). lia.
          -- pose proof (length_ins_le (clr (lead wU) wU) U'). lia.
          -- intros j Hjb. apply (J_SII U' (clr (lead wU) wU) p HcU'); [|exact HlenU' | apply Hzfree; exact Hjb].
             rewrite <- (pia_cons wU U' HcU). lia.
        * (* pinned with one more register *)
          assert (TZ : (lead h - 1 <=? reach (S p) (fr (S p) Z')) = false) by (rewrite Hl, Elow; exact TU2).
          pose proof (J_SI Z' (S p) HcZ' ltac:(lia) HlenZ') as HIZ'.
          rewrite (fr_cons_S (S p) h Z' HcZ), TZ, (fr_cons_S (S p) wU U' HcU), TU2.
          rewrite <- Elow.
          apply ins_cong; [apply canonical_fr|]. rewrite <- ldiff_xor.
          apply HIZ'. exists (N.lxor h wU). split; [exact Hdiff | reflexivity].
  Qed.

  Lemma reach_nil : forall p, reach p [] = 2 ^ p - 1.
  Proof. intro p. unfold reach, ff, pures. simpl. rewrite Nat.sub_0_r. reflexivity. Qed.
  Lemma ff_nil : forall p, ff p [] = p.
  Proof. intro p. unfold ff. simpl. apply Nat.sub_0_r. Qed.

  (* ----- the fourth statement, one level up ----- *)
  Lemma step_IV : forall U p, canonical U -> sz U < S m -> SIV U p.
  Proof.
    intros U p HcU Hsz. destruct (lt_dec (sz U) m) as [Hlt|Hge]; [apply J_SIV; assumption|].
    assert (Hm : sz U = m) by lia. clear Hsz Hge. intros Hlen.
    destruct U as [|wU U'].
    - rewrite !fr_nil, !reach_nil, ff_nil, pow2_S. pose proof (pow2_pos p). lia.
    - destruct p as [|p]; [simpl in Hlen; lia|]. simpl in Hlen. simpl sz in Hm.
      pose proof (canonical_tl wU U' HcU) as HcU'.
      assert (HlenU' : length U' <= p) by lia.
      assert (HszU' : sz U' < m) by (pose proof (sz_tl wU U' HcU); simpl in *; lia).
      assert (HszU'' : sz U' <= lead wU) by (pose proof (sz_tl wU U' HcU); simpl in *; lia).
      pose proof (J_SIV U' p HcU' HszU' HlenU') as HIVu.
      pose proof (J_len_up U' p HcU' HszU' HlenU') as Hlenu.
      pose proof (length_fr p U' HcU') as HlenP.
      assert (Hff : S (ff p (fr p U')) <= ff (S p) (fr (S p) U')) by (unfold ff; lia).
      pose proof (pow2_mono _ _ Hff) as Hpow. rewrite pow2_S in Hpow.
      pose proof (sz_pia wU U' HcU) as HszP. simpl sz in HszP.
      destruct (lead wU - 1 <=? reach p (fr p U')) eqn:TU.
      + (* loose *)
        assert (TU2 : (lead wU - 1 <=? reach (S p) (fr (S p) U')) = true).
        { apply Nat.leb_le. apply Nat.leb_le in TU. lia. }
        rewrite (fr_loose_S p wU U' HcU TU), (fr_loose_S (S p) wU U' HcU TU2).
        apply (J_SIV (pia (wU :: U')) (S p) (canonical_pia _)); [lia|].
        pose proof (length_pia (wU :: U')) as H. simpl in H. lia.
      + (* pinned *)
        destruct (pinned_shape p wU U' HcU TU) as (hU & HfrU & HlU & HhU0 & HsU).
        rewrite HfrU, ff_cons_S.
        rewrite (reach_cons_S p hU (fr p U')) by (intros j Hjj; rewrite HlU; apply (pures_fr_lt p U' (lead wU) j HcU' HszU'' Hjj)).
        assert (TUlt : reach p (fr p U') < lead wU - 1) by (apply Nat.leb_gt; exact TU).
        destruct (lead wU - 1 <=? reach (S p) (fr (S p) U')) eqn:TU2.
        * (* loose with one more register *)
          rewrite (fr_loose_S (S p) wU U' HcU TU2), (pia_cons wU U' HcU).
          apply Nat.leb_le in TU2.
          assert (HszY : sz (ins (clr (lead wU) wU) U') < m) by (rewrite <- (pia_cons wU U' HcU); lia).
          destruct (is_unit hU) eqn:Hu.
          -- pose proof (J_SI U' p HcU' HszU' HlenU') as HIU'.
             destruct (pure_rho p wU U' hU HcU HIU' TU HlU Hu HsU) as (x & Hx & Hrho).
             set (rho := N.lxor (clr (lead wU) wU) x) in *.
             assert (Erho : ins (clr (lead wU) wU) U' = ins rho U').
             { apply ins_cong; [exact HcU'|]. unfold rho. rewrite xor_cancel_l. exact Hx. }
             rewrite Erho in HszY. rewrite Erho.
             assert (Hbits : forall j, tb rho j = true -> freeb (S p) (fr (S p) U') j = true).
             { intros j Hjb. apply (J_free_up U' p HcU' HszU' HlenU'). rewrite <- tb_freem. apply (ldiff_zero_bits _ _ Hrho j Hjb). }
             rewrite (J_SIII U' rho (S p) HcU' HszY ltac:(lia) Hbits).
             pose proof (J_SIV U' (S p) HcU' HszU' ltac:(lia)) as HIV2. lia.
          -- pose proof (J_reach_add U' (clr (lead wU) wU) (S p) HcU' HszY ltac:(lia)). lia.
        * (* pinned with one more register *)
          destruct (pinned_shape (S p) wU U' HcU TU2) as (hU2 & HfrU2 & HlU2 & HhU20 & HsU2).
          rewrite HfrU2.
          rewrite (reach_cons_S (S p) hU2 (fr (S p) U')) by (intros j Hjj; rewrite HlU2; apply (pures_fr_lt (S p) U' (lead wU) j HcU' HszU'' Hjj)).
          assert (TU2lt : reach (S p) (fr (S p) U') < lead wU - 1) by (apply Nat.leb_gt; exact TU2).
          destruct (is_unit hU) eqn:Hu.
          -- assert (Hu2 : is_unit hU2 = true).
             { assert (Hself : span U' (N.lxor wU wU)) by (rewrite N.lxor_nilpotent; apply span_0).
               assert (Hsub : sub U' U') by (intros v Hv; exact Hv).
               exact (pure_carries p (S p) wU U' wU U' hU hU2 HcU HcU eq_refl Hself Hsub
                        (J_SI U' p HcU' HszU' HlenU') (J_SI U' (S p) HcU' HszU' ltac:(lia))
                        (J_free_up U' p HcU' HszU' HlenU') TU HlU HsU TU2 HfrU2 HlU2 HsU2 Hu). }
             rewrite Hu2. lia.
          -- destruct (is_unit hU2); lia.
  Qed.
End BelowJ.

Lemma J_all : forall m, J m.
Proof.
  induction m as [|m IH]; unfold J.
  - split; [|split; [|split]]; intros; lia.
  - split; [|split; [|split]]; [apply (step_I m IH) | apply (step_II m IH) | apply (step_III m IH) | apply (step_IV m IH)].
Qed.

(* ---------- the four statements, for every board ---------- *)

Theorem frozen_is_cleared : forall X p, canonical X -> length X <= p ->
  forall v, span (fr p X) v <-> exists x, span X x /\ v = N.ldiff x (freem p (fr p X)).
Proof. intros X p Hc. apply (proj1 (J_all (S (sz X))) X p Hc). lia. Qed.

Theorem free_stays_free : forall U z p, canonical U -> length U <= p ->
  forall k, freeb p (fr p U) k = true -> freeb (S p) (fr (S p) (ins z U)) k = true.
Proof. intros U z p Hc. apply (proj1 (proj2 (J_all (S (sz (ins z U))))) U z p Hc). lia. Qed.

Theorem free_vector_changes_nothing : forall U z p, canonical U -> length U <= p ->
  (forall k, tb z k = true -> freeb p (fr p U) k = true) -> fr (S p) (ins z U) = fr (S p) U.
Proof. intros U z p Hc. apply (proj1 (proj2 (proj2 (J_all (S (sz (ins z U)))))) U z p Hc). lia. Qed.

Theorem one_more_register_lifts_the_reach : forall U p, canonical U -> length U <= p ->
  reach p (fr p U) + 2 ^ ff p (fr p U) <= reach (S p) (fr (S p) U).
Proof. intros U p Hc. apply (proj2 (proj2 (proj2 (J_all (S (sz U))))) U p Hc). lia. Qed.

Lemma fr_eq_lmap : forall X p, canonical X -> length X <= p ->
  fr p X = lmap (fun v => N.ldiff v (freem p (fr p X))) X.
Proof.
  intros X p Hc Hlen. apply SI_eq; [exact Hc | | exact Hlen]. intro H. apply (frozen_is_cleared X p Hc H).
Qed.

Lemma free_up : forall U p, canonical U -> length U <= p ->
  forall k, freeb p (fr p U) k = true -> freeb (S p) (fr (S p) U) k = true.
Proof. intros U p Hc Hlen k Hk. pose proof (free_stays_free U 0%N p Hc Hlen k Hk) as H. rewrite ins_zero in H. exact H. Qed.

(* ------------------------------------------------------------------ *)
(* Part 6. Whole answers lie inside the reach; a query leaves the frozen part alone. *)
(* ------------------------------------------------------------------ *)

(* ---------- whole answers ---------- *)

Lemma ldiff_e_in : forall R k, tb R k = true -> N.ldiff (e k) R = 0%N.
Proof.
  intros R k H. apply zero_no_bits. intro j. rewrite tb_ldiff, tb_e.
  destruct (Nat.eqb_spec j k) as [->|Hne]; [rewrite H; reflexivity | reflexivity].
Qed.

Lemma clr_e_same : forall a, clr a (e a) = 0%N.
Proof.
  intro a. apply zero_no_bits. intro j. rewrite tb_clr, tb_e. destruct (Nat.eqb j a); reflexivity.
Qed.

Lemma clr_e_other : forall a k, k <> a -> clr a (e k) = e k.
Proof. intros a k H. apply clr_keep. rewrite tb_e. apply Nat.eqb_neq. lia. Qed.

(* No whole answer is past the reach, and the square after a whole answer is free. *)
Theorem whole_answers_are_inside_the_reach : forall p X k, canonical X -> length X <= p -> span X (e k) ->
  k <= reach p (fr p X) /\ freeb p (fr p X) (S k) = true.
Proof.
  intros p X. remember (sz X) as n eqn:Hn. revert p X Hn.
  induction n as [n IH] using lt_wf_ind. intros p X Hn k Hc Hlen Hk. subst n.
  destruct X as [|w X]; [apply span_nil in Hk; exfalso; apply (e_nonzero k); exact Hk|].
  destruct p as [|p]; [simpl in Hlen; lia|]. simpl in Hlen.
  pose proof (canonical_tl w X Hc) as HcX. pose proof (sz_tl w X Hc) as HszX. pose proof (sz_pia w X Hc) as HszP.
  assert (HszX' : sz X <= lead w) by (simpl in HszX; lia).
  pose proof (pow2_pos (ff p (fr p X))) as Hpos.
  destruct (Nat.eq_dec k (lead w)) as [->|Hne].
  - (* the top square is whole *)
    assert (Hw : w = e (lead w)) by (apply unit_head_eq, (unit_head w X Hc Hk)).
    destruct (lead w - 1 <=? reach p (fr p X)) eqn:T.
    + rewrite (fr_loose_S p w X Hc T), (pia_cons w X Hc).
      assert (E0 : clr (lead w) w = 0%N).
      { rewrite <- (clr_e_same (lead w)). rewrite <- Hw. reflexivity. }
      rewrite E0, ins_zero.
      pose proof (one_more_register_lifts_the_reach X p HcX ltac:(lia)) as HIV.
      apply Nat.leb_le in T.
      split; [lia|]. apply freeb_top; [|lia].
      apply maxl_lt; [|lia]. intros j Hj. pose proof (pures_fr_lt (S p) X (lead w) j HcX HszX' Hj). lia.
    + destruct (pinned_shape p w X Hc T) as (h & Hfr & Hl & Hh0 & Hs).
      pose proof (pinned_not_free p w X T) as Hnf.
      assert (Hd : N.ldiff w (freem p (fr p X)) = e (lead w)).
      { rewrite <- (ldiff_e_out (freem p (fr p X)) (lead w)) by (rewrite tb_freem; exact Hnf).
        rewrite <- Hw. reflexivity. }
      rewrite Hd in Hs.
      assert (Hu : is_unit h = true).
      { assert (HcP : canonical (h :: fr p X)) by (rewrite <- Hfr; apply canonical_fr).
        apply (unit_head h (fr p X) HcP). rewrite Hl.
        replace (e (lead w)) with (N.lxor h (N.lxor h (e (lead w)))) by (apply xor_cancel_l).
        apply span_x; [left; reflexivity|]. apply (span_mono (fr p X)); [intros y Hy; right; exact Hy | exact Hs]. }
      rewrite Hfr.
      rewrite (reach_cons_S p h (fr p X)) by (intros j Hj; rewrite Hl; apply (pures_fr_lt p X (lead w) j HcX HszX' Hj)).
      rewrite freeb_cons_S, Hu, Hl.
      split; [lia|]. apply orb_true_iff. right.
      apply andb_true_iff. split; [apply andb_true_iff; split; [reflexivity | apply Nat.ltb_lt; lia] | apply Nat.leb_le; lia].
  - (* a square behind the top is whole *)
    assert (Hlt : k < lead w).
    { assert (Ht : touch (w :: X) k) by (exists (e k); split; [exact Hk | rewrite tb_e; apply Nat.eqb_refl]).
      pose proof (touch_le_top _ _ Hc Ht) as H. simpl in H. lia. }
    assert (HkX : span X (e k)).
    { apply (span_hd_split w X (e k) Hc). split; [exact Hk|]. rewrite tb_e. apply Nat.eqb_neq. lia. }
    destruct (lead w - 1 <=? reach p (fr p X)) eqn:T.
    + rewrite (fr_loose_S p w X Hc T).
      apply (IH (sz (pia (w :: X))) HszP (S p) (pia (w :: X)) eq_refl k (canonical_pia _)).
      * pose proof (length_pia (w :: X)) as H. simpl in H. lia.
      * unfold pia. apply (span_lmap _ _ _ (linear_clr _)). exists (e k). split; [exact Hk|].
        symmetry. apply clr_e_other. simpl. lia.
    + destruct (pinned_shape p w X Hc T) as (h & Hfr & Hl & Hh0 & Hs).
      destruct (IH (sz X) HszX p X eq_refl k HcX ltac:(lia) HkX) as [H1 H2].
      rewrite Hfr.
      rewrite (reach_cons_S p h (fr p X)) by (intros j Hj; rewrite Hl; apply (pures_fr_lt p X (lead w) j HcX HszX' Hj)).
      rewrite freeb_cons_S, H2. split; [|reflexivity].
      destruct (is_unit h); [|exact H1]. rewrite Hl. lia.
Qed.

(* The gate at k is open when k is 1 or the answer before k is whole. *)
Definition gate (W : list N) (k : nat) : Prop := k = 1 \/ span W (e (k - 1)).

Lemma gate_reach : forall p W k, canonical W -> length W <= p -> 1 <= k -> gate W k -> k - 1 <= reach p (fr p W).
Proof.
  intros p W k Hc Hlen Hk [->|Hg]; [simpl; lia|].
  apply (whole_answers_are_inside_the_reach p W (k - 1) Hc Hlen Hg).
Qed.

Lemma gate_free : forall p W k, canonical W -> length W <= p -> 1 <= k -> gate W k -> freeb p (fr p W) k = true.
Proof.
  intros p W k Hc Hlen Hk [->|Hg].
  - unfold freeb. pose proof (pow2_pos (ff p (fr p W))).
    replace (1 <=? 2 ^ ff p (fr p W)) with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
  - destruct (whole_answers_are_inside_the_reach p W (k - 1) Hc Hlen Hg) as [_ H].
    replace (S (k - 1)) with k in H by lia. exact H.
Qed.

(* ---------- a query changes nothing ---------- *)

Lemma lead_hd_bound : forall v W h Z a, canonical W -> ins v W = h :: Z ->
  (forall j, touch W j -> j <= a) -> (forall j, tb v j = true -> j <= a) -> lead h <= a.
Proof.
  intros v W h Z a Hc E HW Hv.
  assert (HcZ : canonical (h :: Z)) by (rewrite <- E; apply canonical_ins, Hc).
  pose proof (touch_top h Z HcZ) as Ht. rewrite <- E in Ht. apply touch_ins in Ht.
  destruct Ht as [Ht|Ht]; [apply HW; exact Ht | apply Hv; exact Ht].
Qed.

Lemma touch_lt_sz : forall X j, canonical X -> touch X j -> j < sz X.
Proof. intros. apply sz_touch; assumption. Qed.

Lemma hd_diff_in_tl : forall h Z v, canonical (h :: Z) -> span (h :: Z) v -> tb v (lead h) = true -> span Z (N.lxor h v).
Proof.
  intros h Z v Hc Hv Hb. apply (span_hd_split h Z _ Hc). split.
  - apply span_xor; [apply span_in; left; reflexivity | exact Hv].
  - rewrite tb_xor, Hb, (lead_bit h (proj1 (canonical_hd h Z Hc))). reflexivity.
Qed.

Lemma query_keeps_aux : forall n W u k p, canonical W -> 1 <= k -> gate W k ->
  length (ins u W) <= p -> length (ins (N.lxor u (e k)) W) <= p -> sz (ins u W) <= n ->
  fr p (ins u W) = fr p (ins (N.lxor u (e k)) W).
Proof.
  induction n as [n IH] using lt_wf_ind. intros W u k p HcW Hk Hg Hlen Hlen' Hsz.
  destruct (span_dec W (e k) HcW) as [Hin|Hout].
  { f_equal. apply ins_cong; [exact HcW|]. rewrite xor_cancel_l. exact Hin. }
  pose proof (canonical_ins u W HcW) as HcX. pose proof (canonical_ins (N.lxor u (e k)) W HcW) as HcX'.
  pose proof (span_ins_self u W) as HuX. pose proof (span_ins_self (N.lxor u (e k)) W) as HuX'.
  pose proof (sz_ins_ge u W HcW) as HszW.
  assert (HWtouch : forall j, touch W j -> j < sz (ins u W)).
  { intros j Hj. pose proof (touch_lt_sz W j HcW Hj). lia. }
  assert (Hubits : forall j, tb u j = true -> j < sz (ins u W)).
  { intros j Hj. apply (touch_lt_sz _ j HcX). exists u. auto. }
  destruct (le_lt_dec (sz (ins u W)) k) as [Habove|Hbelow].
  - (* k is past everything on the board *)
    assert (Huk : tb u k = false) by (apply (span_sz_bit _ u k HcX HuX Habove)).
    assert (Hbit : tb (N.lxor u (e k)) k = true) by (rewrite tb_xor, Huk, tb_e, Nat.eqb_refl; reflexivity).
    destruct (ins (N.lxor u (e k)) W) as [|h Z'] eqn:EX'.
    { exfalso. apply span_nil in HuX'. rewrite HuX', tb_0 in Hbit. discriminate. }
    assert (Hlh : lead h = k).
    { assert (H1 : lead h <= k).
      { apply (lead_hd_bound _ W h Z' k HcW EX').
        - intros j Hj. pose proof (HWtouch j Hj). lia.
        - intros j Hj. rewrite tb_xor, tb_e in Hj. destruct (Nat.eq_dec j k) as [Ejk|Hne]; [lia|].
          replace (j =? k) with false in Hj by (symmetry; apply Nat.eqb_neq; exact Hne).
          rewrite xorb_false_r in Hj. pose proof (Hubits j Hj). lia. }
      assert (H2 : k <= lead h).
      { assert (Ht : touch (h :: Z') k) by (exists (N.lxor u (e k)); auto). apply (touch_le_top _ _ HcX' Ht). }
      lia. }
    destruct (ins_tl_new _ W h Z' HcW EX' ltac:(lia)) as [-> _].
    destruct p as [|p]; [simpl in Hlen'; lia|]. simpl in Hlen'.
    assert (T : (lead h - 1 <=? reach p (fr p W)) = true).
    { apply Nat.leb_le. rewrite Hlh. apply (gate_reach p W k HcW ltac:(lia) Hk Hg). }
    rewrite (fr_loose_S p h W HcX' T), (pia_ins_new _ W h W HcW EX' ltac:(lia)), Hlh.
    rewrite clr_xor, (clr_keep k u Huk), clr_e_same, N.lxor_0_r. reflexivity.
  - (* k is on the board or behind its top *)
    destruct (ins u W) as [|hX X1] eqn:EX; [simpl in Hbelow; lia|].
    simpl sz in Hbelow, Hsz, HszW, HWtouch, Hubits.
    pose proof (sz_tl hX X1 HcX) as HszX1. pose proof (sz_pia hX X1 HcX) as HszPX. simpl sz in HszX1, HszPX.
    destruct p as [|p]; [simpl in Hlen; lia|]. simpl in Hlen.
    assert (Hu'bits : forall j, tb (N.lxor u (e k)) j = true -> j <= lead hX).
    { intros j Hj. rewrite tb_xor, tb_e in Hj. destruct (Nat.eq_dec j k) as [Ejk|Hne]; [lia|].
      replace (j =? k) with false in Hj by (symmetry; apply Nat.eqb_neq; exact Hne).
      rewrite xorb_false_r in Hj. pose proof (Hubits j Hj). lia. }
    assert (HWle : forall j, touch W j -> j <= lead hX) by (intros j Hj; pose proof (HWtouch j Hj); lia).
    destruct (le_lt_dec (sz W) (lead hX)) as [HWnew|HWold].
    + (* the top square came with u *)
      destruct (ins_tl_new u W hX X1 HcW EX HWnew) as [-> Hua].
      assert (HlenW : length W <= p) by lia.
      destruct (Nat.eq_dec k (lead hX)) as [Hka|Hka].
      * (* the query takes the top square off *)
        assert (T : (lead hX - 1 <=? reach p (fr p W)) = true).
        { apply Nat.leb_le. rewrite <- Hka. apply (gate_reach p W k HcW HlenW Hk Hg). }
        rewrite (fr_loose_S p hX W HcX T), (pia_ins_new u W hX W HcW EX HWnew).
        rewrite (clr_as_xor (lead hX) u Hua), Hka. reflexivity.
      * assert (Hklt : k < lead hX) by lia.
        assert (Hbit : tb (N.lxor u (e k)) (lead hX) = true).
        { rewrite tb_xor, Hua, tb_e. replace (lead hX =? k) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
        destruct (ins (N.lxor u (e k)) W) as [|hX' X1'] eqn:EX'.
        { exfalso. apply span_nil in HuX'. rewrite HuX', tb_0 in Hbit. discriminate. }
        assert (Hlh : lead hX' = lead hX).
        { pose proof (lead_hd_bound _ W hX' X1' (lead hX) HcW EX' HWle Hu'bits) as H1.
          assert (Ht : touch (hX' :: X1') (lead hX)) by (exists (N.lxor u (e k)); auto).
          pose proof (touch_le_top _ _ HcX' Ht) as H2. simpl in H2. lia. }
        destruct (ins_tl_new _ W hX' X1' HcW EX' ltac:(lia)) as [-> _].
        destruct (lead hX - 1 <=? reach p (fr p W)) eqn:T.
        -- (* loose in both *)
           assert (T' : (lead hX' - 1 <=? reach p (fr p W)) = true) by (rewrite Hlh; exact T).
           rewrite (fr_loose_S p hX W HcX T), (fr_loose_S p hX' W HcX' T').
           rewrite (pia_ins_new u W hX W HcW EX HWnew), (pia_ins_new _ W hX' W HcW EX' ltac:(lia)), Hlh.
           rewrite clr_xor, (clr_e_other (lead hX) k ltac:(lia)).
           apply (IH (sz (ins (clr (lead hX) u) W))); [| exact HcW | exact Hk | exact Hg | | | lia].
           ++ rewrite <- (pia_ins_new u W hX W HcW EX HWnew). lia.
           ++ rewrite <- (pia_ins_new u W hX W HcW EX HWnew). pose proof (length_pia (hX :: W)) as H. simpl in H. lia.
           ++ rewrite <- (clr_e_other (lead hX) k ltac:(lia)), <- clr_xor, <- Hlh.
              rewrite <- (pia_ins_new _ W hX' W HcW EX' ltac:(lia)).
              pose proof (length_pia (hX' :: W)) as H. simpl in H, Hlen'. lia.
        -- (* pinned in both *)
           assert (T' : (lead hX' - 1 <=? reach p (fr p W)) = false) by (rewrite Hlh; exact T).
           rewrite (fr_cons_S p hX W HcX), T, (fr_cons_S p hX' W HcX'), T'.
           apply ins_cong; [apply canonical_fr|]. rewrite <- ldiff_xor.
           set (R' := freem p (fr p W)).
           pose proof (frozen_is_cleared W p HcW HlenW) as HIW. fold R' in HIW.
           assert (Hd1 : span W (N.lxor hX u)) by (apply (hd_diff_in_tl hX W u HcX HuX Hua)).
           assert (Hd2 : span W (N.lxor hX' (N.lxor u (e k)))).
           { apply (hd_diff_in_tl hX' W _ HcX' HuX'). rewrite Hlh. exact Hbit. }
           assert (Hfree : tb R' k = true) by (unfold R'; rewrite tb_freem; apply (gate_free p W k HcW HlenW Hk Hg)).
           assert (Hdec : N.ldiff (N.lxor hX hX') R' =
                          N.ldiff (N.lxor (N.lxor hX u) (N.lxor hX' (N.lxor u (e k)))) R').
           { rewrite !ldiff_xor, (ldiff_e_in R' k Hfree).
             generalize (N.ldiff hX R') (N.ldiff hX' R') (N.ldiff u R'). intros A B C. xsolve. }
           rewrite Hdec. apply HIW. eexists. split; [apply span_xor; [exact Hd1 | exact Hd2] | reflexivity].
    + (* the top square was on W already *)
      destruct W as [|wW W1]; [simpl in HWold; lia|].
      destruct (ins_tl_old u wW W1 hX X1 HcW EX HWold) as (Hl & HX1 & Hdiff).
      pose proof (canonical_tl wW W1 HcW) as HcW1. pose proof (canonical_tl hX X1 HcX) as HcX1.
      set (a := lead wW) in *.
      destruct (ins (N.lxor u (e k)) (wW :: W1)) as [|hX' X1'] eqn:EX'.
      { exfalso. assert (H : span [] wW) by (rewrite <- EX'; apply sub_ins, span_in; left; reflexivity).
        apply span_nil in H. apply (proj1 (canonical_hd wW W1 HcW)). exact H. }
      assert (Hlh' : lead hX' < sz (wW :: W1)).
      { pose proof (lead_hd_bound _ (wW :: W1) hX' X1' (lead hX) HcW EX' HWle Hu'bits). simpl. fold a. lia. }
      destruct (ins_tl_old _ wW W1 hX' X1' HcW EX' Hlh') as (Hl' & HX1' & Hdiff'). fold a in Hl', HX1'.
      pose proof (canonical_tl hX' X1' HcX') as HcX1'.
      simpl in Hlen'.
      assert (HlenX1 : length X1 <= p) by lia. assert (HlenX1' : length X1' <= p) by lia.
      destruct (Nat.eq_dec k a) as [Hka|Hka].
      * (* the query is at the top square: both stay loose *)
        assert (Hgate1 : forall h Z, canonical (h :: Z) -> lead h = a -> sub (wW :: W1) (h :: Z) -> length Z <= p ->
                  (lead h - 1 <=? reach p (fr p Z)) = true).
        { intros h Z Hc Hlead Hsub HlenZ. apply Nat.leb_le. rewrite Hlead, <- Hka.
          destruct Hg as [->|Hg]; [simpl; lia|].
          apply (whole_answers_are_inside_the_reach p Z (k - 1) (canonical_tl h Z Hc) HlenZ).
          apply (span_hd_split h Z _ Hc). split; [apply Hsub; exact Hg|].
          rewrite tb_e. apply Nat.eqb_neq. lia. }
        assert (T : (lead hX - 1 <=? reach p (fr p X1)) = true).
        { apply (Hgate1 hX X1 HcX Hl); [|exact HlenX1]. rewrite <- EX. apply sub_ins. }
        assert (T' : (lead hX' - 1 <=? reach p (fr p X1')) = true).
        { apply (Hgate1 hX' X1' HcX' Hl'); [|exact HlenX1']. rewrite <- EX'. apply sub_ins. }
        rewrite (fr_loose_S p hX X1 HcX T), (fr_loose_S p hX' X1' HcX' T').
        rewrite (pia_ins_old u wW W1 hX X1 HcW EX Hl), (pia_ins_old _ wW W1 hX' X1' HcW EX' Hl').
        fold a. rewrite clr_xor, Hka, clr_e_same, N.lxor_0_r. reflexivity.
      * assert (Hklt : k < a) by (fold a in Hl; lia).
        (* behind the top the two boards are again a query apart *)
        set (u0 := if tb u a then N.lxor u wW else u) in *.
        assert (Eu0 : (if tb (N.lxor u (e k)) a then N.lxor (N.lxor u (e k)) wW else N.lxor u (e k)) = N.lxor u0 (e k)).
        { rewrite tb_xor, tb_e. replace (a =? k) with false by (symmetry; apply Nat.eqb_neq; lia).
          rewrite xorb_false_r. unfold u0. destruct (tb u a); [|reflexivity].
          generalize (e k). intro C. xsolve. }
        rewrite Eu0 in HX1'.
        assert (Hg1 : gate W1 k).
        { destruct Hg as [->|Hg]; [left; reflexivity|]. right.
          apply (span_hd_split wW W1 _ HcW). split; [exact Hg|]. rewrite tb_e. apply Nat.eqb_neq. fold a. lia. }
        assert (Elow : fr p X1 = fr p X1').
        { rewrite HX1, HX1'. apply (IH (sz X1)); [lia | exact HcW1 | exact Hk | exact Hg1 | | | ].
          - rewrite <- HX1. exact HlenX1.
          - rewrite <- HX1'. exact HlenX1'.
          - rewrite <- HX1. lia. }
        destruct (lead hX - 1 <=? reach p (fr p X1)) eqn:T.
        -- (* loose in both *)
           assert (T' : (lead hX' - 1 <=? reach p (fr p X1')) = true) by (rewrite Hl', <- Hl, <- Elow; exact T).
           rewrite (fr_loose_S p hX X1 HcX T), (fr_loose_S p hX' X1' HcX' T').
           rewrite (pia_ins_old u wW W1 hX X1 HcW EX Hl), (pia_ins_old _ wW W1 hX' X1' HcW EX' Hl').
           fold a. rewrite clr_xor, (clr_e_other a k ltac:(lia)).
           apply (IH (sz (ins (clr a u) (pia (wW :: W1))))); [| apply canonical_pia | exact Hk | | | | lia].
           ++ subst a. rewrite <- (pia_ins_old u wW W1 hX X1 HcW EX Hl). lia.
           ++ destruct Hg as [->|Hg]; [left; reflexivity|]. right.
              unfold pia. apply (span_lmap _ _ _ (linear_clr _)). exists (e (k - 1)). split; [exact Hg|].
              symmetry. apply clr_e_other. simpl. fold a. lia.
           ++ subst a. rewrite <- (pia_ins_old u wW W1 hX X1 HcW EX Hl). pose proof (length_pia (hX :: X1)) as H. simpl in H. lia.
           ++ rewrite <- (clr_e_other a k ltac:(lia)), <- clr_xor. subst a.
              rewrite <- (pia_ins_old _ wW W1 hX' X1' HcW EX' Hl').
              pose proof (length_pia (hX' :: X1')) as H. simpl in H. lia.
        -- (* pinned in both *)
           assert (T' : (lead hX' - 1 <=? reach p (fr p X1')) = false) by (rewrite Hl', <- Hl, <- Elow; exact T).
           rewrite (fr_cons_S p hX X1 HcX), T, (fr_cons_S p hX' X1' HcX'), T', <- Elow.
           apply ins_cong; [apply canonical_fr|]. rewrite <- ldiff_xor.
           set (R' := freem p (fr p X1)).
           pose proof (frozen_is_cleared X1 p HcX1 HlenX1) as HI1. fold R' in HI1.
           pose proof (frozen_is_cleared X1' p HcX1' HlenX1') as HI1'. rewrite <- Elow in HI1'. fold R' in HI1'.
           replace (N.lxor hX hX') with (N.lxor (N.lxor hX wW) (N.lxor hX' wW)) by xsolve.
           rewrite ldiff_xor. apply span_xor.
           ++ apply HI1. eexists. split; [exact Hdiff | reflexivity].
           ++ apply HI1'. eexists. split; [exact Hdiff' | reflexivity].
Qed.

(* A query at k passes from W + <u> to W + <u + e_k>, the gate at k being open on W.  It leaves the frozen part alone. *)
Theorem a_query_keeps_the_frozen_part : forall W u k p, canonical W -> 1 <= k -> gate W k ->
  length (ins u W) <= p -> length (ins (N.lxor u (e k)) W) <= p ->
  fr p (ins u W) = fr p (ins (N.lxor u (e k)) W).
Proof. intros W u k p HcW Hk Hg H1 H2. apply (query_keeps_aux (sz (ins u W)) W u k p HcW Hk Hg H1 H2). lia. Qed.

(* ------------------------------------------------------------------ *)
(* Part 7. A part of a board, walked with fewer registers.            *)
(* ------------------------------------------------------------------ *)

(* ---------- a part of a board, with fewer registers ---------- *)

Lemma sub_ins_in : forall z U Z, sub U Z -> span Z z -> sub (ins z U) Z.
Proof.
  intros z U Z Hs Hz v Hv. apply span_ins in Hv. destruct Hv as [Hv|Hv]; [apply Hs; exact Hv|].
  replace v with (N.lxor (N.lxor v z) z) by (apply xor_cancel). apply span_xor; [apply Hs; exact Hv | exact Hz].
Qed.

(* Free squares of a part stay free on the board, given a register for each vector the board has more. *)
Lemma free_stays_free_star : forall n U Z p q, canonical U -> canonical Z -> sub U Z ->
  length U <= p -> length Z + p <= length U + q -> q - p <= n ->
  forall k, freeb p (fr p U) k = true -> freeb q (fr q Z) k = true.
Proof.
  induction n as [|n IH]; intros U Z p q HcU HcZ Hs HlenU Hlen Hn k Hk.
  - pose proof (sub_length U Z HcU HcZ Hs) as Hle.
    assert (q = p) by lia. subst q.
    assert (U = Z) by (apply sub_eq; [exact HcU | exact HcZ | exact Hs | lia]). subst Z. exact Hk.
  - pose proof (sub_length U Z HcU HcZ Hs) as Hle.
    destruct (Nat.eq_dec q p) as [->|Hne].
    + assert (U = Z) by (apply sub_eq; [exact HcU | exact HcZ | exact Hs | lia]). subst Z. exact Hk.
    + destruct (Nat.eq_dec (length Z) (length U)) as [Elen|Elen].
      * assert (U = Z) by (apply sub_eq; [exact HcU | exact HcZ | exact Hs | lia]). subst Z.
        apply (IH U U (S p) q HcU HcU Hs ltac:(lia) ltac:(lia) ltac:(lia)).
        apply (free_up U p HcU HlenU k Hk).
      * assert (HneUZ : U <> Z) by (intros ->; lia).
        destruct (exists_outside U Z HcU HcZ Hs HneUZ) as (z & Hz & Hnz).
        pose proof (length_ins_out z U HcU Hnz) as Hl1.
        apply (IH (ins z U) Z (S p) q (canonical_ins z U HcU) HcZ (sub_ins_in z U Z Hs Hz) ltac:(lia) ltac:(lia) ltac:(lia)).
        apply (free_stays_free U z p HcU HlenU k Hk).
Qed.

Lemma free_star : forall U Z p q, canonical U -> canonical Z -> sub U Z ->
  length U <= p -> length Z + p <= length U + q ->
  forall k, freeb p (fr p U) k = true -> freeb q (fr q Z) k = true.
Proof. intros U Z p q HcU HcZ Hs H1 H2. apply (free_stays_free_star (q - p) U Z p q HcU HcZ Hs H1 H2). lia. Qed.

Lemma reach_star : forall U Z p q, canonical U -> canonical Z -> sub U Z ->
  length U <= p -> length Z + p <= length U + q -> reach p (fr p U) <= reach q (fr q Z).
Proof. intros U Z p q HcU HcZ Hs H1 H2. apply free_sub_reach. apply (free_star U Z p q HcU HcZ Hs H1 H2). Qed.

(* ---------- small facts ---------- *)

Lemma red_id : forall X v, (forall c, In c X -> tb v (lead c) = false) -> red X v = v.
Proof.
  induction X as [|b X IH]; intros v H; simpl; [reflexivity|].
  rewrite (H b (or_introl eq_refl)). apply IH. intros c Hc. apply H. right. exact Hc.
Qed.

Lemma length_pia_exact : forall w X, canonical (w :: X) ->
  length (pia (w :: X)) = if N.eqb w (e (lead w)) then length X else S (length X).
Proof.
  intros w X Hc. rewrite (pia_cons w X Hc). pose proof (canonical_tl w X Hc) as HcX.
  destruct (N.eqb_spec w (e (lead w))) as [E|E].
  - assert (E0 : clr (lead w) w = 0%N) by (rewrite <- (clr_e_same (lead w)), <- E; reflexivity).
    rewrite E0, ins_zero. reflexivity.
  - apply length_ins_out; [exact HcX|]. intro Hin.
    assert (Hred : red X (clr (lead w) w) = clr (lead w) w).
    { apply red_id. intros c Hin'. rewrite tb_clr. destruct (proj2 (canonical_hd w X Hc) c Hin') as (_ & H1 & _).
      rewrite H1. reflexivity. }
    pose proof (red_in_span X _ HcX Hin) as H0. rewrite Hred in H0. apply E.
    apply vext. intro k. rewrite tb_e.
    assert (Hk : tb (clr (lead w) w) k = false) by (rewrite H0; apply tb_0). rewrite tb_clr in Hk.
    destruct (Nat.eqb_spec k (lead w)) as [Ek|Ek].
    + rewrite Ek. apply lead_bit, (canonical_hd w X Hc).
    + rewrite andb_true_r in Hk. exact Hk.
Qed.

Lemma lmap_ext_span : forall g g' X, linear g -> linear g' -> (forall x, span X x -> g x = g' x) -> lmap g X = lmap g' X.
Proof.
  intros g g' X Hg Hg' H. apply sp_ext; [apply canonical_lmap | apply canonical_lmap|]. intro v.
  rewrite (span_lmap g X v Hg), (span_lmap g' X v Hg'). split; intros (x & Hx & ->); exists x; split; auto.
  symmetry. apply H. exact Hx.
Qed.

Lemma cons_as_ins : forall h Z, canonical (h :: Z) -> h :: Z = ins h Z.
Proof.
  intros h Z Hc. apply sp_ext; [exact Hc | apply canonical_ins, (canonical_tl h Z Hc)|]. intro v.
  rewrite span_ins, span_cons. reflexivity.
Qed.

Lemma lmap_members_lt : forall g Z b c, linear g -> (forall v k, tb (g v) k = true -> tb v k = true) ->
  canonical Z -> sz Z <= b -> In c (lmap g Z) -> lead c < b.
Proof.
  intros g Z b c Hg Hbits Hc Hsz Hin.
  assert (Hc0 : c <> 0%N) by (destruct (canonical_lmap g Z) as (_ & Hn & _); apply Hn; exact Hin).
  assert (Hs : span (lmap g Z) c) by (apply span_in; exact Hin).
  apply (span_lmap g Z c Hg) in Hs. destruct Hs as (x & Hx & ->).
  assert (Ht : touch Z (lead (g x))) by (exists x; split; [exact Hx | apply Hbits, lead_bit, Hc0]).
  pose proof (sz_touch Z _ Hc Ht). lia.
Qed.

(* The image of a board under clearing a set of squares that does not hold the top square. *)
Lemma lmap_cons_top : forall Rm h Z, canonical (h :: Z) -> tb Rm (lead h) = false ->
  exists h2, lmap (fun v => N.ldiff v Rm) (h :: Z) = h2 :: lmap (fun v => N.ldiff v Rm) Z /\
             lead h2 = lead h /\
             span (lmap (fun v => N.ldiff v Rm) Z) (N.lxor h2 (N.ldiff h Rm)).
Proof.
  intros Rm h Z Hc Hb. set (g := fun v => N.ldiff v Rm).
  pose proof (proj1 (canonical_hd h Z Hc)) as Hh0. pose proof (canonical_tl h Z Hc) as HcZ.
  assert (Hbit : tb (g h) (lead h) = true) by (unfold g; rewrite tb_ldiff, (lead_bit h Hh0), Hb; reflexivity).
  assert (Hlead : lead (g h) = lead h).
  { apply lead_unique; [exact Hbit|]. intros j Hj. unfold g. rewrite tb_ldiff, (tb_above h j Hj). reflexivity. }
  assert (Hlt : forall c, In c (lmap g Z) -> lead c < lead (g h)).
  { intros c Hin. rewrite Hlead. apply (lmap_members_lt g Z (lead h) c (linear_ldiff Rm)); [| exact HcZ | | exact Hin].
    - intros v k Hk. unfold g in Hk. rewrite tb_ldiff in Hk. apply andb_true_iff in Hk. apply Hk.
    - pose proof (sz_tl h Z Hc) as H. simpl in H. lia. }
  destruct (ins_above (g h) (lmap g Z) (canonical_lmap g Z) (tb_nonzero _ _ Hbit) Hlt) as (Hins & Hl & Hr0).
  exists (red (lmap g Z) (g h)). split; [|split].
  - rewrite (cons_as_ins h Z Hc) at 1. rewrite (lmap_ins g h Z (linear_ldiff Rm)). exact Hins.
  - rewrite Hl. exact Hlead.
  - rewrite N.lxor_comm. apply red_span.
Qed.

Lemma pia_lmap_commute : forall Rm h Z h2 Z2, canonical (h :: Z) ->
  lmap (fun v => N.ldiff v Rm) (h :: Z) = h2 :: Z2 -> lead h2 = lead h ->
  pia (h2 :: Z2) = lmap (fun v => N.ldiff v Rm) (pia (h :: Z)).
Proof.
  intros Rm h Z h2 Z2 Hc E Hl. unfold pia. simpl top. rewrite <- E, Hl.
  rewrite (lmap_lmap _ _ (h :: Z) (linear_ldiff Rm) (linear_clr (lead h))).
  rewrite (lmap_lmap _ _ (h :: Z) (linear_clr (lead h)) (linear_ldiff Rm)).
  apply lmap_ext. intro v. unfold clr. apply vext. intro k. rewrite !tb_ldiff.
  destruct (tb v k), (tb Rm k), (tb (e (lead h)) k); reflexivity.
Qed.

Lemma untouched_is_free : forall p X k, canonical X -> length X <= p -> touch X k -> ~ touch (fr p X) k ->
  freeb p (fr p X) k = true.
Proof.
  intros p X k Hc Hlen (x & Hx & Hk) Hnt. destruct (freeb p (fr p X) k) eqn:E; [reflexivity|]. exfalso. apply Hnt.
  exists (N.ldiff x (freem p (fr p X))). split.
  - apply (frozen_is_cleared X p Hc Hlen). exists x. auto.
  - rewrite tb_ldiff, Hk, tb_freem, E. reflexivity.
Qed.

Lemma loose_top_is_free : forall p w X, canonical (w :: X) -> length (w :: X) <= S p ->
  (lead w - 1 <=? reach p (fr p X)) = true -> freeb (S p) (fr (S p) (w :: X)) (lead w) = true.
Proof.
  intros p w X Hc Hlen T. apply (untouched_is_free (S p) (w :: X) (lead w) Hc Hlen (touch_top w X Hc)).
  rewrite (fr_loose_S p w X Hc T). intro Ht. apply (touch_fr (S p) _ _ (canonical_pia _)) in Ht.
  apply touch_pia in Ht. simpl in Ht. destruct Ht as [_ Hne]. apply Hne. reflexivity.
Qed.

(* ---------- squares that are free for a part can be cleared from the whole board ---------- *)

Lemma clear_pinned_step : forall Rm h Z q,
  canonical (h :: Z) -> length (h :: Z) <= S q -> tb Rm (lead h) = false ->
  fr q Z = fr q (lmap (fun v => N.ldiff v Rm) Z) ->
  (forall k, tb Rm k = true -> freeb q (fr q Z) k = true) ->
  fr (S q) (pia (h :: Z)) = fr (S q) (lmap (fun v => N.ldiff v Rm) (pia (h :: Z))) ->
  fr (S q) (h :: Z) = fr (S q) (lmap (fun v => N.ldiff v Rm) (h :: Z)).
Proof.
  intros Rm h Z q Hc Hlen Hb E1 E2 E3. set (g := fun v => N.ldiff v Rm) in *.
  destruct (lmap_cons_top Rm h Z Hc Hb) as (h2 & Elm & Hl2 & Hs2). fold g in Elm, Hs2.
  assert (Hc2 : canonical (h2 :: lmap g Z)) by (rewrite <- Elm; apply canonical_lmap).
  rewrite Elm.
  destruct (lead h - 1 <=? reach q (fr q Z)) eqn:T.
  - (* loose in both *)
    assert (T2 : (lead h2 - 1 <=? reach q (fr q (lmap g Z))) = true) by (rewrite Hl2, <- E1; exact T).
    rewrite (fr_loose_S q h Z Hc T), (fr_loose_S q h2 (lmap g Z) Hc2 T2).
    rewrite (pia_lmap_commute Rm h Z h2 (lmap g Z) Hc Elm Hl2). exact E3.
  - (* pinned in both *)
    assert (T2 : (lead h2 - 1 <=? reach q (fr q (lmap g Z))) = false) by (rewrite Hl2, <- E1; exact T).
    rewrite (fr_cons_S q h Z Hc), T, (fr_cons_S q h2 (lmap g Z) Hc2), T2, <- E1.
    apply ins_cong; [apply canonical_fr|]. rewrite <- ldiff_xor.
    set (R1 := freem q (fr q Z)).
    assert (HlenZ2 : length (lmap g Z) <= q) by (pose proof (length_lmap g Z); simpl in Hlen; lia).
    pose proof (frozen_is_cleared (lmap g Z) q (canonical_lmap g Z) HlenZ2) as HI2. rewrite <- E1 in HI2. fold R1 in HI2.
    assert (Hgh : N.ldiff (g h) R1 = N.ldiff h R1).
    { unfold g. apply ldiff_sub2. intros k Hk. unfold R1. rewrite tb_freem. apply E2. exact Hk. }
    replace (N.ldiff (N.lxor h h2) R1) with (N.ldiff (N.lxor h2 (g h)) R1).
    + apply HI2. eexists. split; [exact Hs2 | reflexivity].
    + rewrite !ldiff_xor, Hgh. apply N.lxor_comm.
Qed.

Lemma clear_loose_step : forall Rm h Z q,
  canonical (h :: Z) -> tb Rm (lead h) = true ->
  (lead h - 1 <=? reach q (fr q Z)) = true ->
  fr (S q) (pia (h :: Z)) = fr (S q) (lmap (fun v => N.ldiff v Rm) (pia (h :: Z))) ->
  fr (S q) (h :: Z) = fr (S q) (lmap (fun v => N.ldiff v Rm) (h :: Z)).
Proof.
  intros Rm h Z q Hc Hb T E3. rewrite (fr_loose_S q h Z Hc T), E3. f_equal.
  unfold pia. simpl top. rewrite (lmap_lmap _ _ (h :: Z) (linear_clr (lead h)) (linear_ldiff Rm)).
  apply lmap_ext. intro v. unfold clr. apply vext. intro k. rewrite !tb_ldiff, tb_e.
  destruct (Nat.eq_dec k (lead h)) as [Ek|Ek].
  - rewrite Ek, Hb. rewrite !andb_false_r. reflexivity.
  - replace (k =? lead h) with false by (symmetry; apply Nat.eqb_neq; exact Ek). rewrite andb_true_r. reflexivity.
Qed.

Lemma sub_tl : forall U h Z, canonical U -> canonical (h :: Z) -> sub U (h :: Z) -> sz U <= lead h -> sub U Z.
Proof.
  intros U h Z HcU HcZ Hs Hsz v Hv. apply (span_hd_split h Z v HcZ). split; [apply Hs; exact Hv|].
  apply (span_sz_bit U v (lead h) HcU Hv Hsz).
Qed.

Lemma sub_pia_keep : forall U h Z, canonical U -> sub U (h :: Z) -> sz U <= lead h -> sub U (pia (h :: Z)).
Proof.
  intros U h Z HcU Hs Hsz v Hv. unfold pia. apply (span_lmap _ _ _ (linear_clr _)). exists v. split; [apply Hs; exact Hv|].
  symmetry. apply clr_keep. simpl. apply (span_sz_bit U v (lead h) HcU Hv Hsz).
Qed.

Lemma sub_pia_pia : forall wU U h Z, sub (wU :: U) (h :: Z) -> lead h = lead wU -> sub (pia (wU :: U)) (pia (h :: Z)).
Proof.
  intros wU U h Z Hs Hl v Hv. unfold pia in *. simpl top in *. rewrite Hl.
  apply (span_lmap _ _ _ (linear_clr _)) in Hv. destruct Hv as (x & Hx & ->).
  apply (span_lmap _ _ _ (linear_clr _)). exists x. split; [apply Hs; exact Hx | reflexivity].
Qed.

Theorem free_squares_of_a_part_can_be_cleared : forall n U Z p q, canonical U -> canonical Z -> sub U Z ->
  length U <= p -> length Z + p <= length U + q -> sz Z <= n ->
  fr q Z = fr q (lmap (fun v => N.ldiff v (freem p (fr p U))) Z).
Proof.
  induction n as [n IH] using lt_wf_ind. intros U Z p q HcU HcZ Hs HlenU Hlen Hsz.
  destruct Z as [|h Z1]; [reflexivity|].
  destruct q as [|q]; [simpl in Hlen; lia|].
  pose proof (canonical_tl h Z1 HcZ) as HcZ1. pose proof (sz_tl h Z1 HcZ) as HszZ1. pose proof (sz_pia h Z1 HcZ) as HszP.
  simpl sz in Hsz, HszZ1, HszP. simpl length in Hlen.
  pose proof (length_pia (h :: Z1)) as HlenP. simpl length in HlenP.
  destruct (le_lt_dec (sz U) (lead h)) as [Hnew|Hold].
  - (* the part does not touch the top square *)
    pose proof (sub_tl U h Z1 HcU HcZ Hs Hnew) as Hs1.
    pose proof (sub_pia_keep U h Z1 HcU Hs Hnew) as HsP.
    assert (E3 : fr (S q) (pia (h :: Z1)) = fr (S q) (lmap (fun v => N.ldiff v (freem p (fr p U))) (pia (h :: Z1)))).
    { apply (IH (sz (pia (h :: Z1))) ltac:(lia) U (pia (h :: Z1)) p (S q) HcU (canonical_pia _) HsP HlenU ltac:(lia) ltac:(lia)). }
    destruct (tb (freem p (fr p U)) (lead h)) eqn:Eb.
    + apply (clear_loose_step _ h Z1 q HcZ Eb); [|exact E3].
      apply Nat.leb_le. rewrite tb_freem in Eb. apply freeb_le_reach in Eb.
      pose proof (reach_star U Z1 p q HcU HcZ1 Hs1 HlenU ltac:(lia)). lia.
    + apply (clear_pinned_step _ h Z1 q HcZ ltac:(simpl; lia) Eb); [| |exact E3].
      * apply (IH (sz Z1) ltac:(lia) U Z1 p q HcU HcZ1 Hs1 HlenU ltac:(lia) ltac:(lia)).
      * intros k Hk. rewrite tb_freem in Hk. apply (free_star U Z1 p q HcU HcZ1 Hs1 HlenU ltac:(lia) k Hk).
  - (* the part has the top square too *)
    destruct U as [|wU U1]; [simpl in Hold; lia|]. simpl sz in Hold.
    assert (Hl : lead h = lead wU).
    { assert (Ht : touch (h :: Z1) (lead wU)).
      { exists wU. split; [apply Hs, span_in; left; reflexivity | apply lead_bit, (canonical_hd wU U1 HcU)]. }
      pose proof (touch_le_top _ _ HcZ Ht) as H. simpl in H. lia. }
    destruct p as [|p]; [simpl in HlenU; lia|]. simpl length in HlenU, Hlen.
    pose proof (canonical_tl wU U1 HcU) as HcU1. pose proof (sz_tl wU U1 HcU) as HszU1. simpl sz in HszU1.
    assert (Hs1 : sub U1 Z1).
    { apply (sub_tl U1 h Z1 HcU1 HcZ); [|lia]. intros v Hv. apply Hs. apply span_cons. left. exact Hv. }
    destruct (lead wU - 1 <=? reach p (fr p U1)) eqn:TU.
    + (* loose in the part *)
      pose proof (loose_top_is_free p wU U1 HcU ltac:(simpl; lia) TU) as Hfree.
      assert (TZ : (lead h - 1 <=? reach q (fr q Z1)) = true).
      { apply Nat.leb_le. apply Nat.leb_le in TU. rewrite Hl.
        pose proof (reach_star U1 Z1 p q HcU1 HcZ1 Hs1 ltac:(lia) ltac:(lia)). lia. }
      apply (clear_loose_step _ h Z1 q HcZ); [rewrite tb_freem, Hl; exact Hfree | exact TZ|].
      rewrite (fr_loose_S p wU U1 HcU TU).
      apply (IH (sz (pia (h :: Z1))) ltac:(lia) (pia (wU :: U1)) (pia (h :: Z1)) (S p) (S q)
               (canonical_pia _) (canonical_pia _) (sub_pia_pia wU U1 h Z1 Hs Hl)); [| |lia].
      * pose proof (length_pia (wU :: U1)) as H. simpl in H. lia.
      * rewrite (length_pia_exact wU U1 HcU), (length_pia_exact h Z1 HcZ).
        destruct (N.eqb_spec wU (e (lead wU))) as [EU|EU].
        -- assert (Hh : h = e (lead h)).
           { apply unit_head_eq, (unit_head h Z1 HcZ). rewrite Hl, <- EU. apply Hs, span_in. left. reflexivity. }
           destruct (N.eqb_spec h (e (lead h))) as [_|C]; [lia | contradiction].
        -- destruct (N.eqb h (e (lead h))); lia.
    + (* pinned in the part *)
      destruct (pinned_shape p wU U1 HcU TU) as (hU & HfrU & HlU & HhU0 & HsU).
      pose proof (pinned_not_free p wU U1 TU) as Hnf.
      (* on the board, the free squares of the part are those of what is behind its top *)
      assert (Hsame : lmap (fun v => N.ldiff v (freem (S p) (fr (S p) (wU :: U1)))) (h :: Z1) =
                      lmap (fun v => N.ldiff v (freem p (fr p U1))) (h :: Z1)).
      { apply lmap_ext_span; [apply linear_ldiff | apply linear_ldiff|]. intros x Hx. apply ldiff_agree.
        intros k Hk. rewrite !tb_freem, HfrU, freeb_cons_S.
        assert (Hle : k <= lead h) by (apply (touch_le_top _ _ HcZ); exists x; auto).
        replace (lead hU <? k) with false by (symmetry; apply Nat.ltb_ge; lia).
        rewrite andb_false_r. apply orb_false_r. }
      rewrite Hsame.
      apply (clear_pinned_step _ h Z1 q HcZ ltac:(simpl; lia)).
      * rewrite tb_freem, Hl. exact Hnf.
      * apply (IH (sz Z1) ltac:(lia) U1 Z1 p q HcU1 HcZ1 Hs1 ltac:(lia) ltac:(lia) ltac:(lia)).
      * intros k Hk. rewrite tb_freem in Hk. apply (free_star U1 Z1 p q HcU1 HcZ1 Hs1 ltac:(lia) ltac:(lia) k Hk).
      * apply (IH (sz (pia (h :: Z1))) ltac:(lia) U1 (pia (h :: Z1)) p (S q) HcU1 (canonical_pia _)); [| lia | lia | lia].
        apply (sub_pia_keep U1 h Z1 HcU1); [|lia]. intros v Hv. apply Hs. apply span_cons. left. exact Hv.
Qed.

(* A board and its frozen part read the same with one more register. *)
Theorem one_more_register_reads_the_frozen_part : forall X p, canonical X -> length X <= p ->
  fr (S p) X = fr (S p) (fr p X).
Proof.
  intros X p Hc Hlen.
  rewrite (free_squares_of_a_part_can_be_cleared (sz X) X X p (S p) Hc Hc (fun v Hv => Hv) Hlen ltac:(lia) ltac:(lia)).
  rewrite <- (fr_eq_lmap X p Hc Hlen). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 8. Cutting a board off above a square; a blank board has no gap. *)
(* ------------------------------------------------------------------ *)

(* ---------- cutting a board off above a square ---------- *)

(* Keep the squares up to c. *)
Definition keepm (c : nat) (v : N) : N := N.land v (iv 0 (S c)).

Lemma tb_keepm : forall c v k, tb (keepm c v) k = tb v k && (k <=? c).
Proof. intros. unfold keepm. rewrite tb_land, tb_iv. simpl. unfold Nat.ltb. simpl. reflexivity. Qed.

Lemma linear_keepm : forall c, linear (keepm c).
Proof. intro c. apply linear_land. Qed.

Lemma touch_lmap_keep : forall c X k, touch (lmap (keepm c) X) k <-> touch X k /\ k <= c.
Proof.
  intros c X k. split.
  - intros (v & Hv & Hk). apply (span_lmap _ _ _ (linear_keepm c)) in Hv. destruct Hv as (x & Hx & ->).
    rewrite tb_keepm in Hk. apply andb_true_iff in Hk. destruct Hk as [H1 H2]. apply Nat.leb_le in H2.
    split; [exists x; auto | exact H2].
  - intros [Ht Hk]. apply touch_member in Ht. destruct Ht as (b & Hb & Hbk).
    exists (keepm c b). split.
    + apply (span_lmap _ _ _ (linear_keepm c)). exists b. split; [apply span_in; exact Hb | reflexivity].
    + rewrite tb_keepm, Hbk. apply Nat.leb_le in Hk. rewrite Hk. reflexivity.
Qed.

Lemma keepm_id : forall c v, (forall k, tb v k = true -> k <= c) -> keepm c v = v.
Proof.
  intros c v H. apply vext. intro k. rewrite tb_keepm. destruct (tb v k) eqn:E; [|reflexivity].
  replace (k <=? c) with true by (symmetry; apply Nat.leb_le; apply H; exact E). reflexivity.
Qed.

Lemma lmap_keep_id : forall c X, canonical X -> sz X <= S c -> lmap (keepm c) X = X.
Proof.
  intros c X Hc Hsz. apply lmap_id_on; [apply linear_keepm | exact Hc|]. intros x Hx. apply keepm_id.
  intros k Hk. assert (Ht : touch X k) by (exists x; auto). pose proof (sz_touch X k Hc Ht). lia.
Qed.

Lemma lmap_keep_pia : forall c w X, c < lead w -> lmap (keepm c) (w :: X) = lmap (keepm c) (pia (w :: X)).
Proof.
  intros c w X Hlt. unfold pia. simpl top.
  rewrite (lmap_lmap _ _ (w :: X) (linear_clr (lead w)) (linear_keepm c)).
  apply lmap_ext. intro v. apply vext. intro k. rewrite !tb_keepm, tb_clr.
  destruct (Nat.leb_spec k c) as [Hle|Hgt]; [|rewrite !andb_false_r; reflexivity].
  replace (k =? lead w) with false by (symmetry; apply Nat.eqb_neq; lia). rewrite !andb_true_r. reflexivity.
Qed.

Lemma pinned_touches_top : forall p w X, canonical (w :: X) -> pinned_at p w X -> touch (fr (S p) (w :: X)) (lead w).
Proof.
  intros p w X Hc Hp. destruct (pinned_shape p w X Hc Hp) as (h & Hfr & Hl & Hh0 & _).
  rewrite Hfr, <- Hl. exists h. split; [apply span_in; left; reflexivity | apply lead_bit, Hh0].
Qed.

(* Cutting off squares the frozen part does not touch leaves the frozen part alone. *)
Lemma cut_keeps_frozen : forall n p X s0, canonical X -> length X <= p -> sz X <= n ->
  (forall k, touch (fr p X) k -> k <= s0) -> fr p (lmap (keepm s0) X) = fr p X.
Proof.
  induction n as [n IH] using lt_wf_ind. intros p X s0 Hc Hlen Hsz Ht.
  destruct X as [|w X1]; [reflexivity|].
  destruct (le_lt_dec (lead w) s0) as [Hle|Hgt].
  - rewrite (lmap_keep_id s0 (w :: X1) Hc); [reflexivity | simpl; lia].
  - destruct p as [|p]; [simpl in Hlen; lia|].
    pose proof (sz_pia w X1 Hc) as HszP. simpl sz in HszP, Hsz.
    destruct (lead w - 1 <=? reach p (fr p X1)) eqn:T.
    + rewrite (lmap_keep_pia s0 w X1 Hgt), (fr_loose_S p w X1 Hc T).
      apply (IH (sz (pia (w :: X1))) ltac:(lia) (S p) (pia (w :: X1)) s0 (canonical_pia _)); [| lia |].
      * pose proof (length_pia (w :: X1)). lia.
      * intros k Hk. apply Ht. rewrite (fr_loose_S p w X1 Hc T). exact Hk.
    + exfalso. pose proof (Ht _ (pinned_touches_top p w X1 Hc T)). lia.
Qed.

(* Walking down to the top square of the frozen part. *)
Lemma peel : forall n q X hP L, canonical X -> length X <= S q -> sz X <= n -> fr (S q) X = hP :: L ->
  exists hc X0, lmap (keepm (lead hP)) X = hc :: X0 /\ canonical (hc :: X0) /\ lead hc = lead hP /\
                pinned_at q hc X0 /\ fr q X0 = L /\ fr (S q) (hc :: X0) = hP :: L /\ length (hc :: X0) <= length X.
Proof.
  induction n as [n IH] using lt_wf_ind. intros q X hP L Hc Hlen Hsz Hfr.
  destruct X as [|w X1]; [rewrite fr_nil in Hfr; discriminate|].
  pose proof (sz_pia w X1 Hc) as HszP. simpl sz in HszP, Hsz.
  destruct (lead w - 1 <=? reach q (fr q X1)) eqn:T.
  - rewrite (fr_loose_S q w X1 Hc T) in Hfr.
    assert (HlenP : length (pia (w :: X1)) <= S q) by (pose proof (length_pia (w :: X1)); lia).
    destruct (IH (sz (pia (w :: X1))) ltac:(lia) q (pia (w :: X1)) hP L (canonical_pia _) HlenP ltac:(lia) Hfr)
      as (hc & X0 & E & Hc0 & Hl & Hp & HL & Hfr' & Hlen').
    exists hc, X0.
    refine (conj _ (conj Hc0 (conj Hl (conj Hp (conj HL (conj Hfr' _)))))).
    + rewrite <- E. apply lmap_keep_pia.
      assert (Ht : touch (fr (S q) (pia (w :: X1))) (lead hP)).
      { rewrite Hfr. apply touch_top. rewrite <- Hfr. apply canonical_fr. }
      apply (touch_fr _ _ _ (canonical_pia _)) in Ht. apply touch_pia in Ht. destruct Ht as [Ht Hne].
      pose proof (touch_le_top _ _ Hc Ht) as Hle. simpl in Hle, Hne. lia.
    + pose proof (length_pia (w :: X1)). lia.
  - destruct (pinned_shape q w X1 Hc T) as (h & Hfr' & Hl & Hh0 & Hs).
    rewrite Hfr' in Hfr. injection Hfr as -> <-.
    exists w, X1. rewrite Hl.
    refine (conj _ (conj Hc (conj eq_refl (conj T (conj eq_refl (conj Hfr' _)))))).
    + apply (lmap_keep_id (lead w) (w :: X1) Hc). simpl. lia.
    + lia.
Qed.

(* ---------- blank boards ---------- *)

Lemma blank_squares : forall p X k, canonical X -> length X <= p -> fr p X = [] -> touch X k -> k <= 2 ^ p.
Proof.
  intros p X k Hc Hlen Hb (x & Hx & Hk).
  pose proof (frozen_is_cleared X p Hc Hlen (N.ldiff x (freem p (fr p X)))) as H.
  assert (Hs : span (fr p X) (N.ldiff x (freem p (fr p X)))) by (apply H; exists x; auto).
  rewrite Hb in Hs. apply span_nil in Hs.
  pose proof (ldiff_zero_bits _ _ Hs k Hk) as Hf. rewrite tb_freem in Hf.
  unfold freeb, ff, pures in Hf. simpl in Hf. rewrite orb_false_r, Nat.sub_0_r in Hf. apply Nat.leb_le. exact Hf.
Qed.

(* A board that lies at or below halfway reaches no further than three quarters. *)
Lemma low_reach : forall s p Y, canonical Y -> p <= S s -> (forall k, touch Y k -> k <= 2 ^ S s) ->
  reach p (fr p Y) <= 3 * 2 ^ s - 1.
Proof.
  intros s p Y Hc Hp Ht. pose proof (pow2_pos s) as Hpos. pose proof (pow2_S s) as HS.
  destruct (fr p Y) as [|h P] eqn:E.
  - rewrite reach_nil. pose proof (pow2_mono p (S s) Hp). lia.
  - unfold reach.
    assert (Hmax : maxl (pures (h :: P)) <= 2 ^ S s).
    { destruct (pures (h :: P)) as [|j l] eqn:Ep; [simpl; lia|].
      assert (Hj : In (maxl (j :: l)) (pures (h :: P))) by (rewrite Ep; apply maxl_in; discriminate).
      apply Ht. apply (touch_fr p Y _ Hc). rewrite E.
      exists (e (maxl (j :: l))). split; [|rewrite tb_e; apply Nat.eqb_refl].
      apply pure_spec; [rewrite <- E; apply canonical_fr | exact Hj]. }
    assert (Hff : ff p (h :: P) <= s) by (unfold ff; simpl; lia).
    pose proof (pow2_mono _ _ Hff). lia.
Qed.

Lemma touch_tl : forall h Z k, touch Z k -> touch (h :: Z) k.
Proof. intros h Z k (v & Hv & Hk). exists v. split; [apply span_cons; left; exact Hv | exact Hk]. Qed.

(* A blank board has no gap past halfway. *)
Lemma no_gap : forall n s X, canonical X -> length X <= S (S s) -> sz X <= n -> fr (S (S s)) X = [] ->
  (forall k, touch X k -> 2 ^ S s < k -> 3 * 2 ^ s < k) -> forall k, touch X k -> k <= 2 ^ S s.
Proof.
  induction n as [n IH] using lt_wf_ind. intros s X Hc Hlen Hsz Hb Hgap k Hk.
  destruct X as [|h X1]; [destruct Hk as (v & Hv & Hvk); apply span_nil in Hv; subst; rewrite tb_0 in Hvk; discriminate|].
  pose proof (sz_pia h X1 Hc) as HszP. simpl sz in HszP, Hsz. simpl length in Hlen.
  destruct (lead h - 1 <=? reach (S s) (fr (S s) X1)) eqn:T.
  - rewrite (fr_loose_S (S s) h X1 Hc T) in Hb.
    assert (Hlow : forall j, touch (pia (h :: X1)) j -> j <= 2 ^ S s).
    { apply (IH (sz (pia (h :: X1))) ltac:(lia) s (pia (h :: X1)) (canonical_pia _)); [| lia | exact Hb |].
      - pose proof (length_pia (h :: X1)). simpl in *. lia.
      - intros j Hj. apply Hgap. apply touch_pia in Hj. apply Hj. }
    destruct (Nat.eq_dec k (lead h)) as [->|Hne].
    + destruct (le_lt_dec (lead h) (2 ^ S s)) as [Hle|Hgt]; [exact Hle|]. exfalso.
      pose proof (Hgap _ (touch_top h X1 Hc) Hgt) as Hfar.
      assert (HlowX1 : forall j, touch X1 j -> j <= 2 ^ S s).
      { intros j Hj. apply Hlow. apply touch_pia. split; [apply touch_tl; exact Hj|]. simpl.
        pose proof (sz_touch X1 j (canonical_tl h X1 Hc) Hj). pose proof (sz_tl h X1 Hc) as H1. simpl in H1. lia. }
      pose proof (low_reach s (S s) X1 (canonical_tl h X1 Hc) (Nat.le_refl _) HlowX1).
      apply Nat.leb_le in T. pose proof (pow2_pos s). lia.
    + apply Hlow. apply touch_pia. split; [exact Hk | simpl; exact Hne].
  - exfalso. destruct (pinned_shape (S s) h X1 Hc T) as (h' & Hfr & _). rewrite Hfr in Hb. discriminate.
Qed.

(* A hyperplane of a board, or the board itself. *)
Lemma hyper_ins : forall H V, canonical H -> canonical V -> sub H V -> length V <= S (length H) -> H <> V ->
  exists v0, V = ins v0 H /\ ~ span H v0.
Proof.
  intros H V HcH HcV Hs Hlen Hne. destruct (exists_outside H V HcH HcV Hs Hne) as (v0 & Hv0 & Hout).
  exists v0. split; [|exact Hout]. symmetry. apply sub_eq; [apply canonical_ins, HcH | exact HcV | apply sub_ins_in; assumption|].
  rewrite (length_ins_out v0 H HcH Hout). exact Hlen.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 9. Anchored boards: what a mark can leave behind.             *)
(* ------------------------------------------------------------------ *)

(* ---------- anchored boards ---------- *)

Lemma span_singleton : forall b v, span [b] v -> v = 0%N \/ v = b.
Proof.
  intros b v H. induction H as [|c w Hc Hw IH]; [left; reflexivity|].
  destruct Hc as [<-|[]]. destruct IH as [->| ->]; [right; apply N.lxor_0_r | left; apply N.lxor_nilpotent].
Qed.

Lemma is_unit_e : forall a, is_unit (e a) = true.
Proof. intro a. apply is_unit_spec. rewrite lead_e. reflexivity. Qed.

Lemma keep_clr : forall c v, 1 <= c -> clr c (keepm c v) = keepm (c - 1) v.
Proof.
  intros c v Hc. apply vext. intro k. rewrite tb_clr, !tb_keepm.
  destruct (tb v k); [|reflexivity]. simpl.
  destruct (Nat.leb_spec k c), (Nat.leb_spec k (c - 1)), (Nat.eqb_spec k c); simpl; try reflexivity; lia.
Qed.

(* What an anchored board looks like below its anchor. *)
Lemma anchored_peel : forall q H c L, canonical H -> length H <= S q -> 1 <= c ->
  fr (S q) H = e c :: L -> fr (S q) L = [] ->
  exists hc X0 rho,
    lmap (keepm c) H = hc :: X0 /\ canonical (hc :: X0) /\ lead hc = c /\ length (hc :: X0) <= length H /\
    fr (S q) X0 = [] /\
    (exists x, span X0 x /\ clr c hc = N.lxor rho x) /\
    (forall k, tb rho k = true -> freeb q (fr q X0) k = true) /\
    lmap (keepm (c - 1)) H = ins rho X0 /\ fr (S q) (ins rho X0) = [].
Proof.
  intros q H c L HcH Hlen Hc1 Hfr HL.
  destruct (peel (sz H) q H (e c) L HcH Hlen (Nat.le_refl _) Hfr) as (hc & X0 & E & Hc0 & Hl & Hp & HfL & Hfr' & Hlen').
  rewrite lead_e in E, Hl.
  pose proof (canonical_tl hc X0 Hc0) as HcX0.
  assert (HlenX0 : length X0 <= q) by (simpl in Hlen'; lia).
  assert (Hblank : fr (S q) X0 = []).
  { rewrite (one_more_register_reads_the_frozen_part X0 q HcX0 HlenX0), HfL. exact HL. }
  destruct (pinned_shape q hc X0 Hc0 Hp) as (h' & Hfr2 & Hl2 & _ & Hs2).
  rewrite Hfr' in Hfr2. injection Hfr2 as <- _.
  destruct (pure_rho q hc X0 (e c) Hc0 (frozen_is_cleared X0 q HcX0 HlenX0) Hp ltac:(rewrite lead_e; lia) (is_unit_e c) Hs2)
    as (x & Hx & Hrho).
  rewrite Hl in Hrho.
  exists hc, X0, (N.lxor (clr c hc) x).
  assert (Ecl : ins (clr c hc) X0 = ins (N.lxor (clr c hc) x) X0).
  { apply ins_cong; [exact HcX0|]. rewrite xor_cancel_l. exact Hx. }
  assert (Hbits : forall k, tb (N.lxor (clr c hc) x) k = true -> freeb q (fr q X0) k = true).
  { intros k Hk. rewrite <- tb_freem. apply (ldiff_zero_bits _ _ Hrho k Hk). }
  refine (conj E (conj Hc0 (conj Hl (conj Hlen' (conj Hblank (conj _ (conj Hbits (conj _ _)))))))).
  - exists x. split; [exact Hx|]. symmetry. apply xor_cancel.
  - rewrite <- Ecl. rewrite <- Hl at 2. rewrite <- (pia_cons hc X0 Hc0). unfold pia. simpl top. rewrite Hl, <- E.
    rewrite (lmap_lmap _ _ H (linear_keepm c) (linear_clr c)).
    apply lmap_ext. intro v. symmetry. apply keep_clr. exact Hc1.
  - rewrite (free_vector_changes_nothing X0 _ q HcX0 HlenX0 Hbits). exact Hblank.
Qed.

Lemma frozen_not_free : forall p X k, canonical X -> length X <= p -> touch (fr p X) k -> freeb p (fr p X) k = false.
Proof.
  intros p X k Hc Hlen Ht. rewrite (fr_eq_lmap X p Hc Hlen) in Ht at 1.
  apply touch_lmap_ldiff in Ht. destruct Ht as [_ Hf]. rewrite tb_freem in Hf. exact Hf.
Qed.

(* If a mark leaves a board anchored far out, past everything frozen before the mark, the board before was anchored. *)
Theorem an_anchored_board_comes_from_an_anchored_board : forall s H V c L,
  canonical H -> canonical V -> sub H V -> length V <= S (S s) -> length V <= S (length H) ->
  fr (S (S s)) H = e c :: L -> fr (S (S s)) L = [] -> 5 * 2 ^ s < c ->
  (forall k, touch (fr (S (S s)) V) k -> k < c) ->
  exists a LV, fr (S (S s)) V = e a :: LV /\ fr (S (S s)) LV = [] /\ c <= a + 2 ^ ff (S s) LV.
Proof.
  intros s H V c L HcH HcV Hsub HlenV Hhyp HfrH HL Hc Hbelow.
  set (q := S s) in *. pose proof (pow2_pos s) as Hpos.
  assert (HS1 : 2 ^ q = 2 * 2 ^ s) by apply pow2_S. pose proof (pow2_S q) as HS2.
  pose proof (sub_length H V HcH HcV Hsub) as HlenHV.
  assert (HlenH : length H <= S q) by lia.
  (* the anchor is a free square of the old board *)
  assert (HtouchH : touch H c).
  { apply (touch_fr (S q) H c HcH). rewrite HfrH. exists (e c). split; [apply span_in; left; reflexivity | rewrite tb_e; apply Nat.eqb_refl]. }
  assert (HtouchV : touch V c) by (destruct HtouchH as (v & Hv & Hk); exists v; split; [apply Hsub; exact Hv | exact Hk]).
  assert (Hfree : freeb (S q) (fr (S q) V) c = true).
  { apply (untouched_is_free (S q) V c HcV HlenV HtouchV). intro Ht. pose proof (Hbelow c Ht). lia. }
  pose proof (freeb_le_reach _ _ _ Hfree) as Hreach.
  pose proof (canonical_fr (S q) V) as HcP.
  destruct (fr (S q) V) as [|hP LV] eqn:EP.
  { rewrite reach_nil in Hreach. lia. }
  (* its highest whole answer is its top square *)
  assert (Hpn : pures (hP :: LV) <> []).
  { intro E. unfold reach in Hreach. rewrite E in Hreach. simpl in Hreach.
    assert (ff (S q) (hP :: LV) <= S q) by (unfold ff; lia). pose proof (pow2_mono _ _ H0). lia. }
  pose proof (maxl_in _ Hpn) as Hain. set (a := maxl (pures (hP :: LV))) in *.
  assert (Hca : c <= a + 2 ^ ff (S q) (hP :: LV)) by (unfold reach in Hreach; fold a in Hreach; lia).
  assert (Hlead : lead hP = a).
  { pose proof (pures_le_top _ a HcP Hain) as Hle. simpl in Hle.
    destruct (Nat.eq_dec (lead hP) a) as [|Hne]; [assumption|]. exfalso.
    assert (Ht : touch (hP :: LV) (lead hP)) by (apply touch_top; exact HcP).
    assert (Hlt : lead hP < c) by (apply Hbelow; exact Ht).
    assert (Hfb : freeb (S q) (hP :: LV) (lead hP) = true).
    { unfold freeb. apply orb_true_iff. right. apply existsb_exists. exists a. split; [exact Hain|].
      apply andb_true_iff. split; [apply Nat.ltb_lt; lia | apply Nat.leb_le; lia]. }
    rewrite <- EP in Ht, Hfb. rewrite (frozen_not_free (S q) V _ HcV HlenV Ht) in Hfb. discriminate. }
  assert (HhP : hP = e a).
  { rewrite <- Hlead. apply unit_head_eq, (unit_head hP LV HcP). rewrite Hlead. apply pure_spec; assumption. }
  clearbody a. subst hP. rewrite ff_cons_S in Hca.
  assert (Hac : a < c).
  { apply Hbelow. exists (e a). split; [apply span_in; left; reflexivity | rewrite tb_e; apply Nat.eqb_refl]. }
  exists a, LV. split; [reflexivity|]. split; [|exact Hca].
  destruct LV as [|l1 LV']; [reflexivity|].
  (* two or more things frozen: the anchor of the old board is past the blank board's squares *)
  assert (Hff : ff q (l1 :: LV') <= s) by (unfold ff, q; simpl; lia).
  pose proof (pow2_mono _ _ Hff) as Hpow.
  assert (Ha : 2 ^ S q < a) by lia.
  destruct (anchored_peel q H c L HcH HlenH ltac:(lia) HfrH HL)
    as (hc & X0 & rho & E & Hc0 & Hl & Hlen0 & Hb0 & _ & _ & EX1 & HbX1).
  set (X1 := ins rho X0) in *.
  pose proof (canonical_tl hc X0 Hc0) as HcX0.
  assert (HcX1 : canonical X1) by (apply canonical_ins; exact HcX0).
  assert (HlenX1 : length X1 <= S q).
  { rewrite <- EX1. pose proof (length_lmap (keepm (c - 1)) H). lia. }
  assert (HsqX1 : forall k, touch X1 k -> k <= 2 ^ S q) by (intros k Hk; apply (blank_squares (S q) X1 k HcX1 HlenX1 HbX1 Hk)).
  assert (HszX1 : sz X1 <= a) by (apply sz_bound; [exact HcX1 | intros k Hk; pose proof (HsqX1 k Hk); lia]).
  (* the old board is the new one and a vector more *)
  assert (HneHV : H <> V).
  { intros ->. rewrite HfrH in EP.
    pose proof (f_equal (fun l => lead (hd 0%N l)) EP) as E0. cbv beta iota delta [hd] in E0. rewrite !lead_e in E0. lia. }
  destruct (hyper_ins H V HcH HcV Hsub Hhyp HneHV) as (v0 & EV & _).
  set (Z := lmap (keepm (c - 1)) V).
  assert (HfrZ : fr (S q) Z = e a :: l1 :: LV').
  { unfold Z. rewrite (cut_keeps_frozen (sz V) (S q) V (c - 1) HcV HlenV (Nat.le_refl _)); [exact EP|].
    intros k Hk. rewrite EP in Hk. pose proof (Hbelow k Hk). lia. }
  assert (EZ : Z = ins (keepm (c - 1) v0) X1).
  { unfold Z. rewrite EV, (lmap_ins _ v0 H (linear_keepm (c - 1))), EX1. reflexivity. }
  assert (HlenZ : length Z <= S q) by (unfold Z; pose proof (length_lmap (keepm (c - 1)) V); lia).
  destruct (peel (sz Z) q Z (e a) (l1 :: LV') (canonical_lmap _ _) HlenZ (Nat.le_refl _) HfrZ)
    as (hz & G & EG & HcG & HlG & _ & HfG & _ & HlenG).
  rewrite lead_e in EG, HlG.
  rewrite EZ, (lmap_ins _ _ X1 (linear_keepm a)), (lmap_keep_id a X1 HcX1 ltac:(lia)) in EG.
  destruct (ins_tl_new _ X1 hz G HcX1 EG ltac:(lia)) as [EGX _]. subst G.
  assert (HlenX1q : length X1 <= q) by (simpl in HlenG; lia).
  rewrite <- HfG, <- (one_more_register_reads_the_frozen_part X1 q HcX1 HlenX1q). exact HbX1.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 10. A lone pin moves one step at most.                        *)
(* ------------------------------------------------------------------ *)

Lemma freeb_nil : forall p k, freeb p [] k = (k <=? 2 ^ p).
Proof. intros. unfold freeb. rewrite ff_nil. simpl. apply orb_false_r. Qed.

Lemma touch_singleton : forall a k, touch [e a] k -> k = a.
Proof.
  intros a k (v & Hv & Hb). apply span_singleton in Hv.
  destruct Hv as [->| ->]; [rewrite tb_0 in Hb; discriminate | rewrite tb_e in Hb; apply Nat.eqb_eq in Hb; exact Hb].
Qed.

Lemma touch_e_self : forall a L, touch (e a :: L) a.
Proof. intros a L. exists (e a). split; [apply span_in; left; reflexivity | rewrite tb_e; apply Nat.eqb_refl]. Qed.

(* A lone pin moves one step at most. *)
Theorem a_lone_pin_moves_one_step : forall s H V c L a,
  canonical H -> canonical V -> sub H V -> length V <= S (S s) -> length V <= S (length H) ->
  fr (S (S s)) H = e c :: L -> fr (S (S s)) L = [] -> 5 * 2 ^ s < c ->
  fr (S (S s)) V = [e a] -> a < c -> c <= a + 2 ^ s.
Proof.
  intros s H V c L a HcH HcV Hsub HlenV Hhyp HfrH HL Hc HfrV Hac.
  pose proof (pow2_pos s) as Hpos. pose proof (pow2_S s) as HS1. pose proof (pow2_S (S s)) as HS2.
  pose proof (sub_length H V HcH HcV Hsub) as HlenHV.
  assert (HlenH : length H <= S (S s)) by lia.
  (* the squares of the old board *)
  assert (HsqV : forall k, touch V k -> k <= 2 ^ S s \/ k = a \/ (a < k /\ k <= a + 2 ^ S s)).
  { intros k Hk. destruct (Nat.eq_dec k a) as [->|Hne]; [right; left; reflexivity|].
    assert (Hf : freeb (S (S s)) (fr (S (S s)) V) k = true).
    { apply (untouched_is_free (S (S s)) V k HcV HlenV Hk). rewrite HfrV. intro Ht. apply touch_singleton in Ht. contradiction. }
    rewrite HfrV, freeb_cons_S, freeb_nil, is_unit_e, lead_e, ff_nil in Hf.
    apply orb_true_iff in Hf. destruct Hf as [Hf|Hf].
    - left. apply Nat.leb_le in Hf. exact Hf.
    - right. right. apply andb_true_iff in Hf. destruct Hf as [Hf1 Hf2]. apply andb_true_iff in Hf1.
      destruct Hf1 as [_ Hf1]. apply Nat.ltb_lt in Hf1. apply Nat.leb_le in Hf2. lia. }
  assert (HtouchH : touch H c).
  { apply (touch_fr (S (S s)) H c HcH). rewrite HfrH. apply touch_e_self. }
  assert (HtouchV : touch V c) by (destruct HtouchH as (v & Hv & Hk); exists v; split; [apply Hsub; exact Hv | exact Hk]).
  assert (Ha3 : 3 * 2 ^ s < a) by (destruct (HsqV c HtouchV) as [Hk|[Hk|[_ Hk]]]; lia).
  (* the new board below its anchor *)
  destruct (anchored_peel (S s) H c L HcH HlenH ltac:(lia) HfrH HL)
    as (hc & X0 & rho & E & Hc0 & Hl & Hlen0 & Hb0 & (x & Hx & Hrx) & Hrho & _ & _).
  pose proof (canonical_tl hc X0 Hc0) as HcX0.
  assert (HlenX0 : length X0 <= S s) by (simpl in Hlen0; lia).
  assert (HX0V : forall k, touch X0 k -> touch V k /\ k < c).
  { intros k Hk. assert (Hk' : touch (lmap (keepm c) H) k).
    { rewrite E. destruct Hk as (v & Hv & Hb). exists v. split; [|exact Hb]. apply span_cons. left. exact Hv. }
    apply touch_lmap_keep in Hk'. destruct Hk' as [(v & Hv & Hb) _].
    split; [exists v; split; [apply Hsub; exact Hv | exact Hb]|].
    pose proof (sz_touch X0 k HcX0 Hk) as H1. pose proof (sz_tl hc X0 Hc0) as H2.
    change (sz (hc :: X0)) with (S (lead hc)) in H2. lia. }
  assert (HsqX0 : forall k, touch X0 k -> k <= 2 ^ S s).
  { apply (no_gap (sz X0) s X0 HcX0 ltac:(lia) (Nat.le_refl _) Hb0).
    intros k Hk Hgt. destruct (HX0V k Hk) as [HkV Hkc]. destruct (HsqV k HkV) as [H1|[H1|[H1 _]]]; lia. }
  pose proof (low_reach s (S s) X0 HcX0 (Nat.le_refl _) HsqX0) as Hrq.
  pose proof (low_reach s s X0 HcX0 ltac:(lia) HsqX0) as Hrs.
  assert (HszX0 : sz X0 <= S (2 ^ S s)).
  { apply sz_bound; [exact HcX0 | intros k Hk; pose proof (HsqX0 k Hk); lia]. }
  assert (Hhca : tb hc a = false).
  { assert (Hclr : tb (clr c hc) a = tb hc a).
    { rewrite tb_clr. replace (a =? c) with false by (symmetry; apply Nat.eqb_neq; lia). apply andb_true_r. }
    rewrite <- Hclr, Hrx, tb_xor.
    assert (H1 : tb rho a = false).
    { destruct (tb rho a) eqn:Er; [|reflexivity]. pose proof (freeb_le_reach _ _ _ (Hrho a Er)). lia. }
    assert (H2 : tb x a = false).
    { destruct (tb x a) eqn:Ex; [|reflexivity]. assert (Ht : touch X0 a) by (exists x; auto). pose proof (HsqX0 a Ht). lia. }
    rewrite H1, H2. reflexivity. }
  (* the old board below that square *)
  assert (HneHV : H <> V).
  { intros ->. rewrite HfrH in HfrV.
    pose proof (f_equal (fun l => lead (hd 0%N l)) HfrV) as E0. cbv beta iota delta [hd] in E0. rewrite !lead_e in E0. lia. }
  destruct (hyper_ins H V HcH HcV Hsub Hhyp HneHV) as (v0 & EV & _).
  remember (lmap (keepm c) V) as Vc eqn:EVcdef.
  assert (HcVc : canonical Vc) by (rewrite EVcdef; apply canonical_lmap).
  assert (HfrVc : fr (S (S s)) Vc = [e a]).
  { rewrite EVcdef, (cut_keeps_frozen (sz V) (S (S s)) V c HcV HlenV (Nat.le_refl _)); [exact HfrV|].
    intros k Hk. rewrite HfrV in Hk. apply touch_singleton in Hk. lia. }
  assert (EVc : Vc = ins (keepm c v0) (hc :: X0)).
  { rewrite EVcdef, EV, (lmap_ins _ v0 H (linear_keepm c)), E. reflexivity. }
  assert (HtopVc : touch Vc c) by (rewrite EVcdef; apply touch_lmap_keep; split; [exact HtouchV | lia]).
  assert (HlenVc : length Vc <= S (S s)).
  { rewrite EVcdef. pose proof (length_lmap (keepm c) V). lia. }
  destruct Vc as [|hv Y].
  { destruct HtopVc as (v & Hv & Hb). apply span_nil in Hv. subst v. rewrite tb_0 in Hb. discriminate. }
  assert (Hlhv : lead hv = c).
  { pose proof (touch_le_top _ _ HcVc HtopVc) as H1. change (top (hv :: Y)) with (lead hv) in H1.
    pose proof (touch_top hv Y HcVc) as H2. rewrite EVcdef in H2. apply touch_lmap_keep in H2. lia. }
  destruct (ins_tl_old (keepm c v0) hc X0 hv Y Hc0 (eq_sym EVc)) as (_ & EY & HspY).
  { change (lead hv < S (lead hc)). lia. }
  set (y0 := if tb (keepm c v0) (lead hc) then N.lxor (keepm c v0) hc else keepm c v0) in *.
  assert (HlenY : length Y <= S s) by (simpl in HlenVc; lia).
  pose proof (canonical_tl hv Y HcVc) as HcY.
  (* the far square is loose there *)
  assert (Hloose : c - 1 <= reach (S s) (fr (S s) Y)).
  { destruct (lead hv - 1 <=? reach (S s) (fr (S s) Y)) eqn:Elo.
    - apply Nat.leb_le in Elo. lia.
    - exfalso. pose proof (pinned_touches_top (S s) hv Y HcVc Elo) as Ht. rewrite HfrVc in Ht.
      apply touch_singleton in Ht. lia. }
  (* the pin's square is a square of what lies below *)
  assert (HtY : touch Y a).
  { assert (Ht : touch (hv :: Y) a).
    { apply (touch_fr (S (S s)) (hv :: Y) a HcVc). rewrite HfrVc. apply touch_e_self. }
    destruct Ht as (v & Hv & Hb). apply span_cons in Hv. destruct Hv as [Hv|Hv]; [exists v; auto|].
    exists (N.lxor (N.lxor v hv) (N.lxor hv hc)). split; [apply span_xor; assumption|].
    rewrite !tb_xor, Hb, Hhca. destruct (tb hv a); reflexivity. }
  assert (Hy0a : tb y0 a = true).
  { pose proof HtY as Ht. rewrite EY in Ht. apply touch_ins in Ht. destruct Ht as [Ht|Ht]; [|exact Ht].
    pose proof (HsqX0 a Ht). lia. }
  destruct Y as [|hy Y'].
  { destruct HtY as (v & Hv & Hb). apply span_nil in Hv. subst v. rewrite tb_0 in Hb. discriminate. }
  pose proof (touch_le_top (hy :: Y') a HcY HtY) as Hta. change (top (hy :: Y')) with (lead hy) in Hta.
  destruct (ins_tl_new y0 X0 hy Y' HcX0 (eq_sym EY) ltac:(lia)) as [EY' _]. subst Y'.
  (* walk it with one register fewer *)
  assert (Hpin : pinned_at s hy X0) by (unfold pinned_at; apply Nat.leb_gt; lia).
  destruct (pinned_shape s hy X0 HcY Hpin) as (h & Hfr & Hlh & Hh0 & Hsp).
  assert (Hpl : forall j, In j (pures (fr s X0)) -> j < lead h).
  { intros j Hj. apply (pures_fr_lt s X0 (lead h) j HcX0); [lia | exact Hj]. }
  rewrite Hfr, (reach_cons_S s h (fr s X0) Hpl) in Hloose.
  destruct (is_unit h) eqn:Eu; [|lia].
  assert (Hhe : h = e (lead hy)) by (rewrite <- Hlh; apply unit_head_eq; exact Eu).
  assert (Hff : ff s (fr s X0) <= s) by (unfold ff; lia).
  pose proof (pow2_mono _ _ Hff) as Hpw.
  destruct (Nat.eq_dec (lead hy) a) as [Eta|Hne]; [lia|]. exfalso.
  assert (Hhya : tb hy a = true).
  { assert (Hin : span (ins y0 X0) hy) by (rewrite <- EY; apply span_in; left; reflexivity).
    apply span_ins in Hin. destruct Hin as [Hin|Hin].
    - exfalso. assert (Ht : touch X0 (lead hy)).
      { exists hy. split; [exact Hin | apply lead_bit; apply (proj1 (canonical_hd hy X0 HcY))]. }
      pose proof (HsqX0 _ Ht). lia.
    - assert (Hz : tb (N.lxor hy y0) a = false).
      { destruct (tb (N.lxor hy y0) a) eqn:Ez; [|reflexivity].
        assert (Ht : touch X0 a) by (exists (N.lxor hy y0); auto). pose proof (HsqX0 a Ht). lia. }
      rewrite tb_xor, Hy0a in Hz. destruct (tb hy a); [reflexivity | discriminate]. }
  assert (HFa : tb (freem s (fr s X0)) a = false).
  { destruct (tb (freem s (fr s X0)) a) eqn:EF; [|reflexivity]. rewrite tb_freem in EF.
    pose proof (freeb_le_reach _ _ _ EF). lia. }
  assert (Hq2 : tb (N.lxor h (N.ldiff hy (freem s (fr s X0)))) a = false).
  { destruct (tb (N.lxor h (N.ldiff hy (freem s (fr s X0)))) a) eqn:Ez; [|reflexivity].
    assert (Ht : touch (fr s X0) a) by (exists (N.lxor h (N.ldiff hy (freem s (fr s X0)))); auto).
    apply (touch_fr s X0 a HcX0) in Ht. pose proof (HsqX0 a Ht). lia. }
  rewrite tb_xor, tb_ldiff, Hhya, HFa, Hhe, tb_e in Hq2.
  replace (a =? lead hy) with false in Hq2 by (symmetry; apply Nat.eqb_neq; lia). discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 11. The count of marks from the empty board.                  *)
(* ------------------------------------------------------------------ *)

(* ---------- the wall ---------- *)

(* With s + 2 registers: how far a whole answer can be after m marks. *)
Definition wall (s m : nat) : nat :=
  match m with 0 => 4 * 2 ^ s - 1 | S _ => (m + 5) * 2 ^ s - 1 end.

Lemma wall_zero : forall s, wall s 0 = 2 ^ S (S s) - 1.
Proof. intro s. unfold wall. rewrite !pow2_S. lia. Qed.

Lemma wall_marks : forall s m, 1 <= m -> wall s m = 2 ^ S (S s) - 1 + (m + 1) * 2 ^ s.
Proof. intros s m Hm. destruct m as [|m']; [lia|]. unfold wall. rewrite !pow2_S. pose proof (pow2_pos s). lia. Qed.

Lemma wall_mono : forall s m, wall s m <= wall s (S m).
Proof. intros s m. pose proof (pow2_pos s). destruct m as [|m']; unfold wall; lia. Qed.

Lemma wall_le : forall s a b, a <= b -> wall s a <= wall s b.
Proof. intros s a b H. induction H as [|b H IH]; [lia|]. pose proof (wall_mono s b). lia. Qed.

(* What holds of every board after m marks. *)
Definition inv (s m : nat) (X : list N) : Prop :=
  canonical X /\ length X <= S (S s) /\
  reach (S (S s)) (fr (S (S s)) X) <= wall s m /\
  (1 <= m -> forall c L, fr (S (S s)) X = e c :: L -> fr (S (S s)) L = [] -> c <= (m + 3) * 2 ^ s) /\
  (forall k, touch X k -> k <= wall s m + 1) /\
  (m = 0 -> fr (S (S s)) X = []) /\
  (1 <= m -> forall k, touch (fr (S (S s)) X) k -> k <= wall s (m - 1) + 1).

Lemma no_touch_nil : forall k, ~ touch [] k.
Proof. intros k (v & Hv & Hk). apply span_nil in Hv. subst v. rewrite tb_0 in Hk. discriminate. Qed.

(* A square of a board is free or a square of its frozen part. *)
Lemma square_cases : forall p X k, canonical X -> length X <= p -> touch X k ->
  freeb p (fr p X) k = true \/ touch (fr p X) k.
Proof.
  intros p X k Hc Hlen (x & Hx & Hk). destruct (freeb p (fr p X) k) eqn:E; [left; reflexivity|]. right.
  exists (N.ldiff x (freem p (fr p X))). split.
  - apply (frozen_is_cleared X p Hc Hlen). exists x. auto.
  - rewrite tb_ldiff, Hk, tb_freem, E. reflexivity.
Qed.

Lemma inv_zero : forall s, inv s 0 [].
Proof.
  intro s. unfold inv. rewrite fr_nil, reach_nil, wall_zero.
  refine (conj canonical_nil (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - simpl. lia.
  - lia.
  - intro H. lia.
  - intros k Hk. exfalso. exact (no_touch_nil k Hk).
  - reflexivity.
  - intro H. lia.
Qed.

(* A query keeps all of it. *)
Lemma inv_query : forall s m W u k, canonical W -> 1 <= k -> gate W k ->
  length (ins u W) <= S (S s) -> length (ins (N.lxor u (e k)) W) <= S (S s) ->
  inv s m (ins u W) -> inv s m (ins (N.lxor u (e k)) W).
Proof.
  intros s m W u k HcW Hk Hg Hl1 Hl2 (HcX & _ & Ha & Hb & Hc1 & Hc2 & Hc3).
  pose proof (a_query_keeps_the_frozen_part W u k (S (S s)) HcW Hk Hg Hl1 Hl2) as Efr.
  assert (HcY : canonical (ins (N.lxor u (e k)) W)) by (apply canonical_ins; exact HcW).
  unfold inv. rewrite <- Efr.
  refine (conj HcY (conj Hl2 (conj Ha (conj Hb (conj _ (conj Hc2 Hc3)))))).
  intros j Hj. destruct (square_cases (S (S s)) _ j HcY Hl2 Hj) as [Hf|Ht].
  - rewrite <- Efr in Hf. pose proof (freeb_le_reach _ _ _ Hf). lia.
  - rewrite <- Efr in Ht. destruct m as [|m'].
    + rewrite (Hc2 eq_refl) in Ht. exfalso. exact (no_touch_nil j Ht).
    + pose proof (Hc3 ltac:(lia) j Ht) as H1. pose proof (wall_mono s m') as H2.
      replace (S m' - 1) with m' in H1 by lia. lia.
Qed.

(* A mark moves the wall one step. *)
Lemma inv_mark : forall s m X Y, canonical Y -> sub Y X -> length X <= S (length Y) ->
  inv s m X -> inv s (S m) Y.
Proof.
  intros s m X Y HcY Hsub Hhyp (HcX & HlenX & Ha & Hb & Hc1 & Hc2 & Hc3).
  pose proof (pow2_pos s) as Hpos. pose proof (pow2_S s) as HS1. pose proof (pow2_S (S s)) as HS2.
  pose proof (sub_length Y X HcY HcX Hsub) as HlenYX.
  assert (HlenY : length Y <= S (S s)) by lia.
  pose proof (wall_mono s m) as Hmono.
  assert (HsqY : forall k, touch Y k -> k <= wall s m + 1).
  { intros k (v & Hv & Hk). apply Hc1. exists v. split; [apply Hsub; exact Hv | exact Hk]. }
  assert (HsqQ : forall k, touch (fr (S (S s)) Y) k -> k <= wall s m + 1).
  { intros k Hk. apply HsqY. apply (touch_fr (S (S s)) Y k HcY Hk). }
  (* where an anchor can be *)
  assert (Hanch : forall c L, fr (S (S s)) Y = e c :: L -> fr (S (S s)) L = [] -> c <= (S m + 3) * 2 ^ s).
  { intros c L HfrY HL.
    assert (Hcq : c <= wall s m + 1) by (apply HsqQ; rewrite HfrY; apply touch_e_self).
    destruct m as [|m'].
    - unfold wall in Hcq. lia.
    - destruct (le_lt_dec c (5 * 2 ^ s)) as [Hle|Hgt]; [lia|].
      assert (Hdec : (forall k, touch (fr (S (S s)) X) k -> k < c) \/ c <= wall s m' + 1).
      { destruct (fr (S (S s)) X) as [|hP P'] eqn:EP.
        - left. intros k Hk. exfalso. exact (no_touch_nil k Hk).
        - pose proof (canonical_fr (S (S s)) X) as HcP. rewrite EP in HcP.
          destruct (le_lt_dec c (lead hP)) as [Hle|Hlt].
          + right. pose proof (Hc3 ltac:(lia) (lead hP) (touch_top hP P' HcP)) as H1.
            replace (S m' - 1) with m' in H1 by lia. lia.
          + left. intros k Hk. pose proof (touch_le_top _ _ HcP Hk) as H1.
            change (top (hP :: P')) with (lead hP) in H1. lia. }
      destruct Hdec as [Hbelow|Hle2].
      2: { unfold wall in Hle2. destruct m'; lia. }
      destruct (an_anchored_board_comes_from_an_anchored_board s Y X c L HcY HcX Hsub HlenX Hhyp HfrY HL Hgt Hbelow)
        as (a & LV & HfrX & HLV & Hca).
      pose proof (Hb ltac:(lia) a LV HfrX HLV) as Ha3.
      destruct LV as [|l LV'].
      + assert (Hac : a < c) by (apply Hbelow; rewrite HfrX; apply touch_e_self).
        pose proof (a_lone_pin_moves_one_step s Y X c L a HcY HcX Hsub HlenX Hhyp HfrY HL Hgt HfrX Hac). lia.
      + assert (Hff : ff (S s) (l :: LV') <= s) by (unfold ff; simpl; lia).
        pose proof (pow2_mono _ _ Hff). lia. }
  (* how far the board reaches *)
  assert (Hreach : reach (S (S s)) (fr (S (S s)) Y) <= wall s (S m)).
  { pose proof (canonical_fr (S (S s)) Y) as HcQ.
    destruct (fr (S (S s)) Y) as [|h Q'] eqn:EQ.
    - rewrite reach_nil. unfold wall. lia.
    - unfold reach. destruct (pures (h :: Q')) as [|j0 l0] eqn:Ep.
      + assert (Hff : ff (S (S s)) (h :: Q') <= S (S s)) by (unfold ff; lia).
        pose proof (pow2_mono _ _ Hff). unfold wall. simpl maxl. lia.
      + assert (Hin : In (maxl (j0 :: l0)) (pures (h :: Q'))) by (rewrite Ep; apply maxl_in; discriminate).
        set (j := maxl (j0 :: l0)) in *.
        assert (Hj : j <= wall s m + 1).
        { apply HsqQ. exists (e j). split; [apply (pure_spec _ j HcQ); exact Hin | rewrite tb_e; apply Nat.eqb_refl]. }
        destruct Q' as [|h2 Q''].
        * rewrite pures_cons in Hin. destruct (is_unit h) eqn:Eu; [|destruct Hin].
          assert (Hh : h = e j).
          { destruct Hin as [Hj0|[]]. rewrite <- Hj0. apply unit_head_eq. exact Eu. }
          pose proof (Hanch j [] ltac:(rewrite Hh; reflexivity) (fr_nil _)) as Hj2.
          replace (ff (S (S s)) [h]) with (S s) by (unfold ff; simpl; lia).
          unfold wall. lia.
        * assert (Hff : ff (S (S s)) (h :: h2 :: Q'') <= s) by (unfold ff; simpl; lia).
          pose proof (pow2_mono _ _ Hff). unfold wall in *. destruct m; lia. }
  unfold inv. refine (conj HcY (conj HlenY (conj Hreach (conj _ (conj _ (conj _ _)))))).
  - intros _. exact Hanch.
  - intros k Hk. pose proof (HsqY k Hk). lia.
  - intro H. discriminate.
  - intros _ k Hk. replace (S m - 1) with m by lia. apply HsqQ. exact Hk.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 12. The game as it is defined, and the machine with its registers. *)
(* ------------------------------------------------------------------ *)

(* ---------- the mixing game, as it is defined ---------- *)

Ltac xs :=
  apply vext; intro; rewrite ?tb_xor;
  repeat match goal with |- context [tb ?a ?k] => destruct (tb a k) end; reflexivity.

(* Answer k is whole on a board when the board can be added up to make it alone. *)
Definition whole (X : list N) (k : nat) : Prop := span X (e k).

(* A query at k: the two boards agree once answer k is thrown in, and for k >= 2 answer k - 1 is whole on both. *)
Definition query_at (k : nat) (X Y : list N) : Prop :=
  1 <= k /\ same (ins (e k) X) (ins (e k) Y) /\ (2 <= k -> whole X (k - 1) /\ whole Y (k - 1)).

(* A play from the empty board with s + 2 registers; the number counts its marks. *)
Inductive play (s : nat) : nat -> list N -> Prop :=
| play_start : play s 0 []
| play_query : forall m X Y k, play s m X -> canonical Y -> length Y <= S (S s) -> query_at k X Y -> play s m Y
| play_mark : forall m X Y, play s m X -> canonical Y -> sub Y X -> length X <= S (length Y) -> play s (S m) Y.

Lemma basis_outside : forall X Y, canonical Y -> ~ sub X Y -> exists b, In b X /\ ~ span Y b.
Proof.
  induction X as [|b X IH]; intros Y HcY Hn.
  - exfalso. apply Hn. intros v Hv. apply span_nil in Hv. subst v. apply span_0.
  - destruct (span_dec Y b HcY) as [Hin|Hout].
    + destruct (IH Y HcY) as (b' & Hb' & Hout').
      * intro Hs. apply Hn. intros v Hv. apply (span_incl (b :: X) Y v); [|exact Hv].
        intros x [<-|Hx]; [exact Hin | apply Hs, span_in, Hx].
      * exists b'. split; [right; exact Hb' | exact Hout'].
    + exists b. split; [left; reflexivity | exact Hout].
Qed.

(* A query either leaves the board as it is, or swaps one vector u for u plus answer k over a common part. *)
Lemma query_split : forall k X Y, canonical X -> canonical Y -> query_at k X Y ->
  X = Y \/ exists W u, canonical W /\ gate W k /\ X = ins u W /\ Y = ins (N.lxor u (e k)) W.
Proof.
  intros k X Y HcX HcY (Hk & Hsame & Hgate).
  assert (HT : ins (e k) X = ins (e k) Y) by (apply sp_ext; [apply canonical_ins, HcX | apply canonical_ins, HcY | exact Hsame]).
  assert (HgX : gate X k).
  { destruct (Nat.eq_dec k 1) as [->|Hne]; [left; reflexivity | right; apply Hgate; lia]. }
  assert (HgY : gate Y k).
  { destruct (Nat.eq_dec k 1) as [->|Hne]; [left; reflexivity | right; apply Hgate; lia]. }
  destruct (span_dec X (e k) HcX) as [HXk|HXk]; destruct (span_dec Y (e k) HcY) as [HYk|HYk].
  - left. rewrite (ins_in_span _ X HcX HXk), (ins_in_span _ Y HcY HYk) in HT. exact HT.
  - right. exists Y, (e k). refine (conj HcY (conj HgY (conj _ _))).
    + rewrite <- HT. symmetry. apply ins_in_span; assumption.
    + rewrite N.lxor_nilpotent, ins_zero. reflexivity.
  - right. exists X, 0%N. refine (conj HcX (conj HgX (conj _ _))).
    + rewrite ins_zero. reflexivity.
    + rewrite N.lxor_0_l, HT. symmetry. apply ins_in_span; assumption.
  - destruct (list_eq_dec N.eq_dec X Y) as [Heq|Hne]; [left; exact Heq|]. right.
    assert (Hlen : length X = length Y).
    { pose proof (length_ins_out (e k) X HcX HXk) as H1. pose proof (length_ins_out (e k) Y HcY HYk) as H2.
      rewrite HT in H1. lia. }
    assert (Hns : ~ sub X Y).
    { intro Hs. apply Hne. apply sub_eq; [exact HcX | exact HcY | exact Hs | lia]. }
    destruct (basis_outside X Y HcY Hns) as (b0 & Hb0 & Hb0Y).
    assert (Hb0X : span X b0) by (apply span_in; exact Hb0).
    (* a vector of X outside Y lands in Y when answer k is added *)
    assert (Hflip : forall v, span X v -> ~ span Y v -> span Y (N.lxor v (e k))).
    { intros v Hv Hnv. assert (H1 : span (ins (e k) Y) v) by (rewrite <- HT; apply sub_ins; exact Hv).
      apply span_ins in H1. destruct H1 as [H1|H1]; [contradiction | exact H1]. }
    set (g := fun v => if span_dec Y v HcY then v else N.lxor v b0).
    set (W := canon (map g X)).
    assert (HcW : canonical W) by apply canonical_canon.
    assert (HWX : sub W X).
    { intros v Hv. apply (proj1 (span_canon (map g X) v)) in Hv. apply (span_incl (map g X) X v); [|exact Hv].
      intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & Hb). unfold g.
      destruct (span_dec Y b HcY); [apply span_in; exact Hb | apply span_xor; [apply span_in; exact Hb | exact Hb0X]]. }
    assert (HWY : sub W Y).
    { intros v Hv. apply (proj1 (span_canon (map g X) v)) in Hv. apply (span_incl (map g X) Y v); [|exact Hv].
      intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & Hb). unfold g.
      destruct (span_dec Y b HcY) as [Hin|Hout]; [exact Hin|].
      replace (N.lxor b b0) with (N.lxor (N.lxor b (e k)) (N.lxor b0 (e k))) by xs.
      apply span_xor; apply Hflip; auto. apply span_in; exact Hb. }
    assert (EX : X = ins b0 W).
    { apply sub_eq; [exact HcX | apply canonical_ins, HcW | |].
      - intros v Hv. apply (span_incl X (ins b0 W) v); [|exact Hv]. intros b Hb.
        assert (Hgb : span W (g b)) by (apply (proj2 (span_canon (map g X) (g b))), span_in, in_map; exact Hb).
        unfold g in Hgb. destruct (span_dec Y b HcY); apply span_ins; [left | right]; exact Hgb.
      - apply sub_length; [apply canonical_ins, HcW | exact HcX | apply sub_ins_in; assumption]. }
    assert (Hmeet : forall v, span X v -> span Y v -> span W v).
    { intros v HvX HvY. rewrite EX in HvX. apply span_ins in HvX. destruct HvX as [H1|H1]; [exact H1|].
      exfalso. apply Hb0Y. replace b0 with (N.lxor v (N.lxor v b0)) by xs.
      apply span_xor; [exact HvY | apply HWY; exact H1]. }
    exists W, b0. refine (conj HcW (conj _ (conj EX _))).
    + destruct (Nat.eq_dec k 1) as [E1|Hne1]; [left; exact E1|]. right.
      destruct (Hgate ltac:(lia)) as [H1 H2]. apply Hmeet; assumption.
    + symmetry. apply sub_eq; [apply canonical_ins, HcW | exact HcY | |].
      * apply sub_ins_in; [exact HWY|]. apply Hflip; assumption.
      * assert (H1 : length (ins (N.lxor b0 (e k)) W) = S (length W)).
        { apply length_ins_out; [exact HcW|]. intro Hin. apply HXk.
          replace (e k) with (N.lxor b0 (N.lxor b0 (e k))) by xs.
          apply span_xor; [exact Hb0X | apply HWX; exact Hin]. }
        assert (H2 : length (ins b0 W) = S (length W)).
        { apply length_ins_out; [exact HcW|]. intro Hin. apply Hb0Y, HWY, Hin. }
        rewrite <- EX in H2. lia.
Qed.

Lemma play_inv : forall s m X, play s m X -> inv s m X.
Proof.
  intros s m X Hp. induction Hp as [|m X Y k Hp IH HcY HlenY Hq|m X Y Hp IH HcY Hsub Hhyp].
  - apply inv_zero.
  - assert (HcX : canonical X) by apply IH. assert (HlenX : length X <= S (S s)) by apply IH.
    destruct (query_split k X Y HcX HcY Hq) as [<-|(W & u & HcW & Hg & -> & ->)]; [exact IH|].
    destruct Hq as (Hk & _). apply (inv_query s m W u k HcW Hk Hg HlenX HlenY IH).
  - apply (inv_mark s m X Y HcY Hsub Hhyp IH).
Qed.

(* The wall of the mixing game. *)
Theorem no_whole_answer_past_the_mixing_wall : forall s M X N,
  play s M X -> whole X N -> N <= wall s M.
Proof.
  intros s M X N Hp Hw. destruct (play_inv s M X Hp) as (Hc & Hlen & Ha & _).
  destruct (whole_answers_are_inside_the_reach (S (S s)) X N Hc Hlen Hw) as [H1 _]. lia.
Qed.

Theorem mixing_wall_without_a_mark : forall s X N,
  play s 0 X -> whole X N -> N <= 2 ^ S (S s) - 1.
Proof. intros s X N Hp Hw. rewrite <- wall_zero. apply (no_whole_answer_past_the_mixing_wall s 0 X N Hp Hw). Qed.

Theorem mixing_wall_with_marks : forall s M X N, 1 <= M ->
  play s M X -> whole X N -> N <= 2 ^ S (S s) - 1 + (M + 1) * 2 ^ s.
Proof. intros s M X N HM Hp Hw. rewrite <- (wall_marks s M HM). apply (no_whole_answer_past_the_mixing_wall s M X N Hp Hw). Qed.

(* Every answer past the first wall costs marks. *)
Theorem marks_needed_to_hold_an_answer : forall s M X N,
  play s M X -> whole X N -> 2 ^ S (S s) - 1 < N -> 1 <= M /\ N - (2 ^ S (S s) - 1) <= (M + 1) * 2 ^ s.
Proof.
  intros s M X N Hp Hw HN. pose proof (no_whole_answer_past_the_mixing_wall s M X N Hp Hw) as H.
  destruct M as [|M']; [rewrite wall_zero in H; lia|]. rewrite (wall_marks s (S M') ltac:(lia)) in H. lia.
Qed.

(* ---------- the machine ---------- *)

(* The registers are a list. A step acts on one register r, with the registers A before it and B after it.
   The last number is 1 for an erasure and 0 otherwise. *)
Inductive mstep : list N -> list N -> nat -> Prop :=
| ms_first : forall A r B, mstep (A ++ r :: B) (A ++ N.lxor r (e 1) :: B) 0
| ms_next : forall A r B k, 2 <= k -> In (e (k - 1)) (A ++ B) -> mstep (A ++ r :: B) (A ++ N.lxor r (e k) :: B) 0
| ms_add : forall A r B r', In r' (A ++ B) -> mstep (A ++ r :: B) (A ++ N.lxor r r' :: B) 0
| ms_erase : forall A r B, mstep (A ++ r :: B) (A ++ 0%N :: B) 1.

(* A run from n empty registers; the second number counts its erasures. The theorems below take n = s + 2. *)
Inductive run (n : nat) : nat -> list N -> Prop :=
| run_start : run n 0 (repeat 0%N n)
| run_step : forall m w R R', run n m R -> mstep R R' w -> run n (m + w) R'.

Lemma canon_mid : forall A r B, canon (A ++ r :: B) = ins r (canon (A ++ B)).
Proof.
  intros A r B. apply sp_ext; [apply canonical_canon | apply canonical_ins, canonical_canon|]. intro w.
  rewrite span_canon, span_ins, !span_canon, <- span_cons.
  split; apply span_mono; intros x Hx; rewrite ?in_app_iff in *; simpl in *; rewrite ?in_app_iff in *; tauto.
Qed.

Lemma canon_zeros : forall n, canon (repeat 0%N n) = [].
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. apply ins_zero. Qed.

Lemma same_query : forall W r k, same (ins (e k) (ins r W)) (ins (e k) (ins (N.lxor r (e k)) W)).
Proof.
  intros W r k v. rewrite !span_ins.
  replace (N.lxor (N.lxor v (e k)) r) with (N.lxor v (N.lxor r (e k))) by xs.
  replace (N.lxor (N.lxor v (e k)) (N.lxor r (e k))) with (N.lxor v r) by xs. tauto.
Qed.

Lemma length_mid : forall (A B : list N) r r', length (A ++ r' :: B) = length (A ++ r :: B).
Proof. intros. rewrite !app_length. reflexivity. Qed.

(* Every run of the machine is a play of the game, with a mark for each erasure. *)
Lemma run_play : forall s m R, run (S (S s)) m R -> play s m (canon R) /\ length R = S (S s).
Proof.
  intros s m R Hr. induction Hr as [|m w R R' Hr [IHp IHl] Hstep].
  - rewrite canon_zeros, repeat_length. split; [apply play_start | reflexivity].
  - destruct Hstep as [A r B|A r B k Hk Hin|A r B r' Hin|A r B].
    + rewrite Nat.add_0_r. split; [|rewrite (length_mid A B r); exact IHl].
      apply (play_query s m (canon (A ++ r :: B)) _ 1 IHp (canonical_canon _)).
      * pose proof (length_canon (A ++ N.lxor r (e 1) :: B)) as H. rewrite (length_mid A B r) in H. lia.
      * rewrite !canon_mid. refine (conj (le_n 1) (conj (same_query _ r 1) _)). intro H. lia.
    + rewrite Nat.add_0_r. split; [|rewrite (length_mid A B r); exact IHl].
      apply (play_query s m (canon (A ++ r :: B)) _ k IHp (canonical_canon _)).
      * pose proof (length_canon (A ++ N.lxor r (e k) :: B)) as H. rewrite (length_mid A B r) in H. lia.
      * unfold query_at. split; [lia|]. split; [rewrite !canon_mid; apply same_query|].
        intros _. unfold whole. rewrite !span_canon.
        split; apply span_in; rewrite in_app_iff in *; simpl; tauto.
    + rewrite Nat.add_0_r. split; [|rewrite (length_mid A B r); exact IHl].
      assert (E : canon (A ++ N.lxor r r' :: B) = canon (A ++ r :: B)); [|rewrite E; exact IHp].
      rewrite !canon_mid. apply ins_cong; [apply canonical_canon|].
      replace (N.lxor (N.lxor r r') r) with r' by xs. apply span_canon, span_in. exact Hin.
    + rewrite Nat.add_1_r. split; [|rewrite (length_mid A B r); exact IHl].
      apply (play_mark s m (canon (A ++ r :: B)) _ IHp (canonical_canon _)); rewrite !canon_mid, ins_zero.
      * apply sub_ins.
      * apply length_ins_le.
Qed.

(* The wall of the machine: no register, and no sum of registers, is an answer past it. *)
Theorem no_register_holds_an_answer_past_the_mixing_wall : forall s M R N,
  run (S (S s)) M R -> span R (e N) -> N <= wall s M.
Proof.
  intros s M R N Hr Hw. destruct (run_play s M R Hr) as [Hp _].
  apply (no_whole_answer_past_the_mixing_wall s M (canon R) N Hp). apply span_canon. exact Hw.
Qed.

Theorem machine_wall_with_erasures : forall s M R N, 1 <= M ->
  run (S (S s)) M R -> In (e N) R -> N <= 2 ^ S (S s) - 1 + (M + 1) * 2 ^ s.
Proof.
  intros s M R N HM Hr Hin. rewrite <- (wall_marks s M HM).
  apply (no_register_holds_an_answer_past_the_mixing_wall s M R N Hr). apply span_in. exact Hin.
Qed.

Theorem machine_wall_without_an_erasure : forall s R N,
  run (S (S s)) 0 R -> In (e N) R -> N <= 2 ^ S (S s) - 1.
Proof.
  intros s R N Hr Hin. rewrite <- wall_zero.
  apply (no_register_holds_an_answer_past_the_mixing_wall s 0 R N Hr). apply span_in. exact Hin.
Qed.

(* The plain machine: the same steps, without adding one register into another. The play is built on it. *)
Inductive pstep : list N -> list N -> nat -> Prop :=
| ps_first : forall A r B, pstep (A ++ r :: B) (A ++ N.lxor r (e 1) :: B) 0
| ps_next : forall A r B k, 2 <= k -> In (e (k - 1)) (A ++ B) -> pstep (A ++ r :: B) (A ++ N.lxor r (e k) :: B) 0
| ps_erase : forall A r B, pstep (A ++ r :: B) (A ++ 0%N :: B) 1.

Inductive prun (n : nat) : nat -> list N -> Prop :=
| prun_start : prun n 0 (repeat 0%N n)
| prun_step : forall m w R R', prun n m R -> pstep R R' w -> prun n (m + w) R'.

Lemma pstep_mstep : forall R R' w, pstep R R' w -> mstep R R' w.
Proof. intros R R' w H. destruct H; [apply ms_first | apply ms_next; assumption | apply ms_erase]. Qed.

Lemma prun_run : forall n m R, prun n m R -> run n m R.
Proof.
  intros n m R H. induction H as [|m w R R' H IH Hs]; [apply run_start|].
  exact (run_step n m w R R' IH (pstep_mstep R R' w Hs)).
Qed.

(* ------------------------------------------------------------------ *)
(* Part 13. The wall is reached: the play, for every s and M.         *)
(* ------------------------------------------------------------------ *)

Lemma e_inj : forall a b, e a = e b -> a = b.
Proof. intros a b H. rewrite <- (lead_e a), <- (lead_e b), H. reflexivity. Qed.

(* Which register sits where makes no difference to what the machine can do. *)
Lemma perm_mid : forall (A B : list N) x C, Permutation (A ++ x :: B) C ->
  exists A' B', C = A' ++ x :: B' /\ Permutation (A ++ B) (A' ++ B').
Proof.
  intros A B x C HP.
  assert (Hin : In x C) by (apply (Permutation_in x HP), in_elt).
  destruct (in_split x C Hin) as (A' & B' & ->).
  exists A', B'. split; [reflexivity | exact (Permutation_app_inv A B A' B' x HP)].
Qed.

Lemma perm_put : forall (A B A' B' : list N) x, Permutation (A ++ B) (A' ++ B') ->
  Permutation (A ++ x :: B) (A' ++ x :: B').
Proof.
  intros A B A' B' x HP.
  apply (Permutation_trans (Permutation_sym (Permutation_middle A B x))).
  apply (Permutation_trans (perm_skip x HP)). apply Permutation_middle.
Qed.

(* A step seen after the registers are shuffled. *)
Lemma pstep_perm_after : forall R1 R2 w C, pstep R1 R2 w -> Permutation R2 C ->
  exists R1', Permutation R1 R1' /\ pstep R1' C w.
Proof.
  intros R1 R2 w C Hs HP.
  destruct Hs as [A r B|A r B k Hk Hin|A r B];
    destruct (perm_mid _ _ _ _ HP) as (A' & B' & -> & HP'); exists (A' ++ r :: B');
    (split; [apply perm_put; exact HP'|]).
  - apply ps_first.
  - apply ps_next; [exact Hk | exact (Permutation_in _ HP' Hin)].
  - apply ps_erase.
Qed.

Lemma pstep_perm_before : forall R1 R2 w C, pstep R1 R2 w -> Permutation R1 C ->
  exists C2, pstep C C2 w /\ Permutation R2 C2.
Proof.
  intros R1 R2 w C Hs HP.
  destruct Hs as [A r B|A r B k Hk Hin|A r B];
    destruct (perm_mid _ _ _ _ HP) as (A' & B' & -> & HP').
  - exists (A' ++ N.lxor r (e 1) :: B'). split; [apply ps_first | apply perm_put; exact HP'].
  - exists (A' ++ N.lxor r (e k) :: B'). split; [|apply perm_put; exact HP'].
    apply ps_next; [exact Hk | exact (Permutation_in _ HP' Hin)].
  - exists (A' ++ 0%N :: B'). split; [apply ps_erase | apply perm_put; exact HP'].
Qed.

(* A step with no erasure can be taken back. *)
Lemma pstep_back : forall R1 R2, pstep R1 R2 0 -> pstep R2 R1 0.
Proof.
  intros R1 R2 Hs. inversion Hs as [A r B|A r B k Hk Hin|]; subst.
  - pose proof (ps_first A (N.lxor r (e 1)) B) as H. rewrite xor_cancel in H. exact H.
  - pose proof (ps_next A (N.lxor r (e k)) B k Hk Hin) as H. rewrite xor_cancel in H. exact H.
Qed.

(* Joined by steps with no erasure, the registers in any order. *)
Inductive conn : list N -> list N -> Prop :=
| conn_perm : forall R R', Permutation R R' -> conn R R'
| conn_step : forall R R1 R2, conn R R1 -> pstep R1 R2 0 -> conn R R2.

Lemma conn_refl : forall R, conn R R.
Proof. intro R. apply conn_perm, Permutation_refl. Qed.

Lemma conn_then_perm : forall A B C, conn A B -> Permutation B C -> conn A C.
Proof.
  intros A B C H. revert C. induction H as [R R' HP|R R1 R2 H IH Hs]; intros C HC.
  - apply conn_perm. exact (Permutation_trans HP HC).
  - destruct (pstep_perm_after R1 R2 0 C Hs HC) as (R1' & HP1 & Hs').
    exact (conn_step R R1' C (IH R1' HP1) Hs').
Qed.

Lemma conn_trans : forall A B C, conn A B -> conn B C -> conn A C.
Proof.
  intros A B C HAB HBC. induction HBC as [R R' HP|R R1 R2 H IH Hs].
  - exact (conn_then_perm A R R' HAB HP).
  - exact (conn_step A R1 R2 (IH HAB) Hs).
Qed.

Lemma conn_sym : forall A B, conn A B -> conn B A.
Proof.
  intros A B H. induction H as [R R' HP|R R1 R2 H IH Hs].
  - apply conn_perm, Permutation_sym, HP.
  - exact (conn_trans R2 R1 R (conn_step R2 R2 R1 (conn_refl R2) (pstep_back R1 R2 Hs)) IH).
Qed.

(* Bennett's rung: k + 1 blank registers, standing on answer b or on the input, leave answer b + 2^k alone. *)
Lemma bennett_rung : forall k b F, (b = 0 \/ In (e b) F) ->
  conn (F ++ repeat 0%N (S k)) (F ++ e (b + 2 ^ k) :: repeat 0%N k).
Proof.
  induction k as [|k IH]; intros b F Hb.
  - apply (conn_step _ (F ++ [0%N]) _ (conn_refl _)). simpl repeat.
    replace (b + 2 ^ 0) with (S b) by (simpl; lia).
    destruct b as [|b'].
    + exact (ps_first F 0%N []).
    + destruct Hb as [Hb|Hb]; [discriminate|].
      pose proof (ps_next F 0%N [] (S (S b')) ltac:(lia)) as H.
      replace (S (S b') - 1) with (S b') in H by lia. rewrite app_nil_r, N.lxor_0_l in H.
      exact (H Hb).
  - set (m := b + 2 ^ k). set (t := m + 2 ^ k).
    assert (Ht : t = b + 2 ^ S k) by (unfold t, m; rewrite pow2_S; lia).
    assert (E1 : (F ++ [0%N]) ++ repeat 0%N (S k) = F ++ repeat 0%N (S (S k))) by (rewrite <- app_assoc; reflexivity).
    assert (H1 : conn (F ++ repeat 0%N (S (S k))) ((F ++ [0%N]) ++ e m :: repeat 0%N k)).
    { rewrite <- E1. apply IH. destruct Hb as [Hb|Hb]; [left; exact Hb | right; apply in_or_app; left; exact Hb]. }
    assert (P1 : Permutation ((F ++ [0%N]) ++ e m :: repeat 0%N k) ((F ++ [e m]) ++ repeat 0%N (S k))).
    { rewrite <- !app_assoc. apply Permutation_app_head. simpl. apply perm_swap. }
    assert (H2 : conn ((F ++ [e m]) ++ repeat 0%N (S k)) ((F ++ [e m]) ++ e t :: repeat 0%N k)).
    { apply IH. right. apply in_or_app. right. left. reflexivity. }
    assert (P2 : Permutation ((F ++ [e m]) ++ e t :: repeat 0%N k) ((F ++ [e t]) ++ e m :: repeat 0%N k)).
    { rewrite <- !app_assoc. apply Permutation_app_head. simpl. apply perm_swap. }
    assert (H3 : conn ((F ++ [e t]) ++ e m :: repeat 0%N k) ((F ++ [e t]) ++ repeat 0%N (S k))).
    { apply conn_sym. apply IH. destruct Hb as [Hb|Hb]; [left; exact Hb | right; apply in_or_app; left; exact Hb]. }
    assert (E3 : (F ++ [e t]) ++ repeat 0%N (S k) = F ++ e (b + 2 ^ S k) :: repeat 0%N (S k))
      by (rewrite <- app_assoc, Ht; reflexivity).
    rewrite <- E3.
    exact (conn_trans _ _ _ (conn_then_perm _ _ _ (conn_trans _ _ _ (conn_then_perm _ _ _ H1 P1) H2) P2) H3).
Qed.

(* The ladder: k blank registers leave answers at the halvings above b. *)
Fixpoint tower (k b : nat) : list N :=
  match k with 0 => [] | S k' => e (b + 2 ^ k') :: tower k' (b + 2 ^ k') end.

Lemma tower_conn : forall k b F, (b = 0 \/ In (e b) F) -> conn (F ++ repeat 0%N k) (F ++ tower k b).
Proof.
  induction k as [|k IH]; intros b F Hb; [apply conn_refl|].
  apply (conn_trans _ _ _ (bennett_rung k b F Hb)).
  pose proof (IH (b + 2 ^ k) (F ++ [e (b + 2 ^ k)]) ltac:(right; apply in_or_app; right; left; reflexivity)) as H.
  rewrite <- !app_assoc in H. exact H.
Qed.

(* The ladder ends 2^k - 1 squares above b. *)
Lemma tower_top : forall k b, In (e (b + 2 ^ k - 1)) (e b :: tower k b).
Proof.
  induction k as [|k IH]; intro b.
  - left. f_equal. simpl. lia.
  - right. pose proof (IH (b + 2 ^ k)) as H.
    replace (b + 2 ^ k + 2 ^ k - 1) with (b + 2 ^ S k - 1) in H by (rewrite pow2_S; lia). exact H.
Qed.

(* What a run reaches, the registers in any order. *)
Definition reached (s m : nat) (R : list N) : Prop := exists R', prun (S (S s)) m R' /\ Permutation R R'.

Lemma reached_conn : forall s m R R', reached s m R -> conn R R' -> reached s m R'.
Proof.
  intros s m R R' Hr Hc. induction Hc as [R R' HP|R R1 R2 H IH Hs].
  - destruct Hr as (Q & Hrun & HQ). exists Q. split; [exact Hrun | exact (Permutation_trans (Permutation_sym HP) HQ)].
  - destruct (IH Hr) as (Q & Hrun & HQ).
    destruct (pstep_perm_before R1 R2 0 Q Hs HQ) as (Q2 & Hs2 & HQ2).
    exists Q2. split; [|exact HQ2]. pose proof (prun_step (S (S s)) m 0 Q Q2 Hrun Hs2) as H0.
    rewrite Nat.add_0_r in H0. exact H0.
Qed.

Lemma reached_erase : forall s m A r B, reached s m (A ++ r :: B) -> reached s (S m) (A ++ 0%N :: B).
Proof.
  intros s m A r B (Q & Hrun & HQ).
  destruct (pstep_perm_before _ _ 1 Q (ps_erase A r B) HQ) as (Q2 & Hs2 & HQ2).
  exists Q2. split; [|exact HQ2]. pose proof (prun_step (S (S s)) m 1 Q Q2 Hrun Hs2) as H0.
  rewrite Nat.add_1_r in H0. exact H0.
Qed.

Lemma reached_step : forall s m R R', reached s m R -> pstep R R' 0 -> reached s m R'.
Proof. intros s m R R' Hr Hs. exact (reached_conn s m R R' Hr (conn_step R R R' (conn_refl R) Hs)). Qed.

(* After the first erasure: one register holds answer 4u alone, with the ladder of s + 1 registers above it. *)
Lemma first_mark : forall s, reached s 1 (e (4 * 2 ^ s) :: tower (S s) (4 * 2 ^ s)).
Proof.
  intro s. pose proof (pow2_pos s) as Hpos. pose proof (pow2_S s) as HS1. pose proof (pow2_S (S s)) as HS2.
  set (u := 2 ^ s) in *. set (a1 := 2 ^ S s) in *. set (a2 := a1 + u).
  set (mx := N.lxor (e a1) (e (4 * u))).
  (* climb to the game's wall *)
  assert (R1 : reached s 0 (e a1 :: e a2 :: tower s a2)).
  { apply (reached_conn s 0 (repeat 0%N (S (S s)))).
    - exists (repeat 0%N (S (S s))). split; [apply prun_start | apply Permutation_refl].
    - pose proof (tower_conn (S (S s)) 0 [] (or_introl eq_refl)) as H. exact H. }
  (* mix answer 4u into the lowest register *)
  assert (R2 : reached s 0 (mx :: e a2 :: tower s a2)).
  { apply (reached_step s 0 _ _ R1).
    apply (ps_next [] (e a1) (e a2 :: tower s a2) (4 * u) ltac:(lia)).
    pose proof (tower_top s a2) as H. replace (a2 + 2 ^ s - 1) with (4 * u - 1) in H by (unfold a2, u; lia). exact H. }
  (* take the top of the ladder back off *)
  assert (R3 : reached s 0 ([mx; e a2] ++ repeat 0%N s)).
  { apply (reached_conn s 0 _ _ R2). apply conn_sym.
    exact (tower_conn s a2 [mx; e a2] ltac:(right; right; left; reflexivity)). }
  (* the one erasure *)
  assert (R4 : reached s 1 ([mx] ++ repeat 0%N (S s))) by exact (reached_erase s 0 [mx] (e a2) (repeat 0%N s) R3).
  (* climb again from the input and cancel the low answer *)
  assert (R5 : reached s 1 (mx :: tower (S s) 0)).
  { apply (reached_conn s 1 _ _ R4). exact (tower_conn (S s) 0 [mx] (or_introl eq_refl)). }
  assert (R6 : reached s 1 (e (4 * u) :: tower (S s) 0)).
  { assert (Hmx : N.lxor mx (e a1) = e (4 * u)).
    { unfold mx. rewrite (N.lxor_comm (e a1)). apply xor_cancel. }
    rewrite <- Hmx. apply (reached_step s 1 _ _ R5).
    apply (ps_next [] mx (tower (S s) 0) a1 ltac:(lia)).
    pose proof (tower_top (S s) 0) as H. destruct H as [H|H]; [|exact H].
    exfalso. pose proof (e_inj _ _ H) as H0. lia. }
  assert (R7 : reached s 1 ([e (4 * u)] ++ repeat 0%N (S s))).
  { apply (reached_conn s 1 _ _ R6). apply conn_sym. exact (tower_conn (S s) 0 [e (4 * u)] (or_introl eq_refl)). }
  apply (reached_conn s 1 _ _ R7).
  exact (tower_conn (S s) (4 * u) [e (4 * u)] ltac:(right; left; reflexivity)).
Qed.

(* Every erasure after the first moves the low answer and the ladder one step. *)
Lemma later_marks : forall s M, 1 <= M ->
  reached s M (e ((M + 3) * 2 ^ s) :: tower (S s) ((M + 3) * 2 ^ s)).
Proof.
  intros s M HM. induction M as [|M IH]; [lia|].
  destruct M as [|M'].
  - replace ((1 + 3) * 2 ^ s) with (4 * 2 ^ s) by lia. apply first_mark.
  - specialize (IH ltac:(lia)). set (c := (S M' + 3) * 2 ^ s) in *.
    replace ((S (S M') + 3) * 2 ^ s) with (c + 2 ^ s) by (unfold c; lia).
    change (tower (S s) c) with (e (c + 2 ^ s) :: tower s (c + 2 ^ s)) in IH.
    assert (R1 : reached s (S M') ([e c; e (c + 2 ^ s)] ++ repeat 0%N s)).
    { apply (reached_conn s _ _ _ IH). apply conn_sym.
      exact (tower_conn s (c + 2 ^ s) [e c; e (c + 2 ^ s)] ltac:(right; right; left; reflexivity)). }
    assert (R2 : reached s (S (S M')) ([e (c + 2 ^ s)] ++ repeat 0%N (S s))).
    { pose proof (reached_erase s (S M') [] (e c) (e (c + 2 ^ s) :: repeat 0%N s) R1) as H.
      apply (reached_conn s _ _ _ H). apply conn_perm. simpl. apply perm_swap. }
    apply (reached_conn s _ _ _ R2).
    exact (tower_conn (S s) (c + 2 ^ s) [e (c + 2 ^ s)] ltac:(right; left; reflexivity)).
Qed.

(* The wall is reached: some run of the plain machine with M erasures ends with the answer at the wall alone
   in a register. *)
Theorem the_plain_machine_reaches_the_mixing_wall : forall s M, exists R, prun (S (S s)) M R /\ In (e (wall s M)) R.
Proof.
  intros s M. pose proof (pow2_pos s) as Hpos. pose proof (pow2_S s) as HS1. pose proof (pow2_S (S s)) as HS2.
  destruct M as [|M'].
  - assert (Hr : reached s 0 (tower (S (S s)) 0)).
    { apply (reached_conn s 0 (repeat 0%N (S (S s)))).
      - exists (repeat 0%N (S (S s))). split; [apply prun_start | apply Permutation_refl].
      - exact (tower_conn (S (S s)) 0 [] (or_introl eq_refl)). }
    destruct Hr as (Q & Hrun & HQ). exists Q. split; [exact Hrun|]. apply (Permutation_in _ HQ).
    pose proof (tower_top (S (S s)) 0) as H. rewrite wall_zero. destruct H as [H|H]; [|exact H].
    exfalso. pose proof (e_inj _ _ H) as H0. lia.
  - destruct (later_marks s (S M') ltac:(lia)) as (Q & Hrun & HQ). exists Q. split; [exact Hrun|].
    apply (Permutation_in _ HQ). set (c := (S M' + 3) * 2 ^ s) in *.
    pose proof (tower_top (S s) c) as H.
    replace (wall s (S M')) with (c + 2 ^ S s - 1) by (unfold wall, c; lia).
    destruct H as [H|H]; [|right; exact H].
    exfalso. pose proof (e_inj _ _ H) as H0. lia.
Qed.

(* So the machine that may also add registers into one another reaches it. *)
Theorem the_mixing_wall_is_reached : forall s M, exists R, run (S (S s)) M R /\ In (e (wall s M)) R.
Proof.
  intros s M. destruct (the_plain_machine_reaches_the_mixing_wall s M) as (R & Hr & Hin).
  exists R. split; [apply prun_run; exact Hr | exact Hin].
Qed.

(* Both halves for the plain machine: it reaches the wall, and it is a machine of the bigger kind, so nothing is past it. *)
Theorem the_mixing_wall_is_exact_for_the_plain_machine : forall s M,
  (exists R, prun (S (S s)) M R /\ In (e (wall s M)) R) /\
  (forall R N, prun (S (S s)) M R -> span R (e N) -> N <= wall s M).
Proof.
  intros s M. split; [apply the_plain_machine_reaches_the_mixing_wall|].
  intros R N Hr. apply no_register_holds_an_answer_past_the_mixing_wall. apply prun_run. exact Hr.
Qed.

(* Both halves: the wall is exactly how far the machine goes. *)
Theorem the_mixing_wall_is_exact : forall s M,
  (exists R, run (S (S s)) M R /\ In (e (wall s M)) R) /\
  (forall R N, run (S (S s)) M R -> span R (e N) -> N <= wall s M).
Proof.
  intros s M. split; [apply the_mixing_wall_is_reached|].
  intros R N. apply no_register_holds_an_answer_past_the_mixing_wall.
Qed.

(* ---------- the marks a chain costs ---------- *)

(* An answer past the first gets into a register only by a step taken from the answer before it. *)
Lemma the_answer_before_was_held : forall n M R N, 2 <= N -> prun n M R ->
  (exists r, In r R /\ tb r N = true) -> exists M' R', M' <= M /\ prun n M' R' /\ In (e (N - 1)) R'.
Proof.
  intros n M R N HN Hr. induction Hr as [|m w R R' Hr IH Hstep].
  - intros (r & Hin & Hb). apply repeat_spec in Hin. subst r. rewrite tb_0 in Hb. discriminate.
  - intros (r0 & Hin & Hb).
    assert (Hkeep : (exists r, In r R /\ tb r N = true) ->
                    exists M' R0, M' <= m + w /\ prun n M' R0 /\ In (e (N - 1)) R0).
    { intro H. destruct (IH H) as (M' & R0 & HM & Hp & Hi). exists M', R0. split; [lia | split; assumption]. }
    destruct Hstep as [A r B|A r B k Hk Hink|A r B]; apply in_app_iff in Hin; destruct Hin as [Hin|[Hin|Hin]].
    + apply Hkeep. exists r0. split; [apply in_or_app; left; exact Hin | exact Hb].
    + subst r0. rewrite tb_xor, tb_e in Hb.
      replace (N =? 1) with false in Hb by (symmetry; apply Nat.eqb_neq; lia). rewrite xorb_false_r in Hb.
      apply Hkeep. exists r. split; [apply in_elt | exact Hb].
    + apply Hkeep. exists r0. split; [apply in_or_app; right; right; exact Hin | exact Hb].
    + apply Hkeep. exists r0. split; [apply in_or_app; left; exact Hin | exact Hb].
    + subst r0. rewrite tb_xor, tb_e in Hb. destruct (Nat.eq_dec N k) as [E|Hne].
      * subst k. exists m, (A ++ r :: B). split; [lia|]. split; [exact Hr|].
        apply in_app_iff in Hink. apply in_app_iff. destruct Hink as [H|H]; [left | right; right]; exact H.
      * replace (N =? k) with false in Hb by (symmetry; apply Nat.eqb_neq; exact Hne). rewrite xorb_false_r in Hb.
        apply Hkeep. exists r. split; [apply in_elt | exact Hb].
    + apply Hkeep. exists r0. split; [apply in_or_app; right; right; exact Hin | exact Hb].
    + apply Hkeep. exists r0. split; [apply in_or_app; left; exact Hin | exact Hb].
    + subst r0. rewrite tb_0 in Hb. discriminate.
    + apply Hkeep. exists r0. split; [apply in_or_app; right; right; exact Hin | exact Hb].
Qed.

(* So a run that holds an answer has held every answer before it on the way, with no more erasures. *)
Lemma answers_below_are_held : forall n M R N, prun n M R -> In (e N) R -> forall K, 1 <= K -> K <= N ->
  exists M' R', M' <= M /\ prun n M' R' /\ In (e K) R'.
Proof.
  intros n M R N Hr Hin K HK HKN. remember (N - K) as d eqn:Ed. revert N M R Hr Hin HKN Ed.
  induction d as [|d IH]; intros N M R Hr Hin HKN Ed.
  - assert (E : N = K) by lia. subst N. exists M, R. split; [lia | split; assumption].
  - destruct (the_answer_before_was_held n M R N ltac:(lia) Hr) as (M1 & R1 & HM1 & Hr1 & Hin1).
    { exists (e N). split; [exact Hin | rewrite tb_e; apply Nat.eqb_refl]. }
    destruct (IH (N - 1) M1 R1 Hr1 Hin1 ltac:(lia) ltac:(lia)) as (M2 & R2 & HM2 & Hr2 & Hin2).
    exists M2, R2. split; [lia | split; assumption].
Qed.

(* Every answer up to the first wall is held with nothing erased. *)
Theorem answers_up_to_the_first_wall_cost_no_erasure : forall s N, 1 <= N -> N <= wall s 0 ->
  exists R, prun (S (S s)) 0 R /\ In (e N) R.
Proof.
  intros s N HN Hhi. destruct (the_plain_machine_reaches_the_mixing_wall s 0) as (R & Hr & Hin).
  destruct (answers_below_are_held (S (S s)) 0 R (wall s 0) Hr Hin N HN Hhi) as (M' & R' & HM' & Hr' & Hin').
  assert (E : M' = 0) by lia. subst M'. exists R'. split; assumption.
Qed.

(* The marks a chain costs. An answer past the wall for M - 1 erasures and inside the wall for M is held by the
   plain machine with exactly M erasures, and by no machine of either kind with fewer. *)
Theorem the_marks_a_chain_costs : forall s M N, 1 <= M -> wall s (M - 1) < N -> N <= wall s M ->
  (exists R, prun (S (S s)) M R /\ In (e N) R) /\
  (forall M' R, run (S (S s)) M' R -> span R (e N) -> M <= M').
Proof.
  intros s M N HM Hlo Hhi.
  assert (Hfloor : forall M' R, run (S (S s)) M' R -> span R (e N) -> M <= M').
  { intros M' R Hr Hs. pose proof (no_register_holds_an_answer_past_the_mixing_wall s M' R N Hr Hs) as H.
    destruct (le_lt_dec M M') as [Hle|Hlt]; [exact Hle|]. exfalso.
    pose proof (wall_le s M' (M - 1) ltac:(lia)). lia. }
  split; [|exact Hfloor].
  destruct (the_plain_machine_reaches_the_mixing_wall s M) as (R & Hr & Hin).
  destruct (answers_below_are_held (S (S s)) M R (wall s M) Hr Hin N ltac:(lia) Hhi) as (M' & R' & HM' & Hr' & Hin').
  pose proof (Hfloor M' R' (prun_run _ _ _ Hr') (span_in _ _ Hin')) as H.
  assert (E : M' = M) by lia. subst M'. exists R'. split; assumption.
Qed.

(* With at most M erasures, since a wall never comes back. *)
Theorem machine_wall_with_at_most_M_erasures : forall s M M' R N, M' <= M ->
  run (S (S s)) M' R -> span R (e N) -> N <= wall s M.
Proof.
  intros s M M' R N H Hr Hs. pose proof (no_register_holds_an_answer_past_the_mixing_wall s M' R N Hr Hs).
  pose proof (wall_le s M' M H). lia.
Qed.

(* ---------- the same for the game ---------- *)

(* The game's wall is exact too: every run is a play. *)
Theorem the_mixing_game_wall_is_exact : forall s M,
  (exists X, play s M X /\ whole X (wall s M)) /\
  (forall X N, play s M X -> whole X N -> N <= wall s M).
Proof.
  intros s M. split.
  - destruct (the_mixing_wall_is_reached s M) as (R & Hr & Hin). exists (canon R).
    split; [exact (proj1 (run_play s M R Hr))|]. unfold whole. apply span_canon. apply span_in. exact Hin.
  - intros X N. apply no_whole_answer_past_the_mixing_wall.
Qed.

Theorem mixing_wall_with_at_most_M_marks : forall s M M' X N, M' <= M ->
  play s M' X -> whole X N -> N <= wall s M.
Proof.
  intros s M M' X N H Hp Hw. pose proof (no_whole_answer_past_the_mixing_wall s M' X N Hp Hw).
  pose proof (wall_le s M' M H). lia.
Qed.

Theorem a_cruder_ceiling_for_the_game : forall s M X N, play s M X -> whole X N ->
  N <= (M + 1) * 2 ^ S (S s) - 1.
Proof.
  intros s M X N Hp Hw. pose proof (no_whole_answer_past_the_mixing_wall s M X N Hp Hw) as H.
  pose proof (pow2_pos s). rewrite !pow2_S. destruct M as [|M']; unfold wall in H; lia.
Qed.

(* The marks an answer costs in the game: the same count, for plays and marks. *)
Theorem the_marks_an_answer_costs_in_the_game : forall s M N, 1 <= M -> wall s (M - 1) < N -> N <= wall s M ->
  (exists X, play s M X /\ whole X N) /\ (forall M' X, play s M' X -> whole X N -> M <= M').
Proof.
  intros s M N HM Hlo Hhi. split.
  - destruct (the_marks_a_chain_costs s M N HM Hlo Hhi) as [(R & Hr & Hin) _].
    exists (canon R). split; [exact (proj1 (run_play s M R (prun_run _ _ _ Hr)))|].
    unfold whole. apply span_canon. apply span_in. exact Hin.
  - intros M' X Hp Hw. pose proof (no_whole_answer_past_the_mixing_wall s M' X N Hp Hw) as H.
    destruct (le_lt_dec M M') as [Hle|Hlt]; [exact Hle|]. exfalso.
    pose proof (wall_le s M' (M - 1) ltac:(lia)). lia.
Qed.

(* The other half of what a query is: over a part that makes answer k - 1 whole, or with k = 1, swapping a
   vector u for u plus answer k is a query at k. *)
Lemma a_swap_is_a_query : forall W u k, 1 <= k -> gate W k ->
  query_at k (ins u W) (ins (N.lxor u (e k)) W).
Proof.
  intros W u k Hk Hg. unfold query_at. split; [exact Hk|]. split; [apply same_query|].
  intro Hk2. destruct Hg as [E|Hg]; [lia|]. unfold whole. split; apply sub_ins; exact Hg.
Qed.

(* ---------- one register, and every number of registers ---------- *)

Lemma unit_mid : forall (A B : list N) r x, A ++ r :: B = [x] -> A = [] /\ B = [] /\ r = x.
Proof.
  intros A B r x H. destruct A as [|a A]; simpl in H; [injection H as -> ->; auto|].
  injection H as _ H. destruct A; discriminate.
Qed.

(* One register holds nothing, or the first answer. *)
Lemma one_register : forall M R, run 1 M R -> R = [0%N] \/ R = [e 1].
Proof.
  intros M R Hr. induction Hr as [|m w R R' Hr IH Hstep]; [left; reflexivity|].
  destruct Hstep as [A r B|A r B k Hk Hin|A r B r' Hin|A r B];
    destruct IH as [E|E]; destruct (unit_mid _ _ _ _ E) as (-> & -> & ->);
    try (destruct Hin; fail).
  - right. rewrite N.lxor_0_l. reflexivity.
  - left. rewrite N.lxor_nilpotent. reflexivity.
  - left. reflexivity.
  - left. reflexivity.
Qed.

Theorem one_register_holds_only_the_first_answer : forall M R N, run 1 M R -> span R (e N) -> N <= 1.
Proof.
  intros M R N Hr Hs. destruct (one_register M R Hr) as [-> | ->]; apply span_singleton in Hs; destruct Hs as [Hs|Hs].
  - exfalso. exact (e_nonzero N Hs).
  - exfalso. exact (e_nonzero N Hs).
  - exfalso. exact (e_nonzero N Hs).
  - pose proof (e_inj _ _ Hs). lia.
Qed.

(* With nothing erased the wall is Bennett's, 2^n - 1, for every number of registers n. *)
Theorem with_nothing_erased_the_wall_is_bennetts : forall n, 1 <= n ->
  (exists R, run n 0 R /\ In (e (2 ^ n - 1)) R) /\
  (forall R N, run n 0 R -> span R (e N) -> N <= 2 ^ n - 1).
Proof.
  intros n Hn. destruct n as [|[|s]]; [lia| |].
  - split.
    + exists [e 1]. split; [|left; reflexivity].
      exact (run_step 1 0 0 _ _ (run_start 1) (ms_first [] 0%N [])).
    + intros R N Hr Hs. exact (one_register_holds_only_the_first_answer 0 R N Hr Hs).
  - split.
    + destruct (the_mixing_wall_is_reached s 0) as (R & Hr & Hin). exists R. split; [exact Hr|].
      rewrite wall_zero in Hin. exact Hin.
    + intros R N Hr Hs. rewrite <- wall_zero.
      exact (no_register_holds_an_answer_past_the_mixing_wall s 0 R N Hr Hs).
Qed.

(* The ceiling that takes a paragraph to prove, (M + 1) 2^n - 1, follows for every number of registers. *)
Theorem a_cruder_ceiling_for_every_number_of_registers : forall n M R N, 1 <= n ->
  run n M R -> span R (e N) -> N <= (M + 1) * 2 ^ n - 1.
Proof.
  intros n M R N Hn Hr Hs. destruct n as [|[|s]]; [lia| |].
  - pose proof (one_register_holds_only_the_first_answer M R N Hr Hs). change (2 ^ 1) with 2. lia.
  - pose proof (no_register_holds_an_answer_past_the_mixing_wall s M R N Hr Hs) as H.
    pose proof (pow2_pos s). rewrite !pow2_S. destruct M as [|M']; unfold wall in H; lia.
Qed.

(* The wall is met. The ten moves of the chapter, on two registers with one erasure, end with the fifth
   answer alone in a register, and 5 is the wall for two registers and one erasure. *)
Example ten_moves_reach_the_wall_with_two_registers : run 2 1 [e 5; e 4] /\ wall 0 1 = 5.
Proof.
  split; [|reflexivity].
  assert (R1 : run 2 0 [e 1; 0%N]) by exact (run_step 2 0 0 _ _ (run_start 2) (ms_first [] 0%N [0%N])).
  assert (R2 : run 2 0 [e 1; e 2])
    by exact (run_step 2 0 0 _ _ R1 (ms_next [e 1] 0%N [] 2 (le_n 2) (or_introl eq_refl))).
  assert (R3 : run 2 0 [0%N; e 2]) by exact (run_step 2 0 0 _ _ R2 (ms_first [] (e 1) [e 2])).
  assert (R4 : run 2 0 [e 3; e 2])
    by exact (run_step 2 0 0 _ _ R3 (ms_next [] 0%N [e 2] 3 ltac:(lia) (or_introl eq_refl))).
  assert (R5 : run 2 0 [e 3; N.lxor (e 2) (e 4)])
    by exact (run_step 2 0 0 _ _ R4 (ms_next [e 3] (e 2) [] 4 ltac:(lia) (or_introl eq_refl))).
  assert (R6 : run 2 1 [0%N; N.lxor (e 2) (e 4)])
    by exact (run_step 2 0 1 _ _ R5 (ms_erase [] (e 3) [N.lxor (e 2) (e 4)])).
  assert (R7 : run 2 1 [e 1; N.lxor (e 2) (e 4)])
    by exact (run_step 2 1 0 _ _ R6 (ms_first [] 0%N [N.lxor (e 2) (e 4)])).
  assert (R8 : run 2 1 [e 1; e 4])
    by exact (run_step 2 1 0 _ _ R7 (ms_next [e 1] (N.lxor (e 2) (e 4)) [] 2 (le_n 2) (or_introl eq_refl))).
  assert (R9 : run 2 1 [0%N; e 4]) by exact (run_step 2 1 0 _ _ R8 (ms_first [] (e 1) [e 4])).
  exact (run_step 2 1 0 _ _ R9 (ms_next [] 0%N [e 4] 5 ltac:(lia) (or_introl eq_refl))).
Qed.

Print Assumptions frozen_is_cleared.
Print Assumptions free_stays_free.
Print Assumptions free_vector_changes_nothing.
Print Assumptions one_more_register_lifts_the_reach.
Print Assumptions whole_answers_are_inside_the_reach.
Print Assumptions a_query_keeps_the_frozen_part.
Print Assumptions free_squares_of_a_part_can_be_cleared.
Print Assumptions one_more_register_reads_the_frozen_part.
Print Assumptions an_anchored_board_comes_from_an_anchored_board.
Print Assumptions a_lone_pin_moves_one_step.
Print Assumptions no_whole_answer_past_the_mixing_wall.
Print Assumptions mixing_wall_without_a_mark.
Print Assumptions mixing_wall_with_marks.
Print Assumptions marks_needed_to_hold_an_answer.
Print Assumptions no_register_holds_an_answer_past_the_mixing_wall.
Print Assumptions machine_wall_with_erasures.
Print Assumptions machine_wall_without_an_erasure.
Print Assumptions the_plain_machine_reaches_the_mixing_wall.
Print Assumptions the_mixing_wall_is_reached.
Print Assumptions the_mixing_wall_is_exact_for_the_plain_machine.
Print Assumptions the_mixing_wall_is_exact.
Print Assumptions answers_up_to_the_first_wall_cost_no_erasure.
Print Assumptions the_marks_a_chain_costs.
Print Assumptions machine_wall_with_at_most_M_erasures.
Print Assumptions the_mixing_game_wall_is_exact.
Print Assumptions mixing_wall_with_at_most_M_marks.
Print Assumptions a_cruder_ceiling_for_the_game.
Print Assumptions the_marks_an_answer_costs_in_the_game.
Print Assumptions a_swap_is_a_query.
Print Assumptions query_split.
Print Assumptions run_play.
Print Assumptions prun_run.
Print Assumptions one_register_holds_only_the_first_answer.
Print Assumptions with_nothing_erased_the_wall_is_bennetts.
Print Assumptions a_cruder_ceiling_for_every_number_of_registers.
Print Assumptions ten_moves_reach_the_wall_with_two_registers.
