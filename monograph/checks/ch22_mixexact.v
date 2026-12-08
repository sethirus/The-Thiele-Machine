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

(* Exact first-arrival times for guarded queries with no erasure. *)
From Coq Require Import List Arith Bool Lia NArith PArith MSets.MSetPositive.
Import ListNotations.
Module TickCount.
Open Scope nat_scope.
Inductive timed (s : nat) : nat -> list N -> Prop :=
| start : timed s 0 (repeat 0%N s)
| tick t A B : timed s t A -> pstep A B 0 -> timed s (S t) B.

Definition choices (other : list N) :=
  e 1 :: map (fun x => e (S (lead x))) (filter is_unit other).
Fixpoint moves (before after : list N) :=
  match after with [] => [] | r::tail =>
  map (fun bit => rev before ++ N.lxor r bit :: tail) (choices (rev before ++ tail))
    ++ moves (r::before) tail end.

Lemma choices_spec other bit : In bit (choices other) <->
  bit=e 1 \/ exists k, 2<=k /\ In (e (k-1)) other /\ bit=e k.
Proof.
  unfold choices; simpl; rewrite in_map_iff. split.
  - intros [<-|(z & <- & Z)]; [auto|]. apply filter_In in Z as [I U].
    destruct (Nat.eq_dec (lead z) 0) as [E|E]; [left; rewrite E; reflexivity|right].
    exists (S (lead z)); replace (S (lead z)-1) with (lead z) by lia.
    apply is_unit_spec in U. repeat split; try lia; congruence.
  - intros [->|(k & K & I & ->)]; [auto|right]. exists (e (k-1)).
    rewrite lead_e. split; [f_equal; lia|apply filter_In; auto using is_unit_e].
Qed.
Lemma move_parts A r B Q : In Q (map (fun bit => A ++ N.lxor r bit :: B) (choices (A++B))) <->
  exists bit, (bit=e 1 \/ exists k, 2<=k /\ In (e (k-1)) (A++B) /\ bit=e k) /\ Q=A++N.lxor r bit::B.
Proof. rewrite in_map_iff. split; intros (x & H & J); exists x; pose proof (choices_spec (A++B) x); intuition congruence. Qed.

Lemma moves_parts before tail Q : In Q (moves before tail) <->
  exists a r b bit, tail=a++r::b /\ Q=(rev before++a)++N.lxor r bit::b /\
    (bit=e 1 \/ exists k, 2<=k /\ In (e (k-1)) ((rev before++a)++b) /\ bit=e k).
Proof.
  revert before. induction tail as [|v tail IH]; intros before; cbn [moves].
  - split; [contradiction|intros (a & r & b & bit & E & _); destruct a; discriminate].
  - rewrite in_app_iff,move_parts,IH. split.
    + intros [(bit & T & Q')|(a & r & b & bit & A & Q' & T)].
      * exists [],v,tail,bit. rewrite app_nil_r; auto.
      * exists (v::a),r,b,bit. cbn [rev] in *. replace ((rev before ++ [v]) ++ a) with (rev before ++ v::a) in Q',T by (rewrite <- app_assoc; reflexivity). subst tail; auto.
    + intros ([|x a] & r & b & bit & E & Q' & T).
      * simpl in E; inversion E; subst. rewrite app_nil_r in *. left; eauto.
      * simpl in E; inversion E; subst. right. exists a,r,b,bit. cbn [rev]; replace ((rev before ++ [x]) ++ a) with (rev before ++ x::a) by (rewrite <- app_assoc; reflexivity); auto.
Qed.

Lemma moves_exact R Q : In Q (moves [] R) <-> pstep R Q 0.
Proof.
  rewrite moves_parts. simpl. split.
  - intros (a & r & b & bit & -> & -> & [->|(k & K & I & ->)]); constructor; auto.
  - intro P. inversion P; subst.
    + exists A,r,B,(e 1); auto.
    + exists A,r,B,(e k); repeat split; auto; right; exists k; auto.
Qed.

(* A prefix code for a list of registers lets the search discard
   duplicate boards while keeping the registers in their actual order. *)
Fixpoint pack (v rest : positive) :=
  match v with xH => xO rest | xO t => xI (xO (pack t rest))
  | xI t => xI (xI (pack t rest)) end.
Lemma pack_inj a : forall b q r, pack a q = pack b r -> a=b /\ q=r.
Proof.
  induction a; destruct b; simpl; intros; try discriminate;
  repeat match goal with H : xI _ = xI _ |- _ => injection H; clear H; intro H
                       | H : xO _ = xO _ |- _ => injection H; clear H; intro H end;
  try (apply IHa in H); intuition congruence.
Qed.
Fixpoint key (R : list N) : positive :=
  match R with [] => xH | x::t => xI (pack (N.succ_pos x) (key t)) end.
Lemma key_inj A : forall B, key A=key B -> A=B.
Proof.
  induction A; destruct B; simpl; intros; try congruence.
  injection H as H. apply pack_inj in H as [E F].
  apply (f_equal N.pos) in E; rewrite !N.succ_pos_spec in E; apply N.succ_inj in E.
  f_equal; auto.
Qed.
Definition unique := pair PositiveSet.empty (@nil (list N)).
Definition insert R (p : PositiveSet.t * list (list N)) :=
  if PositiveSet.mem (key R) (fst p) then p else (PositiveSet.add (key R) (fst p), R::snd p).
Definition compact rows := fold_right insert unique rows.

Lemma compact_ok rows : forall R,
  (PositiveSet.In (key R) (fst (compact rows)) <-> In R rows) /\
  (In R (snd (compact rows)) <-> In R rows).
Proof.
  induction rows as [|x xs IH]; intros R.
  - simpl. split; [split; [apply PositiveSet.empty_spec|contradiction]|tauto].
  - change (compact (x::xs)) with (insert x (compact xs)).
    unfold insert. destruct (PositiveSet.mem (key x) (fst (compact xs))) eqn:E.
    + apply PositiveSet.mem_spec in E. apply (proj1 (IH x)) in E. simpl In.
      destruct (IH R) as [A B]. rewrite A,B. intuition congruence.
    + cbn [fst snd In]. rewrite PositiveSet.add_spec. destruct (IH R) as [A B].
      rewrite A, B. unfold PositiveSet.E.eq.
      assert (F : key R = key x <-> x = R).
      { split; intro G; [symmetry; apply key_inj|]; congruence. }
      rewrite F. tauto.
Qed.

Fixpoint layer s t :=
  match t with 0 => [repeat 0%N s] | S u => snd (compact (flat_map (moves []) (layer s u))) end.
Lemma layer_exact s t : forall R, In R (layer s t) <-> timed s t R.
Proof.
  induction t; intros R.
  - simpl; split; [intros [<-|[]]; constructor|intros P; inversion P; auto].
  - cbn [layer]. rewrite (proj2 (compact_ok _ R)), in_flat_map.
    split; [intros (A & X & Y); exact (tick s t A R (proj1 (IHt A) X) (proj1 (moves_exact A R) Y))|].
    intro P. inversion P; subst. eexists; split; [apply IHt|apply moves_exact]; eassumption.
Qed.

Definition hit k rows := existsb (fun R => existsb (N.eqb (e k)) R) rows.
Lemma hit_layer s t k : hit k (layer s t) = true <->
  exists R, timed s t R /\ In (e k) R.
Proof.
  unfold hit. rewrite existsb_exists. split.
  - intros (R & I & E). apply existsb_exists in E as (z & Z & E).
    apply N.eqb_eq in E; subst. exists R; split; [apply layer_exact|]; assumption.
  - intros (R & T & I). exists R; split; [apply layer_exact; assumption|].
    apply existsb_exists. exists (e k); split; [assumption|apply N.eqb_refl].
Qed.

(* Check all first-arrival times in one traversal of successive time layers.
   Entry k in the table is the first time that answer k+1 is present. *)
Definition entry_ok now rows (p : nat * nat) :=
  match Nat.compare now (snd p) with
  | Lt => negb (hit (fst p) rows) | Eq => hit (fst p) rows | Gt => true end.
Definition advance rows := snd (compact (flat_map (moves []) rows)).
Fixpoint verify (count now : nat) rows table :=
  forallb (entry_ok now rows) table &&
  match count with 0 => true | S n => verify n (S now) (advance rows) table end.
Lemma verify_at s count now table : verify count now (layer s now) table = true ->
  forall u k t, now <= u <= now+count -> In (k,t) table ->
  entry_ok u (layer s u) (k,t) = true.
Proof.
  revert now. induction count; intros now V u k t B I; apply andb_true_iff in V as [H V].
  - replace u with now by lia. apply forallb_forall with (x:=(k,t)) in H; auto.
  - destruct (Nat.eq_dec u now) as [->|D].
    + apply forallb_forall with (x:=(k,t)) in H; auto.
    + apply (IHcount (S now)); try assumption; lia.
Qed.
Definition first_arrival s k t :=
  (exists R, timed s t R /\ In (e k) R) /\
  forall u R, timed s u R -> In (e k) R -> t<=u.
Lemma verified_times s count table :
  verify count 0 (layer s 0) table = true -> forall k t, In (k,t) table ->
  t <= count -> first_arrival s k t.
Proof.
  intros H k t E B; split.
  - apply hit_layer. pose proof (verify_at s count 0 table H t k t ltac:(lia) E) as V.
    unfold entry_ok in V; simpl in V; rewrite Nat.compare_refl in V; exact V.
  - intros u R P I. destruct (le_gt_dec t u) as [L|G]; [exact L|].
    pose proof (verify_at s count 0 table H u k t ltac:(lia) E) as V.
    unfold entry_ok in V; simpl in V. rewrite (proj2 (Nat.compare_lt_iff _ _) G) in V.
    apply negb_true_iff in V. assert (hit k (layer s u)=true) by (apply hit_layer; eauto).
    congruence.
Qed.
Definition indexed (times : list nat) := combine (seq 1 (length times)) times.
Theorem first_arrivals_for_two_registers : forall k t,
  In (k,t) (indexed [1;2;4]) -> first_arrival 2 k t.
Proof.
  intros k t I; eapply (verified_times 2 4 (indexed [1;2;4])); [vm_compute; reflexivity|exact I|].
  simpl in I; repeat (destruct I as [I|I]; [inversion I; lia|]); contradiction.
Qed.
Theorem first_arrivals_for_three_registers : forall k t,
  In (k,t) (indexed [1;2;3;5;7;9;13]) -> first_arrival 3 k t.
Proof.
  intros k t I; eapply (verified_times 3 13 (indexed [1;2;3;5;7;9;13])); [vm_compute; reflexivity|exact I|].
  simpl in I; repeat (destruct I as [I|I]; [inversion I; lia|]); contradiction.
Qed.
Theorem first_arrivals_for_four_registers_through_seven : forall k t,
  In (k,t) (indexed [1;2;3;4;6;8;10]) -> first_arrival 4 k t.
Proof.
  intros k t I; eapply (verified_times 4 10 (indexed [1;2;3;4;6;8;10])); [vm_compute; reflexivity|exact I|].
  simpl in I; repeat (destruct I as [I|I]; [inversion I; lia|]); contradiction.
Qed.
End TickCount.
Print Assumptions TickCount.first_arrivals_for_two_registers.
Print Assumptions TickCount.first_arrivals_for_three_registers.
Print Assumptions TickCount.first_arrivals_for_four_registers_through_seven.

Module WholeClock.
Import TickCount.
Definition count_units (R:list N) := length (filter is_unit R).
Definition frontier m (R:list N) :=
  (forall k, In (e k) R -> k<=m) /\
  (forall x, In x R -> forall i, m+1<i -> tb x i=false).
Lemma units_parts A x B : count_units (A++x::B) =
  count_units A + (if is_unit x then 1 else 0) + count_units B.
Proof. unfold count_units. rewrite filter_app,app_length; simpl.
  destruct (is_unit x); simpl; lia.
Qed.
Lemma one_flip_between_units i j k : N.lxor (e i) (e j) <> e k.
Proof.
  intro H. destruct (Nat.eq_dec i j) as [->|D].
  - rewrite N.lxor_nilpotent in H. exact (e_nonzero k (eq_sym H)).
  - assert (T : forall l, xorb (l=?i) (l=?j)=(l=?k)).
    { intro l. apply (f_equal (fun x=>tb x l)) in H. now rewrite tb_xor,!tb_e in H. }
    pose proof (T i) as A. pose proof (T j) as B.
    rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq _ _) D) in A.
    rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq _ _) (not_eq_sym D)) in B.
    simpl in A,B. symmetry in A,B. apply Nat.eqb_eq in A,B. lia.
Qed.

Lemma tick_bound A r B k m t :
  k<=m+1 -> frontier m (A++r::B) ->
  2*m<=t+count_units (A++r::B) -> m<=t ->
  let y:=N.lxor r (e k) in
  exists n, frontier n (A++y::B) /\ 2*n<=S t+count_units (A++y::B) /\ n<=S t.
Proof.
  intros K [units bits] budget time y.
  assert (old : forall x, In x (A++B) -> In x (A++r::B)).
  { intro x; rewrite !in_app_iff; simpl; tauto. }
  assert (fresh_bits : forall x, In x (A++y::B) -> forall i,m+1<i -> tb x i=false).
  { intros x X i I. rewrite in_app_iff in X. simpl in X.
    destruct X as [L|[<-|R]].
    - apply bits; auto using in_or_app.
    - unfold y. rewrite tb_xor,tb_e. rewrite (bits r ltac:(apply in_or_app; right; left; reflexivity) i I).
      rewrite (proj2 (Nat.eqb_neq i k) ltac:(lia)). reflexivity.
    - apply bits; [apply old,in_or_app; auto|auto]. }
  assert (UY : is_unit y=true -> r <> e (lead r)).
  { intros Y R. apply is_unit_spec in Y. unfold y in Y. rewrite R in Y at 1.
    eapply one_flip_between_units; eauto. }
  assert (Next: forall j, y=e j -> j<=m+1).
  { intros j ->. destruct (Nat.le_gt_cases j (m+1)); auto.
    specialize (fresh_bits (e j) ltac:(apply in_or_app; right; left; reflexivity) j ltac:(lia)).
    rewrite tb_e,Nat.eqb_refl in fresh_bits. discriminate. }
  rewrite units_parts in budget.
  destruct (is_unit y) eqn:Y.
  - assert (R : is_unit r=false).
    { destruct (is_unit r) eqn:R; auto. exfalso. apply (UY eq_refl),is_unit_spec; auto. }
    pose proof (proj1 (is_unit_spec y) Y) as shape.
    exists (Nat.max m (lead y)).
    assert (J:=Next _ shape).
    split.
    + split.
      * intros j X. rewrite in_app_iff in X. simpl in X.
        destruct X as [L|[E|L]].
        -- assert (j<=m) by (apply units,old,in_or_app; auto); lia.
        -- assert (lead y=j) by (rewrite E; apply lead_e). lia.
        -- assert (j<=m) by (apply units,old,in_or_app; auto); lia.
      * intros x X i I. apply fresh_bits; auto; lia.
    + rewrite units_parts,R in *. rewrite Y; lia.
  - exists m. split.
    + split; [|exact fresh_bits]. intros j X. rewrite in_app_iff in X. simpl in X.
      destruct X as [L|[E|L]]; try (apply units,old,in_or_app; auto; fail).
      rewrite E,is_unit_e in Y; discriminate.
    + rewrite units_parts,Y. destruct (is_unit r); lia.
Qed.

Lemma progress_invariant s t R : timed s t R ->
  length R=s /\ exists m, frontier m R /\ 2*m<=t+count_units R /\ m<=t.
Proof.
  intro play. induction play as [|t A B path [len [m [F [budget time]]]] step].
  - split; [apply repeat_length|]. exists 0. split; [split|lia].
    + intros k X. apply repeat_spec in X. exfalso; exact (e_nonzero k X).
    + intros x X i _. apply repeat_spec in X. subst. apply tb_0.
  - inversion step; subst; split; try (rewrite !app_length; simpl; reflexivity).
    + eapply tick_bound; eauto; lia.
    + eapply tick_bound; eauto. destruct F as [units bits].
      assert (k-1<=m) by (apply units; rewrite in_app_iff in *; simpl; tauto). lia.
Qed.
Theorem plain_tick_floor s t R k : timed s t R -> In (e k) R ->
  k<=t /\ 2*k<=t+s.
Proof.
  intros P I. destruct (progress_invariant _ _ _ P) as [len [m [[U _] [budget T]]]].
  specialize (U _ I). pose proof (filter_length_le is_unit R). unfold count_units in *. lia.
Qed.
End WholeClock.
Print Assumptions WholeClock.plain_tick_floor.

Module ClockWitness.
Import TickCount.
Fixpoint toggle_first (old new:N) (R:list N) :=
  match R with []=>[] | r::rest => if N.eqb r old then new::rest else r::toggle_first old new rest end.
Definition proposed (R:list N) k :=
  if existsb (N.eqb (e k)) R then toggle_first (e k) 0%N R
  else toggle_first 0%N (e k) R.
Fixpoint same_board (R Q:list N) : bool :=
  match R,Q with [],[]=>true | x::xs,y::ys=>N.eqb x y && same_board xs ys | _,_=>false end.
Lemma same_board_ok R Q : same_board R Q=true <-> R=Q.
Proof. revert Q; induction R; destruct Q; simpl; try (intuition discriminate).
  rewrite andb_true_iff,N.eqb_eq,IHR. intuition congruence.
Qed.
Fixpoint check target R (path:list nat) :=
  match path with
  | []=>existsb (N.eqb (e target)) R
  | k::rest=>let Q:=proposed R k in
    existsb (same_board Q) (moves [] R) && check target Q rest end.
Lemma checked_path s path target : forall t R, timed s t R -> check target R path=true ->
  exists B,timed s (t+length path) B /\ In (e target) B.
Proof.
  induction path as [|k path IH]; intros t R T H; simpl in H |- *.
  - apply existsb_exists in H as [v [V Eq]]. apply N.eqb_eq in Eq. subst.
    exists R. now rewrite Nat.add_0_r.
  - apply andb_true_iff in H as [H W]. apply existsb_exists in H as [B [M E]].
    apply same_board_ok in E. subst. apply moves_exact in M.
    replace (t+S (length path)) with (S t+length path) by lia. eapply IH; [econstructor; eauto|exact W].
Qed.
Definition witnesses4 : list (list nat) := [
[1];
[1;2];
[1;2;3];
[1;2;3;4];
[1;2;1;3;4;5];
[1;2;1;3;4;3;5;6];
[1;2;1;3;4;3;5;6;5;7];
[1;2;1;3;4;5;4;3;6;7;6;8];
[1;2;3;2;1;4;5;6;5;4;7;8;7;9];
[1;2;3;4;3;2;1;5;6;7;6;5;8;9;8;10];
[1;2;1;3;4;5;4;1;3;2;1;6;7;8;7;6;9;10;9;11];
[1;2;1;3;4;3;5;6;5;3;4;1;3;2;1;7;8;9;8;7;10;11;10;12];
[1;2;1;3;4;3;5;6;5;3;4;1;3;2;1;7;8;7;9;10;9;7;8;7;11;12;11;13];
[1;2;3;2;1;4;5;4;6;7;6;4;5;1;4;2;3;2;1;8;9;8;10;11;10;8;9;8;12;13;12;14];
[1;2;3;4;3;2;1;5;6;5;7;8;7;5;6;1;5;2;1;3;4;1;3;2;1;9;10;9;11;12;11;9;10;9;13;14;13;15]].
Definition witnesses5 : list (list nat) := [
[1];
[1;2];
[1;2;3];
[1;2;3;4];
[1;2;3;4;5];
[1;2;1;3;4;5;6];
[1;2;1;3;4;3;5;6;7];
[1;2;1;3;4;3;5;6;5;7;8];
[1;2;1;3;4;3;5;6;5;7;8;7;9];
[1;2;1;3;4;3;5;6;7;6;5;8;9;8;10];
[1;2;1;3;4;5;4;3;6;7;8;7;6;9;10;9;11];
[1;2;1;3;4;5;6;5;4;3;7;8;9;8;7;10;11;10;12];
[1;2;3;2;1;4;5;6;7;6;5;4;8;9;10;9;8;11;12;11;13];
[1;2;3;4;3;2;1;5;6;7;8;7;6;5;9;10;11;10;9;12;13;12;14];
[1;2;3;4;5;4;3;2;1;6;7;8;9;8;7;6;10;11;12;11;10;13;14;13;15];
[1;2;1;3;4;5;6;5;1;4;3;2;1;7;8;9;10;9;8;7;11;12;13;12;11;14;15;14;16];
[1;2;1;3;4;3;5;6;7;6;1;5;3;4;3;2;1;8;9;10;11;10;9;8;12;13;14;13;12;15;16;15;17];
[1;2;1;3;4;3;5;6;5;7;8;7;5;6;1;5;3;4;3;2;1;9;10;11;12;11;10;9;13;14;15;14;13;16;17;16;18];
[1;2;1;3;4;3;5;6;5;7;8;7;5;6;1;5;3;4;3;2;1;9;10;9;11;12;13;12;9;11;10;9;14;15;16;15;14;17;18;17;19];
[1;2;1;3;4;3;5;6;5;7;8;7;5;6;1;5;3;4;3;2;1;9;10;9;11;12;11;13;14;13;11;12;9;11;10;9;15;16;17;16;15;18;19;18;20];
[1;2;1;3;4;3;5;6;5;7;8;7;5;6;1;5;3;4;3;2;1;9;10;9;11;12;11;13;14;13;11;12;9;11;10;9;15;16;15;17;18;17;15;16;15;19;20;19;21];
[1;2;1;3;4;3;5;6;5;7;8;7;5;6;1;5;3;4;3;2;1;9;10;11;10;9;12;13;12;14;15;14;12;13;9;12;10;11;10;9;16;17;16;18;19;18;16;17;16;20;21;20;22];
[1;2;1;3;4;5;4;3;6;7;6;8;9;8;6;7;3;6;4;5;1;4;3;2;1;10;11;12;11;10;13;14;13;15;16;15;13;14;10;13;11;12;11;10;17;18;17;19;20;19;17;18;17;21;22;21;23];
[1;2;3;2;1;4;5;6;5;4;7;8;7;9;10;9;7;8;4;7;5;6;1;5;2;4;3;2;1;11;12;13;12;11;14;15;14;16;17;16;14;15;11;14;12;13;12;11;18;19;18;20;21;20;18;19;18;22;23;22;24];
[1;2;3;4;3;2;1;5;6;7;6;5;8;9;8;10;11;10;8;9;5;8;6;7;1;6;2;5;3;4;3;2;1;12;13;14;13;12;15;16;15;17;18;17;15;16;12;15;13;14;13;12;19;20;19;21;22;21;19;20;19;23;24;23;25];
[1;2;3;4;3;2;1;5;6;7;6;5;8;9;8;10;11;10;8;9;5;8;6;7;1;6;2;5;3;4;3;2;1;12;13;14;15;14;13;12;16;17;16;18;19;18;16;17;12;16;13;12;14;15;12;14;13;12;20;21;20;22;23;22;20;21;20;24;25;24;26];
[1;2;3;4;3;2;1;5;6;7;8;7;6;5;9;10;9;11;12;11;9;10;5;9;6;5;7;8;1;7;5;6;2;5;3;4;3;2;1;13;14;15;16;15;14;13;17;18;17;19;20;19;17;18;13;17;14;13;15;16;13;15;14;13;21;22;21;23;24;23;21;22;21;25;26;25;27];
[1;2;3;4;5;4;3;2;1;6;7;8;9;8;7;6;10;11;10;12;13;12;10;11;6;10;7;6;8;9;1;8;2;1;6;7;3;6;4;5;1;4;3;2;1;14;15;16;17;16;15;14;18;19;18;20;21;20;18;19;14;18;15;14;16;17;14;16;15;14;22;23;22;24;25;24;22;23;22;26;27;26;28];
[1;2;1;3;4;5;6;5;1;4;3;2;1;7;8;9;10;9;8;7;11;12;11;13;14;13;11;12;7;11;8;7;9;10;1;9;2;1;7;8;3;7;4;3;5;6;1;5;3;4;3;2;1;15;16;17;18;17;16;15;19;20;19;21;22;21;19;20;15;19;16;15;17;18;15;17;16;15;23;24;23;25;26;25;23;24;23;27;28;27;29];
[1;2;1;3;4;3;5;6;7;6;1;5;3;4;3;2;1;8;9;10;11;10;9;8;12;13;12;14;15;14;12;13;8;12;9;8;10;11;1;10;8;9;2;8;3;2;1;4;5;4;6;7;1;6;4;5;2;4;3;2;1;16;17;18;19;18;17;16;20;21;20;22;23;22;20;21;16;20;17;16;18;19;16;18;17;16;24;25;24;26;27;26;24;25;24;28;29;28;30];
[1;2;1;3;4;3;5;6;5;7;8;7;5;6;1;5;3;4;3;2;1;9;10;11;12;11;10;9;13;14;13;15;16;15;13;14;9;13;10;9;11;12;1;11;2;1;9;10;3;9;4;3;1;2;1;5;6;5;7;8;1;7;5;6;2;5;3;4;3;2;1;17;18;19;20;19;18;17;21;22;21;23;24;23;21;22;17;21;18;17;19;20;17;19;18;17;25;26;25;27;28;27;25;26;25;29;30;29;31]].

Definition table4 := indexed [1;2;3;4;6;8;10;12;14;16;20;24;28;32;38].
Definition table5 := indexed [1;2;3;4;5;7;9;11;13;15;17;19;21;23;25;29;33;37;41;45;49;53;57;61;65;71;77;83;91;99;109].
Fixpoint accepts s (table:list (nat*nat)) paths :=
  match table,paths with
  | [],[]=>true
  | (k,t)::rows,path::rest=>
      (length path=?t) && check k (repeat 0%N s) path && accepts s rows rest
  | _,_=>false end.
Lemma accepted s table paths k t : accepts s table paths=true -> In (k,t) table ->
  exists B,timed s t B /\ In (e k) B.
Proof.
  revert paths; induction table as [|[i u] rows IH]; intros [|path rest] A I; try discriminate; try contradiction.
  simpl in A,I. apply andb_true_iff in A as [H A]. apply andb_true_iff in H as [N H].
  destruct I as [I|I]; [|eapply IH; eauto]. inversion I; subst. apply Nat.eqb_eq in N.
  subst. apply (checked_path s path k 0 _ (start s) H).
Qed.
Lemma accepts_four : accepts 4 table4 witnesses4=true.
Proof. vm_compute; reflexivity. Qed.
Lemma accepts_five : accepts 5 table5 witnesses5=true.
Proof. vm_compute; reflexivity. Qed.
Theorem attained_four k t : In (k,t) table4 -> exists B,timed 4 t B /\ In (e k) B.
Proof. apply (accepted _ _ _ _ _ accepts_four). Qed.
Theorem attained_five k t : In (k,t) table5 -> exists B,timed 5 t B /\ In (e k) B.
Proof. apply (accepted _ _ _ _ _ accepts_five). Qed.
Lemma tight s k t : (exists B,timed s t B /\ In (e k) B) ->
  t=Nat.max k (2*k-s) -> first_arrival s k t.
Proof. intros U ->. split; auto. intros u R P I. pose proof (WholeClock.plain_tick_floor _ _ _ _ P I); lia. Qed.
Lemma early_four : forallb (fun row=> (10 <? fst row) || (snd row =? Nat.max (fst row) (2*fst row-4))) table4=true.
Proof. reflexivity. Qed.
Lemma early_five : forallb (fun row=> (15 <? fst row) || (snd row =? Nat.max (fst row) (2*fst row-5))) table5=true.
Proof. reflexivity. Qed.
Theorem exact_four_through_ten k t : In (k,t) table4 -> k<=10 -> first_arrival 4 k t.
Proof. intros I K. apply tight; [auto using attained_four|].
  pose proof early_four as H. apply forallb_forall with (x:=(k,t)) in H; auto.
  apply orb_true_iff in H as [H|H]; [apply Nat.ltb_lt in H; simpl in *; lia|now apply Nat.eqb_eq in H].
Qed.
Theorem exact_five_through_fifteen k t : In (k,t) table5 -> k<=15 -> first_arrival 5 k t.
Proof. intros I K. apply tight; [auto using attained_five|].
  pose proof early_five as H. apply forallb_forall with (x:=(k,t)) in H; auto.
  apply orb_true_iff in H as [H|H]; [apply Nat.ltb_lt in H; simpl in *; lia|now apply Nat.eqb_eq in H].
Qed.
End ClockWitness.
Print Assumptions ClockWitness.attained_four.
Print Assumptions ClockWitness.attained_five.
Print Assumptions ClockWitness.exact_four_through_ten.
Print Assumptions ClockWitness.exact_five_through_fifteen.

Module TableCoordinates.
Section Table.
Variable row : nat -> N.
Fixpoint rebuild (pennies:list nat) (v:N) : N :=
  match pennies with
  | [] => 0%N
  | p::rest => let tail:=rebuild rest v in
      if tb v p then N.lxor (row p) tail else tail
  end.

Lemma rebuild_zero P : rebuild P 0=0%N.
Proof. induction P; simpl; auto. Qed.
Lemma rebuild_xor P x y : rebuild P (N.lxor x y)=N.lxor (rebuild P x) (rebuild P y).
Proof.
  induction P as [|p rest IH]; simpl; auto. rewrite tb_xor,IH.
  destruct (tb x p),(tb y p); simpl; xsolve.
Qed.
Lemma rebuild_from_pennies P x y :
  (forall p, In p P -> tb x p=tb y p) -> rebuild P x=rebuild P y.
Proof.
  induction P as [|p rest IH]; simpl; intro H; auto.
  rewrite (H p ltac:(auto)),IH; auto.
Qed.
Lemma rebuild_basis P p :
  NoDup P -> (forall j, In j P -> tb (row p) j=(j=?p)) ->
  rebuild P (row p)=(if existsb (Nat.eqb p) P then row p else 0%N).
Proof.
  intros nd; induction nd as [|j rest absent nd IH]; intro tags; simpl; auto.
  rewrite tags by (left; reflexivity).
  rewrite IH by (intros; apply tags; right; auto).
  destruct (Nat.eq_dec p j) as [->|D].
  - rewrite Nat.eqb_refl. simpl.
    assert (existsb (Nat.eqb j) rest=false).
    { destruct (existsb (Nat.eqb j) rest) eqn:E; auto.
      apply existsb_exists in E as [x [I Y]]. apply Nat.eqb_eq in Y; congruence. }
    rewrite H. apply N.lxor_0_r.
  - rewrite (proj2 (Nat.eqb_neq p j) D),(proj2 (Nat.eqb_neq j p) (not_eq_sym D)). reflexivity.
Qed.
Variable P : list nat.
Hypothesis distinct : NoDup P.
Hypothesis tags : forall p j, In p P -> In j P -> tb (row p) j=(j=?p).
Theorem rebuild_span v : span (map row P) v -> rebuild P v=v.
Proof.
  induction 1 as [|r x member X IH]; [apply rebuild_zero|].
  apply in_map_iff in member as [p [<- Pin]].
  rewrite rebuild_xor,IH,rebuild_basis by auto.
  assert (existsb (Nat.eqb p) P=true).
  { apply existsb_exists. exists p. split; auto using Nat.eqb_refl. }
  now rewrite H.
Qed.
Theorem projection_one_to_one x y : span (map row P) x -> span (map row P) y ->
  (forall p, In p P -> tb x p=tb y p) -> x=y.
Proof.
  intros X Y E. rewrite <- (rebuild_span x X), <- (rebuild_span y Y).
  exact (rebuild_from_pennies _ _ _ E).
Qed.
Theorem every_whole_on_table_is_a_penny k : span (map row P) (e k) -> In k P.
Proof.
  intro X. destruct (in_dec Nat.eq_dec k P) as [Y|N]; auto.
  exfalso. apply (e_nonzero k). apply projection_one_to_one; auto using span_0.
  intros p I. rewrite tb_e,tb_0. apply Nat.eqb_neq. congruence.
Qed.
End Table.
End TableCoordinates.
Print Assumptions TableCoordinates.rebuild_span.
Print Assumptions TableCoordinates.projection_one_to_one.
Print Assumptions TableCoordinates.every_whole_on_table_is_a_penny.

Module TurnCoordinates.
Section Pivot.
Variable P:list nat.
Variable row:nat->N.
Variables k b:nat.
Hypothesis k_in : In k P.
Hypothesis b_out : ~In b P.
Hypothesis tags : forall p j, In p P -> In j P -> tb (row p) j=(j=?p).
Hypothesis ghost_bit : tb (row k) b=true.
Definition clear_k v := N.ldiff v (e k).
Definition rename p := if p=?k then b else p.
Definition pivot := clear_k (row k).
Definition turned p := if p=?k then pivot else
  if tb (row p) b then N.lxor (row p) pivot else row p.

Lemma clear_bit v j : tb (clear_k v) j = (tb v j && negb (j=?k)).
Proof. unfold clear_k. now rewrite tb_ldiff,tb_e. Qed.
Lemma clear_other p : In p P -> p<>k -> clear_k (row p)=row p.
Proof. intros I D. apply vext. intro j. rewrite clear_bit.
  destruct (Nat.eq_dec j k) as [->|J].
  - rewrite tags by auto. rewrite Nat.eqb_refl,(proj2 (Nat.eqb_neq k p) (not_eq_sym D)); reflexivity.
  - rewrite (proj2 (Nat.eqb_neq j k) J),andb_true_r. reflexivity.
Qed.
Lemma pivot_on_old j : In j P -> tb pivot j=false.
Proof. intro J. unfold pivot. rewrite clear_bit,tags by auto. destruct (j=?k); reflexivity. Qed.
Lemma pivot_on_new : tb pivot b=true.
Proof. unfold pivot. rewrite clear_bit,ghost_bit. rewrite (proj2 (Nat.eqb_neq b k) ltac:(congruence)); reflexivity. Qed.
Theorem turned_tags p j : In p P -> In j P -> tb (turned p) (rename j)=(j=?p).
Proof.
  intros I J. unfold turned,rename.
  destruct (Nat.eq_dec p k) as [->|Z],(Nat.eq_dec j k) as [->|D];
  rewrite ?Nat.eqb_refl, ?(proj2 (Nat.eqb_neq p k) Z), ?(proj2 (Nat.eqb_neq j k) D).
  - apply pivot_on_new.
  - now apply pivot_on_old.
  - rewrite (proj2 (Nat.eqb_neq k p) (not_eq_sym Z)).
    destruct (tb (row p) b) eqn:R; auto. rewrite tb_xor,R,pivot_on_new. reflexivity.
  - destruct (tb (row p) b); [rewrite tb_xor,pivot_on_old,xorb_false_r by auto|]; auto.
Qed.
Lemma pivot_in_both :
  span (map (fun p=>clear_k (row p)) P) pivot /\ span (map turned P) pivot.
Proof.
  split; apply span_in,in_map_iff; exists k; split; auto.
  unfold turned. now rewrite Nat.eqb_refl.
Qed.
Theorem turn_preserves_cleared_span :
  same (map turned P) (map (fun p=>clear_k (row p)) P).
Proof.
  pose proof pivot_in_both as [old new]. intro v. split; apply span_incl;
  intros z Z; apply in_map_iff in Z as [p [<- Ip]].
  - unfold turned. destruct (Nat.eq_dec p k) as [->|D].
    + now rewrite Nat.eqb_refl.
    + rewrite (proj2 (Nat.eqb_neq _ _) D).
      assert (R:span (map (fun j=>clear_k (row j)) P) (row p)).
      { apply span_in,in_map_iff. exists p; split; auto using clear_other. }
      destruct (tb (row p) b); auto using span_xor.
  - destruct (Nat.eq_dec p k) as [->|D]; [exact new|]. rewrite clear_other by auto.
    assert (R:span (map turned P) (turned p)) by (apply span_in,in_map; auto).
    unfold turned in R. rewrite (proj2 (Nat.eqb_neq _ _) D) in R.
    destruct (tb (row p) b); auto. rewrite <- (xor_cancel (row p) pivot).
    now apply span_xor.
Qed.
End Pivot.
End TurnCoordinates.
Print Assumptions TurnCoordinates.turned_tags.
Print Assumptions TurnCoordinates.turn_preserves_cleared_span.

From Coq Require Import List Arith Lia NArith Sorting.Permutation Bool.
Import ListNotations.
Module ClockLayers.
Import TickCount.
Local Open Scope nat_scope.
Lemma move_up_to_order R Q U :
  Permutation R U -> pstep R Q 0 ->
  exists V, In V (moves [] U) /\ Permutation Q V.
Proof.
  intros P T. apply moves_exact in T. apply moves_parts in T.
  destruct T as (a&r&b&bit&->&->&gate). cbn in gate |- *.
  assert (I:In r U) by (eapply Permutation_in; [exact P|apply in_or_app;right;left;auto]).
  destruct (in_split _ _ I) as (c&d&->).
  assert (rest:Permutation (a++b) (c++d)).
  { apply (@Permutation_cons_app_inv N _ _ _ r). eapply Permutation_trans; [apply Permutation_middle|exact P]. }
  exists (c++N.lxor r bit::d). split.
  - apply moves_parts. exists c,r,d,bit. cbn. repeat split; auto.
    destruct gate as [E|(k&K&I'&E)]; [auto|right;exists k;repeat split;auto].
    eapply Permutation_in; eauto.
  - eapply Permutation_trans; [symmetry;apply Permutation_middle|].
    eapply Permutation_trans; [apply perm_skip;exact rest|apply Permutation_middle].
Qed.

Fixpoint insert_reg (x:N) R := match R with
 | []=>[x] | y::ys=>if N.leb x y then x::R else y::insert_reg x ys end.
Fixpoint ordered (R:list N) := match R with []=>[] | x::xs=>insert_reg x (ordered xs) end.
Lemma insert_perm x R : Permutation (x::R) (insert_reg x R).
Proof. induction R as [|y ys IH]; simpl;auto. destruct (x<=?y)%N; [auto|].
  eapply Permutation_trans; [apply perm_swap|apply perm_skip;exact IH].
Qed.
Lemma ordered_perm R : Permutation R (ordered R).
Proof. induction R; simpl;auto. eapply Permutation_trans;[apply perm_skip;exact IHR|apply insert_perm]. Qed.

Section FiniteCertificate.
Variable cap size:nat.
Variable row:nat -> list N * nat.
Variable find:list N -> nat.
Variable goals:list (nat*nat).
Definition covered_at ticks R :=
  let Q:=ordered R in let i:=find Q in let '(V,d):=row i in
  (i<?size) && ClockWitness.same_board Q V && (d<=?ticks).
Definition safe_goals R d := forallb (fun kt=>
  (snd kt<=?d) || negb (existsb (N.eqb (e (fst kt))) R)) goals.
Definition sound_row i := let '(R,d):=row i in safe_goals R d &&
  (if S d<?cap then forallb (covered_at (S d)) (moves [] R) else true).
Fixpoint check_rows n := match n with 0=>true | S j=>sound_row j && check_rows j end.
Definition check s := covered_at 0 (repeat 0%N s) && check_rows size.

Lemma covered_ok t R : covered_at t R=true ->
  exists i V d, i<size /\ row i=(V,d) /\ Permutation R V /\ d<=t.
Proof.
  unfold covered_at. remember (find (ordered R)) as i.
  destruct (row i) as [V d] eqn:E. rewrite !andb_true_iff, Nat.ltb_lt,Nat.leb_le,ClockWitness.same_board_ok.
  intros [[I F] B]. exists i,V,d. subst V. auto using ordered_perm.
Qed.
Lemma rows_ok n i : check_rows n=true -> i<n -> sound_row i=true.
Proof. induction n; [lia|]. cbn [check_rows]. rewrite andb_true_iff.
  intros [A B] I. destruct (Nat.eq_dec i n); [congruence|apply IHn;auto;lia].
Qed.
Lemma coverage s t R : check s=true -> timed s t R -> t<cap ->
  exists i V d, i<size /\ row i=(V,d) /\ Permutation R V /\ d<=t.
Proof.
  unfold check; rewrite andb_true_iff. intros [start all] path. induction path as [|t A B path IHpath edge];intro T.
  - apply covered_ok;exact start.
  - destruct (IHpath ltac:(lia)) as (i&V&d&I&E&O&D).
    pose proof (rows_ok size i all I) as H. unfold sound_row in H. rewrite E in H.
    apply andb_true_iff in H as [_ H]. rewrite (proj2 (Nat.ltb_lt (S d) cap) ltac:(lia)) in H.
    destruct (move_up_to_order _ _ _ O edge) as (U&next&perm).
    apply forallb_forall with (x:=U) in H; auto.
    destruct (covered_ok _ _ H) as (j&W&z&J&F&Z&N).
    exists j,W,z. repeat split; auto; [etransitivity;eassumption|lia].
Qed.
Theorem certificate_excludes s : check s=true -> forall k limit,
  In (k,limit) goals -> limit<=cap -> forall t R, timed s t R -> In (e k) R -> limit<=t.
Proof.
  intros C k limit entry L t R run hit. destruct (le_lt_dec limit t);auto.
  destruct (coverage _ _ _ C run ltac:(lia)) as (i&V&d&I&E&O&D).
  assert (U:In (e k) V) by (eapply Permutation_in;eauto).
  unfold check in C;apply andb_true_iff in C as [_ A].
  pose proof (rows_ok _ _ A I) as H. unfold sound_row in H. rewrite E in H.
  apply andb_true_iff in H as [safe _]. unfold safe_goals in safe.
  apply forallb_forall with (x:=(k,limit)) in safe;auto.
  cbn [fst snd] in safe. apply orb_true_iff in safe as [S|S]; [apply Nat.leb_le in S;lia|].
  apply negb_true_iff in S. assert (existsb (N.eqb (e k)) V=true).
  { apply existsb_exists. exists (e k);auto using N.eqb_refl. } congruence.
Qed.
End FiniteCertificate.
Definition late_four := filter (fun kt => 10 <? fst kt) ClockWitness.table4.
Definition check_four size row find := check 38 size row find late_four 4.
Theorem four_clock_exact size row find : check_four size row find=true ->
  forall k t, In (k,t) ClockWitness.table4 -> first_arrival 4 k t.
Proof.
  intros C k t I. destruct (le_lt_dec k 10) as [K|K].
  - now apply ClockWitness.exact_four_through_ten.
  - split; [now apply ClockWitness.attained_four|].
    apply (certificate_excludes _ _ _ _ _ _ C); [apply filter_In;split;auto;apply Nat.ltb_lt;exact K|].
    assert (F:forallb (fun p=>snd p<=?38) ClockWitness.table4=true) by reflexivity.
    apply forallb_forall with (x:=(k,t)) in F;auto. now apply Nat.leb_le.
Qed.
End ClockLayers.
Print Assumptions ClockLayers.certificate_excludes.
Print Assumptions ClockLayers.four_clock_exact.

From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Module FiveMixWitness.
Import TickCount.
Local Open Scope nat_scope.
Definition flip (R:list N) (ij:nat*nat) :=
 let '(i,k):=ij in firstn i R++ N.lxor (nth i R 0%N) (e k)::skipn (S i) R.
Fixpoint verify target R (moves0:list (nat*nat)) := match moves0 with
| []=>existsb (N.eqb (e target)) R
| ij::tail=>let Q:=flip R ij in existsb (ClockWitness.same_board Q) (moves [] R) && verify target Q tail end.
Lemma correct s path k : forall R t,timed s t R -> verify k R path=true ->
 exists Q,timed s (t+length path) Q /\ In (e k) Q.
Proof. induction path as [|ij tail IH];intros R t T V;cbn [verify] in V.
- apply existsb_exists in V as [v [I E]]. apply N.eqb_eq in E;subst. exists R;rewrite Nat.add_0_r;auto.
- apply andb_true_iff in V as [M V]. apply existsb_exists in M as [Q [move E]].
  apply ClockWitness.same_board_ok in E;subst Q. apply moves_exact in move.
  replace (t+length(ij::tail)) with (S t+length tail) by (simpl;lia).
  eapply IH;[eapply tick;eauto|exact V].
Qed.
Definition path_29 := [
  (0,1);(1,2);(2,3);(3,4);(4,5);(1,6);(1,2);(0,7);(0,1);(1,8);
  (1,6);(4,9);(4,5);(3,10);(3,4);(4,11);(4,9);(1,12);(1,8);(4,13);
  (4,11);(2,14);(4,13);(4,11);(1,12);(1,8);(4,11);(4,9);(3,10);(3,1);
  (4,9);(4,2);(2,3);(1,8);(0,15);(1,3);(4,4);(4,2);(3,5);(3,1);
  (4,6);(4,4);(0,7);(4,6);(3,16);(4,4);(3,5);(4,17);(4,4);(1,18);
  (4,17);(4,1);(3,16);(3,2);(1,3);(0,19);(0,15);(3,20);(3,2);(0,21);
  (0,19);(4,22);(4,1);(0,23);(0,21);(3,24);(0,23);(0,19);(3,20);(0,25);
  (0,19);(1,26);(0,25);(0,23);(3,24);(3,15);(0,23);(0,16);(3,17);(3,15);
  (1,18);(3,27);(3,17);(0,28);(3,27);(3,15);(0,16);(3,29);(3,15)].
Theorem reached_29 : exists R,timed 5 89 R /\ In (e 29) R.
Proof. apply (correct 5 path_29 29 _ 0 (start 5));vm_compute;reflexivity. Qed.
Definition path_30 := [
  (0,1);(1,2);(2,3);(3,4);(4,5);(2,6);(2,3);(1,7);(1,2);(0,8);
  (0,1);(1,9);(1,7);(2,10);(2,6);(4,11);(4,5);(2,12);(2,10);(1,13);
  (1,9);(2,14);(2,12);(3,15);(2,14);(2,12);(1,13);(1,9);(2,12);(2,10);
  (4,11);(4,1);(2,10);(2,2);(1,9);(1,3);(3,4);(0,16);(4,4);(4,1);
  (1,5);(1,3);(2,6);(1,5);(1,1);(2,2);(1,7);(1,1);(0,8);(1,7);
  (2,17);(1,5);(2,6);(1,18);(1,5);(4,19);(1,18);(1,1);(2,17);(2,2);
  (0,16);(0,3);(4,4);(0,20);(0,3);(2,21);(2,2);(0,22);(0,20);(1,23);
  (1,1);(0,24);(0,22);(2,25);(0,24);(0,20);(2,21);(0,26);(0,20);(4,27);
  (0,26);(0,24);(2,25);(2,16);(0,24);(0,17);(2,18);(2,16);(4,19);(2,28);
  (2,18);(0,29);(2,28);(2,16);(0,17);(2,30);(2,16)].
Theorem reached_30 : exists R,timed 5 97 R /\ In (e 30) R.
Proof. apply (correct 5 path_30 30 _ 0 (start 5));vm_compute;reflexivity. Qed.
Definition path_31 := [
  (0,1);(1,2);(2,3);(3,4);(4,5);(2,6);(2,3);(1,7);(1,2);(0,8);
  (0,1);(1,9);(1,7);(2,10);(2,6);(1,11);(1,9);(4,12);(4,5);(1,13);
  (1,11);(2,14);(1,13);(1,9);(2,10);(1,15);(1,9);(3,16);(1,15);(1,13);
  (2,14);(2,9);(1,13);(1,10);(2,11);(2,9);(4,12);(4,9);(2,11);(2,1);
  (1,10);(1,2);(4,9);(4,3);(3,4);(0,17);(2,4);(2,1);(4,5);(4,3);
  (1,6);(4,5);(4,1);(1,2);(4,7);(4,1);(0,8);(4,7);(1,18);(4,5);
  (1,6);(4,19);(4,5);(2,20);(4,19);(4,1);(1,18);(1,2);(0,17);(0,3);
  (2,4);(0,21);(0,3);(1,22);(1,2);(0,23);(0,21);(4,24);(4,1);(0,25);
  (0,23);(1,26);(0,25);(0,21);(1,22);(0,27);(0,21);(2,28);(0,27);(0,25);
  (1,26);(1,17);(0,25);(0,18);(1,19);(1,17);(2,20);(1,29);(1,19);(0,30);
  (1,29);(1,17);(0,18);(1,31);(1,17)].
Theorem reached_31 : exists R,timed 5 105 R /\ In (e 31) R.
Proof. apply (correct 5 path_31 31 _ 0 (start 5));vm_compute;reflexivity. Qed.
End FiveMixWitness.
Print Assumptions FiveMixWitness.reached_29.
Print Assumptions FiveMixWitness.reached_30.
Print Assumptions FiveMixWitness.reached_31.

From Coq Require Import List Arith Lia NArith Bool Sorting.Permutation.
Import ListNotations.
Module PairReduction.
Import TickCount.
Local Open Scope nat_scope.
Definition simple x := N.eqb x 0 || is_unit x.
Definition thin x := simple x || simple (N.ldiff x (e (lead x))).
Lemma simple_zero : simple 0=true. Proof. reflexivity. Qed.
Lemma simple_e k : simple (e k)=true.
Proof. unfold simple;rewrite is_unit_e,orb_true_r;auto. Qed.
Lemma simple_cases x : simple x=true -> x=0%N \/ exists i,x=e i.
Proof. unfold simple;rewrite orb_true_iff,N.eqb_eq,is_unit_spec;intros [H|H];eauto. Qed.
Lemma overlaps x k : N.land x (e k)=(if tb x k then e k else 0%N).
Proof. apply vext;intro j;rewrite tb_land,tb_e. destruct (Nat.eq_dec j k) as [->|D].
  - rewrite Nat.eqb_refl. destruct (tb x k); [rewrite tb_e,Nat.eqb_refl|rewrite tb_0];reflexivity.
  - rewrite (proj2 (Nat.eqb_neq j k) D),andb_false_r.
    destruct (tb x k);[rewrite tb_e;(symmetry;apply Nat.eqb_neq);auto|rewrite tb_0;auto].
Qed.
Lemma project_simple x a : simple a=true -> simple (N.land x a)=true.
Proof. intro A;destruct (simple_cases a A) as [->|[j ->]].
  - rewrite N.land_0_r;reflexivity.
  - rewrite overlaps;destruct (tb x j);auto using simple_e.
Qed.
Lemma pair_is_thin a b : simple a=true -> simple b=true -> thin (N.lor a b)=true.
Proof.
  intros A B;destruct (simple_cases a A) as [->|[i ->]];[rewrite N.lor_0_l;unfold thin;now rewrite B|].
  destruct (simple_cases b B) as [->|[j ->]];[rewrite N.lor_0_r;unfold thin;now rewrite A|].
  destruct (Nat.eq_dec i j) as [->|D];[rewrite N.lor_diag;unfold thin;now rewrite simple_e|].
  assert (top:lead (N.lor (e i) (e j))=Nat.max i j).
  { unfold lead;rewrite N.log2_lor,N2Nat.inj_max;change (Nat.max (lead (e i)) (lead (e j))=Nat.max i j).
    now rewrite !lead_e. }
  unfold thin;apply orb_true_iff;right;rewrite top.
  assert (strip:forall lo hi,lo<hi -> N.ldiff (N.lor (e lo) (e hi)) (e hi)=e lo).
  { intros lo hi L;apply vext;intro n;rewrite tb_ldiff,tb_lor,!tb_e.
    destruct (n=?lo) eqn:E,(n=?hi) eqn:F;try reflexivity.
    apply Nat.eqb_eq in E,F;lia. }
  destruct (le_dec i j);[rewrite Nat.max_r,strip by lia|rewrite Nat.max_l,N.lor_comm,strip by lia];apply simple_e.
Qed.
Lemma project_thin x a b : simple a=true -> simple b=true -> thin (N.land x (N.lor a b))=true.
Proof. intros A B. rewrite N.land_lor_distr_r. apply pair_is_thin;auto using project_simple. Qed.

Definition reading (R:list N) i := nth i R 0%N.
Definition remembered R (old:nat->N) i :=
  let x:=reading R i in if simple x then x else old i.
Definition masks (a b:nat->N) i := N.lor (a i) (b i).
Fixpoint cut (f:nat->N) i (R:list N) := match R with
  | []=>[] | x::xs=> N.land x (f i)::cut f (S i) xs end.
Lemma cut_app f A : forall i B, cut f i (A++B)=cut f i A++cut f (i+length A) B.
Proof. induction A;intros i B;cbn [cut length app];[now rewrite Nat.add_0_r|].
  rewrite IHA; replace (S i+length A) with (i+S(length A)) by lia;reflexivity. Qed.
Lemma cut_len f i R : length(cut f i R)=length R.
Proof. revert i;induction R;intro i;cbn;auto. Qed.
Lemma cut_read f R : forall i j, reading (cut f i R) j=N.land (reading R j) (f (i+j)).
Proof.
  induction R as [|x R IH];intros i [|j];cbn [reading cut nth];rewrite ?N.land_0_l;try reflexivity.
  - now rewrite Nat.add_0_r.
  - change (reading (cut f (S i) R) j=N.land (reading R j) (f (i+S j))).
    rewrite IH. replace (S i+j) with (i+S j) by lia;reflexivity.
Qed.
Lemma absorb_r x y : N.land x (N.lor x y)=x.
Proof. apply vext;intro j;rewrite tb_land,tb_lor;destruct (tb x j);reflexivity. Qed.
Lemma absorb_l x y : N.land x (N.lor y x)=x.
Proof. rewrite N.lor_comm;apply absorb_r. Qed.
Lemma cut_same f g R : (forall i, N.land (reading R i) (f i)=N.land (reading R i) (g i)) ->
 cut f 0 R=cut g 0 R.
Proof. intro F;apply nth_ext with (d:=0%N) (d':=0%N);[now rewrite !cut_len|].
  intros i _. change (reading (cut f 0 R) i=reading (cut g 0 R) i). now rewrite !cut_read. Qed.
Lemma remember_simple R old : (forall i,simple (old i)=true) ->
  forall i,simple (remembered R old i)=true.
Proof. unfold remembered;intros base i;destruct (simple (reading R i)) eqn:E;auto. Qed.
Lemma cut_is_thin a b R i : (forall n,simple (a n)=true) -> (forall n,simple (b n)=true) ->
  Forall (fun x=>thin x=true) (cut (masks a b) i R).
Proof. intros A B;revert i;induction R;intro i;cbn [cut];constructor;auto;apply project_thin;auto. Qed.
Lemma subset_bit x k : N.land (e k) x=(if tb x k then e k else 0%N).
Proof. rewrite N.land_comm;apply overlaps. Qed.
Lemma cut_flip r bit f :
 N.land (N.lxor r (e bit)) f =
 if tb f bit then N.lxor (N.land r f) (e bit) else N.land r f.
Proof.
  destruct (tb f bit) eqn:E;apply vext;intro j;rewrite !tb_land,!tb_xor,?tb_land,!tb_e.
  all: destruct (Nat.eq_dec j bit) as [->|D].
  all: try rewrite Nat.eqb_refl,E;try rewrite (proj2 (Nat.eqb_neq _ _) D).
  all: repeat match goal with |-context[tb ?a ?b]=>destruct (tb a b) end;reflexivity.
Qed.
Lemma guard_in_cut f R A r B v :
 R=A++r::B -> (forall i,simple (reading R i)=true -> N.land (reading R i) (f i)=reading R i) ->
 simple v=true -> In v (A++B) -> In v (cut f 0 A++cut f (S(length A)) B).
Proof.
  intros -> F simplev I. apply in_app_iff in I as [I|I];apply in_or_app.
  - left. destruct (In_nth _ _ 0%N I) as [n [N E]].
    assert (W:reading (A++r::B) n=v) by (unfold reading;rewrite app_nth1;auto).
    specialize (F n ltac:(now rewrite W)). rewrite W in F.
    replace v with (reading (cut f 0 A) n); [apply nth_In;now rewrite cut_len|].
    rewrite cut_read. unfold reading;now rewrite E.
  - right. destruct (In_nth _ _ 0%N I) as [n [N E]].
    assert (W:reading (A++r::B) (S(length A)+n)=v).
    { unfold reading;rewrite app_nth2 by lia. replace (S(length A)+n-length A) with (S n) by lia;auto. }
    specialize (F _ ltac:(now rewrite W));rewrite W in F.
    replace v with (reading (cut f (S(length A)) B) n);[apply nth_In;now rewrite cut_len|].
    rewrite cut_read. unfold reading;now rewrite E.
Qed.

Lemma project_step f R Q : pstep R Q 0 ->
 (forall i,simple (reading R i)=true -> N.land (reading R i) (f i)=reading R i) ->
 cut f 0 R=cut f 0 Q \/ pstep (cut f 0 R) (cut f 0 Q) 0.
Proof.
  intros step keep. apply moves_exact,moves_parts in step.
  destruct step as (A&r&B&bit&->&->&gate). cbn [rev app] in gate |- *.
  assert (G:exists k,bit=e k /\ (k=1 \/ 2<=k /\ In (e (k-1)) (A++B))).
  { destruct gate as [E|(k&K&I&E)];[exists 1|exists k];auto. }
  destruct G as (k&->&G). rewrite !cut_app;cbn [cut Nat.add]. rewrite cut_flip.
  destruct (tb (f (length A)) k); [right|left;reflexivity].
  destruct G as [->|[K I]];[constructor|].
  apply ps_next;auto. eapply (guard_in_cut _ _ _ _ _ _ eq_refl keep);auto using simple_e.
Qed.
Inductive path (R:list N) : nat -> list N -> Prop :=
 | nil_path : path R 0 R
 | cons_path Q t F : pstep R Q 0 -> path Q t F -> path R (S t) F.
Lemma append_tick R t Q : path R t Q -> forall F,pstep Q F 0 -> path R (S t) F.
Proof. induction 1;intros;[econstructor;[eassumption|constructor]|econstructor;eauto]. Qed.
Lemma from_timed s t R : timed s t R -> path (repeat 0%N s) t R.
Proof. induction 1;[constructor|eapply append_tick;eauto]. Qed.
Inductive short_path (R:list N) : nat -> list N -> Prop :=
 | short_end : short_path R 0 R
 | short_cons Q t F : pstep R Q 0 -> Forall (fun x=>thin x=true) Q ->
      short_path Q t F -> short_path R (S t) F.
Theorem compress R t F : path R t F ->
 exists future, (forall i,simple (future i)=true) /\
    (forall i,simple (reading R i)=true -> future i=reading R i) /\
 forall past, (forall i,simple (past i)=true) ->
 exists u D, u<=t /\ short_path (cut (masks (remembered R past) future) 0 R) u D /\
      (forall k,In (e k) F -> In (e k) D).
Proof.
  induction 1 as [R|R Q t F step tail [next [simple_next [remember_next IH]]]].
  - exists (remembered R (fun _=>0%N)). split;[apply remember_simple;reflexivity|].
    split;[intros i E;unfold remembered;now rewrite E|].
    intros past P. exists 0,(cut (masks (remembered R past) (remembered R (fun _=>0%N))) 0 R).
    repeat split;try constructor. intros k I. destruct (In_nth _ _ 0%N I) as (i&bound&E).
    assert (W:reading R i=e k) by exact E.
    assert (V:reading (cut (masks (remembered R past) (remembered R (fun _=>0%N))) 0 R) i=e k).
    { rewrite cut_read. unfold masks,remembered. cbn [Nat.add]. rewrite W,simple_e,absorb_r;reflexivity. }
    rewrite <- V. apply nth_In;now rewrite cut_len.
  - exists (remembered R next). split;[now apply remember_simple|].
    split;[intros i E;unfold remembered;now rewrite E|]. intros past P.
    set (last:=remembered R past). assert (SL:forall i,simple(last i)=true) by (apply remember_simple;auto).
    destruct (IH last SL) as (u&D&U&run&endok).
    set (mask:=masks last next).
    assert (start:cut (masks last (remembered R next)) 0 R=cut mask 0 R).
    { apply cut_same;intro i. unfold mask,masks,last,remembered.
      destruct (simple (reading R i)); [now rewrite !absorb_r|reflexivity]. }
    assert (finish:cut (masks (remembered Q last) next) 0 Q=cut mask 0 Q).
    { apply cut_same;intro i. unfold mask,masks,remembered. destruct (simple (reading Q i)) eqn:E;auto.
      rewrite (remember_next _ E),absorb_r,absorb_l;auto. }
    assert (preserve:forall i,simple (reading R i)=true -> N.land (reading R i) (mask i)=reading R i).
    { unfold mask,masks,last,remembered. intros i E;rewrite E;apply absorb_r. }
    rewrite finish in run. change (exists u D,u<=S t /\ short_path (cut (masks last (remembered R next)) 0 R) u D /\ (forall k,In (e k) F -> In (e k) D)).
    rewrite start. destruct (project_step _ _ _ step preserve) as [same|move].
    + exists u,D. rewrite same. repeat split;auto;lia.
    + exists (S u),D. split;[lia|]. split;auto. econstructor;[exact move|apply cut_is_thin;auto|exact run].
Qed.

Lemma cut_zero s f i : cut f i (repeat 0%N s)=repeat 0%N s.
Proof. revert i;induction s;intro i;cbn;[reflexivity|now rewrite IHs]. Qed.
Theorem whole_answer_with_two_bits s t R k : timed s t R -> In (e k) R ->
 exists u D, u<=t /\ short_path (repeat 0%N s) u D /\ In (e k) D.
Proof.
  intros T I. destruct (compress _ _ _ (from_timed _ _ _ T)) as (future&_&_&F).
  destruct (F (fun _=>0%N) ltac:(reflexivity)) as (u&D&U&P&K).
  rewrite cut_zero in P. exists u,D;auto.
Qed.

Definition five_times := indexed [1;2;3;4;5;7;9;11;13;15;17;19;21;23;25;
  29;33;37;41;45;49;53;57;61;65;71;77;83;89;97;105].
Definition late_times := filter (fun kt=>15<?fst kt) five_times.
Definition all_thin := forallb thin.
Section Certificate.
Variable size:nat.
Variable row:nat -> list N * nat.
Variable find:list N -> nat.
Definition local i := let '(R,d):=row i in ClockLayers.safe_goals late_times R d &&
  (if S d<?105 then forallb (fun Q=>negb (all_thin Q) || ClockLayers.covered_at size row find (S d) Q)
  (moves [] R) else true).
Fixpoint check_rows n := match n with 0=>true | S j=>local j && check_rows j end.
Definition check_five := ClockLayers.covered_at size row find 0 (repeat 0%N 5) && check_rows size.
Lemma rows_ok n i : check_rows n=true -> i<n -> local i=true.
Proof. induction n;[lia|]. cbn [check_rows];rewrite andb_true_iff.
  intros [A B] J;destruct (Nat.eq_dec i n);[congruence|apply IHn;auto;lia]. Qed.
Lemma final_covered R u F : short_path R u F -> check_rows size=true ->
 forall i V d t, i<size -> row i=(V,d) -> Permutation R V -> d<=t -> t+u<105 ->
 exists j W z,j<size /\ row j=(W,z) /\ Permutation F W /\ z<=t+u.
Proof.
  induction 1 as [R|R Q u F move T tail IH];intros all i V d t I E O D H.
  - exists i,V,d;rewrite Nat.add_0_r;auto.
  - pose proof (rows_ok _ _ all I) as L. unfold local in L;rewrite E in L.
    apply andb_true_iff in L as [_ L]. rewrite (proj2 (Nat.ltb_lt (S d) 105) ltac:(lia)) in L.
    destruct (ClockLayers.move_up_to_order _ _ _ O move) as (U&next&P).
    apply forallb_forall with (x:=U) in L;auto.
    assert (A:all_thin U=true).
    { unfold all_thin;apply forallb_forall;intros x X. eapply Forall_forall in T;[exact T|].
      eapply Permutation_in;[symmetry;exact P|exact X]. }
    rewrite A in L. cbn [negb orb] in L.
    destruct (ClockLayers.covered_ok _ _ _ _ _ L) as (j&W&z&J&G&PW&Z).
    replace (t+S u) with (S t+u) by lia. eapply (IH all j W z (S t));eauto;try lia.
    etransitivity;eassumption.
Qed.
Theorem five_lower : check_five=true -> forall k bound, In (k,bound) late_times ->
  forall t R,timed 5 t R -> In (e k) R -> bound<=t.
Proof.
  intros C k bound entry t R run hit. destruct (le_lt_dec bound t);auto.
  assert (B:bound<=105).
  { assert (A:forallb (fun p=>snd p<=?105) late_times=true) by reflexivity.
    apply forallb_forall with (x:=(k,bound)) in A;auto. now apply Nat.leb_le. }
  unfold check_five in C;apply andb_true_iff in C as [start all].
  destruct (ClockLayers.covered_ok _ _ _ _ _ start) as (i&V&d&I&E&O&D).
  destruct (whole_answer_with_two_bits _ _ _ _ run hit) as (u&F&U&P&H).
  destruct (final_covered _ _ _ P all i V d 0 I E O D ltac:(lia)) as (j&W&z&J&G&OW&Z).
  pose proof (rows_ok _ _ all J) as L; unfold local in L;rewrite G in L.
  apply andb_true_iff in L as [S _];unfold ClockLayers.safe_goals in S.
  apply forallb_forall with (x:=(k,bound)) in S;auto. cbn [fst snd] in S.
  apply orb_true_iff in S as [S|S];[apply Nat.leb_le in S;lia|].
  apply negb_true_iff in S. assert (existsb (N.eqb (e k)) W=true).
  { apply existsb_exists;exists (e k);split;[eapply Permutation_in;eauto|apply N.eqb_refl]. } congruence.
Qed.
End Certificate.

Lemma common_rows k t : In (k,t) five_times -> k<=28 -> In (k,t) ClockWitness.table5.
Proof.
  assert (E:five_times=firstn 28 ClockWitness.table5 ++ [(29,89);(30,97);(31,105)]) by reflexivity.
  rewrite E,in_app_iff;intros [I|I] K.
  - rewrite <- (firstn_skipn 28 ClockWitness.table5);apply in_or_app;auto.
  - cbn [In] in I; destruct I as [I|[I|[I|[]]]];inversion I;lia.
Qed.
Theorem five_exact size row find : check_five size row find=true -> forall k t,
 In (k,t) five_times -> first_arrival 5 k t.
Proof.
  intros C k t I. destruct (le_lt_dec k 15) as [K|K].
  - apply ClockWitness.exact_five_through_fifteen;auto. apply common_rows;auto;lia.
  - split.
    + destruct (le_lt_dec k 28) as [J|J];[apply ClockWitness.attained_five,common_rows;auto|].
      assert (L:filter (fun kt=>28<?fst kt) five_times=[(29,89);(30,97);(31,105)]) by reflexivity.
      assert (F:In (k,t) (filter (fun kt=>28<?fst kt) five_times)) by (apply filter_In;split;auto;apply Nat.ltb_lt;auto).
      rewrite L in F;cbn [In] in F;destruct F as [E|[E|[E|[]]]];inversion E;subst;
        auto using FiveMixWitness.reached_29, FiveMixWitness.reached_30, FiveMixWitness.reached_31.
    + eapply five_lower;[exact C|]. unfold late_times;apply filter_In;split;auto;apply Nat.ltb_lt;auto.
Qed.
End PairReduction.
Print Assumptions PairReduction.whole_answer_with_two_bits.
Print Assumptions PairReduction.five_exact.

(* A table records the penny coordinates and one support list for each ghost.
   A remove is the reverse of a legal place at a whole penny. Join adds one
   fresh ghost. The order in which a board lists its pennies is immaterial. *)
Module TableReplay.
Definition ghosts := list (nat*list nat).
Definition named (G:ghosts) k := exists A, In (k,A) G.
Definition ridden (G:ghosts) p := exists k A, In (k,A) G /\ In p A.
Definition absent (P:list nat) G k := ~In k P /\ ~named G k.
Definition open_gate (P:list nat) G k :=
  k=1 \/ (1<k /\ In (k-1) P /\ ~ridden G (k-1)).
Definition can_place room P G k :=
  absent P G k /\ open_gate P G k /\ length P<room.
Inductive step room : list nat -> ghosts -> list nat -> ghosts -> Prop :=
| place P Q G k : can_place room P G k -> Permutation Q (k::P) -> step room P G Q G
| remove P Q G k : can_place room P G k -> ~ridden G k ->
    Permutation Q (k::P) -> step room Q G P G
| join P G k A : absent P G k -> open_gate P G k -> A<>[] -> incl A P ->
    ~In (k-1) A -> step room P G P ((k,A)::G).
Inductive path room P G : list nat -> ghosts -> Prop :=
| here : path room P G P G
| next Q H R J : path room P G Q H -> step room Q H R J -> path room P G R J.
Arguments here {room P G}.
Arguments next {room P G Q H R J}.
Lemma append room P G Q H R J : path room P G Q H -> path room Q H R J -> path room P G R J.
Proof. intros X Y;induction Y;eauto using next. Qed.

Definition keep (f:nat->bool) (G:ghosts) := filter (fun a=>f (fst a)) G.
Lemma fewer_named f G k : named (keep f G) k -> named G k.
Proof. intros [A I];exists A;apply filter_In in I;tauto. Qed.
Lemma fewer_ridden f G p : ridden (keep f G) p -> ridden G p.
Proof. intros [k [A [I X]]];exists k,A;apply filter_In in I;tauto. Qed.
Lemma stays_absent f P G k : absent P G k -> absent P (keep f G) k.
Proof. unfold absent;intros [X Y];split;auto;intro H;apply Y;eapply fewer_named;eassumption. Qed.
Lemma stays_open f P G k : open_gate P G k -> open_gate P (keep f G) k.
Proof. unfold open_gate; intros [->|[K [I X]]];[auto|right;repeat split;auto;intro H;apply X;eapply fewer_ridden;eassumption]. Qed.
Lemma stays_place f room P G k : can_place room P G k -> can_place room P (keep f G) k.
Proof. unfold can_place;intros [A [B C]];auto using stays_absent,stays_open. Qed.
Theorem omit_joins f room P G Q H : path room P G Q H ->
  path room P (keep f G) Q (keep f H).
Proof.
  intro run;induction run;[apply here|]. destruct H0 as [P' Q' G' k D B|P' Q' G' k D R B|P' G' k A X O NE I E].
  - eapply next;[exact IHrun|eapply place;eauto using stays_place].
  - eapply next;[exact IHrun|eapply remove;[eapply stays_place;exact D|intro H;apply R;eapply fewer_ridden;exact H|exact B]].
  - cbn [keep filter fst]. destruct (f k);auto.
    eapply next;[exact IHrun|apply join;auto using stays_absent,stays_open].
    + exact (stays_absent f _ _ _ X).
    + exact (stays_open f _ _ _ O).
Qed.

Definition labels G p := fold_right (fun a v=>if existsb (Nat.eqb p) (snd a)
  then N.lxor (e (fst a)) v else v) (e p) (G:ghosts).
Definition board P G := map (labels G) P.
Lemma mask_unit k j : N.ldiff (e j) (e k) = if j=?k then 0%N else e j.
Proof.
  destruct (Nat.eqb_spec j k) as [->|D];apply vext;intro i;tbs.
  - destruct (i=?k);reflexivity.
  - destruct (Nat.eqb_spec i j), (Nat.eqb_spec i k);subst;try congruence;reflexivity.
Qed.
Lemma omit_coordinate k G p : p<>k -> labels (keep (fun j=>negb(j=?k)) G) p =
  N.ldiff (labels G p) (e k).
Proof.
  intro D;induction G as [|[j A] G IH].
  - cbn [keep filter labels fold_right];rewrite mask_unit, (proj2 (Nat.eqb_neq _ _) D);reflexivity.
  - change (labels (if negb (j=?k) then (j,A)::keep (fun i=>negb(i=?k)) G
      else keep (fun i=>negb(i=?k)) G) p = N.ldiff (labels ((j,A)::G) p) (e k)).
    unfold labels in IH.
    destruct (Nat.eqb_spec j k) as [->|N];cbn [negb labels fold_right fst snd] in *;
    destruct (existsb (Nat.eqb p) A);rewrite ?ldiff_xor,?mask_unit,?Nat.eqb_refl,?N.lxor_0_l,?IH;
    try rewrite (proj2 (Nat.eqb_neq _ _) N);reflexivity.
Qed.
Theorem clear_ghost room P G k : path room [] [] P G -> ~In k P ->
  exists H, path room [] [] P H /\ board P H=map (fun v=>N.ldiff v (e k)) (board P G).
Proof.
  intros R X. exists (keep (fun i=>negb(i=?k)) G). split;[exact (omit_joins _ _ _ _ _ _ R)|].
  unfold board;rewrite map_map;apply map_ext_in;intros p I;apply omit_coordinate;intro E;subst;contradiction.
Qed.
Definition well_formed P G :=
  NoDup P /\ (forall p, In p P -> ~named G p) /\
  (forall c A, In (c,A) G -> incl A P).
Lemma step_keeps_table room P G Q H : step room P G Q H ->
  well_formed P G -> well_formed Q H.
Proof.
  intros S0 [distinct [apart supports]].
  destruct S0 as [P Q G k [[fresh ghost] [gate roomok]] perm|
    P Q G k [[fresh ghost] [gate roomok]] loose perm|P G k A [fresh ghost] gate NE I E].
  - assert (members:forall x,In x Q <-> In x (k::P)).
    { intro x;split;apply Permutation_in;auto using Permutation_sym. }
    split;[eapply Permutation_NoDup;[apply Permutation_sym;exact perm|constructor;auto]|].
    split.
    + intros p X;apply members in X;destruct X as [<-|X];auto.
    + intros c A old p X. apply members;right;eapply supports;eauto.
  - assert (members:forall x,In x (k::P) <-> In x Q).
    { intro x;split;apply Permutation_in;auto using Permutation_sym. }
    split.
    + apply (Permutation_NoDup perm) in distinct;inversion distinct;assumption.
    + split.
      * intros p X;apply apart,members;right;auto.
      * intros c A old p X;specialize (supports c A old p X).
        apply members in supports;destruct supports as [<-|I];auto.
        exfalso;apply loose;exists c,A;auto.
  - split;auto;split.
    + intros p X [B [EQ|old]];[inversion EQ;subst;contradiction|apply (apart p X);exists B;assumption].
    + intros c B [EQ|old];[inversion EQ;subst;assumption|eapply supports;eauto].
Qed.
Lemma reached_table room P G : path room [] [] P G -> well_formed P G.
Proof.
  intro R;induction R;[|eapply step_keeps_table;eassumption].
  split;[constructor|];split;intros;contradiction.
Qed.
Lemma tags G p j : ~named G j -> tb (labels G p) j=(j=?p).
Proof.
  induction G as [|[k A] G IH];intro N;[apply tb_e|].
  assert (K:j<>k) by (intro Q;apply N;subst;exists A;left;auto).
  assert (T:~named G j) by (intros [B X];apply N;exists B;right;auto).
  change (tb (if existsb (Nat.eqb p) A then N.lxor (e k) (labels G p) else labels G p) j=(j=?p)).
  destruct (existsb (Nat.eqb p) A);rewrite ?tb_xor,?tb_e,?(proj2 (Nat.eqb_neq _ _) K);
    apply IH;exact T.
Qed.

(** A penny place and its reverse use the same predecessor and the same room. *)
Inductive pennies room : list nat->Prop :=
| start : pennies room []
| put P Q k : pennies room P -> ~In k P -> (k=1 \/ (1<k /\ In (k-1) P)) ->
   length P<room -> Permutation Q (k::P) -> pennies room Q
| lift P Q k : pennies room Q -> (k=1 \/ (1<k /\ In (k-1) P)) ->
   Permutation Q (k::P) -> pennies room P.
Lemma read_pennies room P G Q H : path room P G Q H -> pennies room P -> pennies room Q.
Proof.
  intro R;induction R;intro X;auto;specialize (IHR X).
  destruct H0 as [P' Q' G' k [[fresh ghost] [open space]] perm|
    P' Q' G' k [[fresh ghost] [open space]] loose perm|P' G' k A X0 O N I E];auto.
  - eapply put;[exact IHR|exact fresh|unfold open_gate in open;tauto|exact space|exact perm].
  - eapply lift with (k:=k);[exact IHR|unfold open_gate in open;tauto|exact perm].
Qed.
Theorem leave_free_board room P G : path room [] [] P G ->
  pennies room P /\ forall k, span (board P G) (e k) -> In k P.
Proof.
  intro R. split;[eapply read_pennies;[exact R|constructor]|].
  destruct (reached_table _ _ _ R) as [D [A S0]]. intros k H.
  apply (TableCoordinates.every_whole_on_table_is_a_penny (labels G) P D);auto.
  intros p j I J;apply tags,A,J.
Qed.
Theorem any_ghost_leave room P G k : path room [] [] P G -> named G k ->
  exists H, path room [] [] P H /\ board P H=map (fun v=>N.ldiff v (e k)) (board P G).
Proof.
  intros R X. apply clear_ghost;auto. destruct (reached_table _ _ _ R) as [_ [A _]];firstorder.
Qed.
End TableReplay.
Print Assumptions TableReplay.omit_joins.
Print Assumptions TableReplay.clear_ghost.
Print Assumptions TableReplay.any_ghost_leave.
Print Assumptions TableReplay.leave_free_board.

(* To clear a mixed penny, take the first ghost it supported. Remove the
   suffix joins, rewind with that penny removed, and turn every subsequent
   support about the pivot. Projection of the rows proves the final span. *)
Module PivotPath.
Import TableReplay.
Definition drop k := filter (fun p=>negb(p=?k)).
Lemma in_drop k P p : In p (drop k P) <-> In p P /\ p<>k.
Proof. unfold drop;rewrite filter_In,negb_true_iff,Nat.eqb_neq;tauto. Qed.
Lemma named_in G H k : incl G H -> named G k -> named H k.
Proof. intros I [A X];exists A;auto. Qed.
Lemma ridden_in G H p : incl G H -> ridden G p -> ridden H p.
Proof. intros I [c [A [X Y]]];exists c,A;auto. Qed.
Lemma weak_place room P G H k : incl G H -> can_place room P H k -> can_place room P G k.
Proof. unfold can_place,absent,open_gate. intros I [[N X] [O C]].
 split;[split;auto;intro Y;apply X;eauto using named_in|]. split;auto.
 destruct O as [O|[O [J R]]];[auto|right;repeat split;auto;intro Y;apply R;eauto using ridden_in].
Qed.
Lemma drop_room k P : length (drop k P)<=length P.
Proof. induction P as [|p P IH];[reflexivity|]. cbn [drop filter];destruct (negb(p=?k));simpl in *;lia. Qed.
Lemma smaller_place room P G H k v : incl G H -> ridden H k -> can_place room P H v ->
  can_place room (drop k P) G v.
Proof.
 intros I K [[N X] [O C]]. split.
 - split;[rewrite in_drop;tauto|intro Y;apply X;eauto using named_in].
 - split;[|pose proof (drop_room k P);lia].
   destruct O as [->|[L [J U]]];[left;auto|right;split;auto;split].
   + apply in_drop;split;auto;intro E;rewrite E in U;contradiction.
   + intro Y;apply U;eauto using ridden_in.
Qed.
Lemma perm_drop k P Q : Permutation P Q -> Permutation (drop k P) (drop k Q).
Proof. induction 1;cbn [drop filter];auto using Permutation_refl.
 - destruct (negb (x=?k));auto using perm_skip.
 - destruct (negb(x=?k)),(negb(y=?k));auto using perm_swap,Permutation_refl.
 - etransitivity;eassumption.
Qed.
Lemma drop_put k v Q P : k<>v -> Permutation Q (v::P) -> Permutation (drop k Q) (v::drop k P).
Proof. intros D E;apply (perm_drop k) in E;cbn [drop filter] in E.
 rewrite (proj2 (Nat.eqb_neq v k) ltac:(congruence)) in E;exact E. Qed.
Lemma reduced_step room P H Q J G k : well_formed P H -> incl G H -> In k P -> ridden H k ->
 step room P H Q J -> path room P G Q G /\ path room (drop k Q) G (drop k P) G.
Proof.
 intros W I K R M. destruct M as [P Q H x F perm|P Q H x F loose perm|P H x B F O NE S0 U].
 - assert (D:k<>x) by (destruct F as [[N _] _];congruence).
   assert (clean:~ridden G x).
   { intros [c [A [A0 Y]]]. destruct W as [_ [_ S0]];destruct F as [[N _] _].
     apply N;eapply S0;[apply I;exact A0|exact Y]. }
   split;eapply next;try apply here.
   + eapply place;[eapply weak_place;eassumption|exact perm].
   + eapply remove;[eapply smaller_place;eassumption|exact clean|eapply drop_put;eassumption].
 - assert (D:k<>x) by congruence.
   split;eapply next;try apply here.
   + eapply remove;[eapply weak_place;eassumption|intro Y;apply loose;eapply ridden_in;eassumption|exact perm].
   + eapply place;[eapply smaller_place;eassumption|eapply drop_put;eassumption].
 - split;apply here.
Qed.
Lemma step_ghosts room P G Q H : step room P G Q H -> incl G H.
Proof. destruct 1;unfold incl;cbn;auto. Qed.
Lemma path_ghosts room P G Q H : path room P G Q H -> incl G H.
Proof. induction 1;[apply incl_refl|eapply incl_tran;[exact IHpath|eapply step_ghosts;eassumption]]. Qed.
Lemma path_well room P G Q H : path room P G Q H -> well_formed P G -> well_formed Q H.
Proof. induction 1;eauto using step_keeps_table. Qed.
Theorem rewind_around_penny room P G b A k Q H :
  well_formed P ((b,A)::G) -> In k A -> path room P ((b,A)::G) Q H ->
  path room P G Q G /\ path room (drop k Q) G (drop k P) G.
Proof.
 intros W K run. remember ((b,A)::G) as first eqn:E in run,W.
 induction run as [|Q H V J pre IH move];[split;apply here|]. subst first. destruct IH as [out back].
 pose proof (path_well _ _ _ _ _ pre W) as WQ.
 assert (I:incl ((b,A)::G) H) by (eapply path_ghosts;exact pre).
 assert (Old:incl G H) by (intros x X;apply I;right;auto).
 assert (New:In (b,A) H) by (apply I;left;auto).
 assert (KQ:In k Q) by (destruct WQ as [_ [_ sup]];exact (sup _ _ New _ K)).
 assert (RD:ridden H k) by (exists b,A;auto).
 destruct (reduced_step _ _ _ _ _ G k WQ Old KQ RD move) as [F B].
 split;eapply append;eassumption.
Qed.
Section Turn.
Variables k b:nat.
Variable A:list nat.
Definition turned P := b::drop k P.
Definition has p P := existsb (Nat.eqb p) P.
Lemma has_yes p P : has p P=true <-> In p P.
Proof. unfold has;rewrite existsb_exists;split;[intros [x [I E]];apply Nat.eqb_eq in E;congruence|intro I;exists p;auto using Nat.eqb_refl]. Qed.
Lemma has_no p P : has p P=false <-> ~In p P.
Proof. rewrite <-has_yes;destruct (has p P);intuition discriminate. Qed.
Definition minus X Y := filter (fun p=>negb(has p Y)) X.
Definition replace_support B := if has k B then b::(minus B A ++ minus A B) else B.
Fixpoint turned_ghosts (H:ghosts) : ghosts :=
 match H with []=>[] | (c,B)::rest=>if c=?b then turned_ghosts rest else
   (c,replace_support B)::turned_ghosts rest end.
Lemma minus_in X Y p : In p (minus X Y) <-> In p X /\ ~In p Y.
Proof. unfold minus;rewrite filter_In,negb_true_iff,has_no;tauto. Qed.
Lemma changed_in p B : In p (replace_support B) <->
  (has k B=true /\ (p=b \/ (In p B /\ ~In p A) \/ (In p A /\ ~In p B))) \/
  (has k B=false /\ In p B).
Proof. unfold replace_support;destruct (has k B);simpl;rewrite ?in_app_iff,?minus_in;intuition congruence. Qed.
Lemma turned_member p P : In p (turned P) <-> p=b \/ (In p P /\ p<>k).
Proof. unfold turned;cbn [In];rewrite in_drop;intuition congruence. Qed.
Lemma entries c B H : In (c,B) (turned_ghosts H) <->
  c<>b /\ exists X, In (c,X) H /\ B=replace_support X.
Proof. induction H as [|[j Y] H IH];cbn [turned_ghosts];[firstorder|].
 destruct (Nat.eqb_spec j b) as [->|D].
 - rewrite IH;cbn [In];split.
   + intros [N [X [X0 E]]];split;auto;exists X;tauto.
   + intros [N [X [[E|X0] EQ]]];[congruence|split;auto;exists X;auto].
 - cbn [In];rewrite IH;split.
   + intros [E|[N [X [X0 EQ]]]];[inversion E;subst;split;auto;exists Y;auto|split;auto;exists X;tauto].
   + intros [N [X [[E|X0] EQ]]];[inversion E;subst;auto|right;split;auto;exists X;auto].
Qed.
Lemma pivot_clean H v : In (b,A) H -> ~ridden H v -> v<>b ->
  ~ridden (turned_ghosts H) v.
Proof.
 intros BA clean D [j [B [J V]]]. apply entries in J as [_ [X [I ->]]].
 apply changed_in in V. assert (U:~In v A) by (intro Y;apply clean;exists b,A;auto).
 assert (N:~In v X) by (intro Y;apply clean;exists j,X;auto). tauto.
Qed.
Lemma enough_space P : NoDup P -> In k P -> length (turned P)=length P.
Proof.
 unfold turned;induction 1 as [|v P V D IH];intro X;[contradiction|].
 cbn [drop filter];destruct (Nat.eqb_spec v k) as [->|N].
 - assert (T:drop k P=P).
   { clear X IH D. induction P as [|x P IH];auto. cbn [drop filter];rewrite (proj2 (Nat.eqb_neq x k) ltac:(intro E;apply V;left;auto));cbn [negb];f_equal;apply IH;intro I;apply V;right;auto. }
   cbn [negb];rewrite T;reflexivity.
 - cbn [negb length];change (S (S (length (drop k P)))=S (length P)).
   f_equal;apply IH;destruct X;congruence.
Qed.
Lemma turned_absent P H v : absent P H v -> In (b,A) H -> absent (turned P) (turned_ghosts H) v.
Proof.
 intros [F N] BA. split.
 - rewrite turned_member;intros [->|[X D]];[apply N;exists A;auto|auto].
 - intros [B J];apply entries in J as [D [X [I E]]];apply N;exists X;auto.
Qed.
Lemma turned_gate P H v : In (b,A) H -> In k A -> ~In b P ->
  open_gate P H v -> open_gate (turned P) (turned_ghosts H) v.
Proof.
 intros BA KA B [O|[L [I V]]];[left;auto|right;split;auto;split].
 - apply turned_member;right;split;auto. intro E;apply V;exists b,A;rewrite E;auto.
 - apply pivot_clean;auto;congruence.
Qed.
Lemma turned_perm P Q v : v<>k -> Permutation Q (v::P) ->
 Permutation (turned Q) (v::turned P).
Proof. intros V T;unfold turned;transitivity (b::v::drop k P);[apply perm_skip;apply drop_put;[congruence|exact T]|apply perm_swap]. Qed.
Lemma changed_support P H v B : In (b,A) H -> In k A -> incl A P ->
  incl B P -> B<>[] -> ~In (v-1) B -> open_gate P H v -> ~In b P ->
  0<b -> (forall p,In p P -> 0<p) ->
  replace_support B<>[] /\ incl (replace_support B) (turned P) /\ ~In (v-1) (replace_support B).
Proof.
 intros BA KA AP BP NE NG gate bfree bpos pos.
 assert (guard_free: v-1<>b /\ ~In (v-1) A).
 { destruct gate as [->|[L [I X]]].
   - cbn;split;[lia|intro Z;specialize (pos 0 (AP _ Z));lia].
   - split;[congruence|intro Z;apply X;exists b,A;auto]. }
 destruct guard_free as [gb gA]. split.
 - unfold replace_support;destruct (has k B);congruence.
 - split.
   + intros p J;apply changed_in in J;apply turned_member.
     destruct J as [[K [->|[[I N]|[I N]]]]|[K I]];auto.
     * right;split;[auto|congruence].
     * right;split;[auto|intro E;subst;apply N,has_yes,K].
     * right;split;[auto|apply has_no in K;congruence].
   + rewrite changed_in;tauto.
Qed.
Definition positive_pennies (P:list nat) := forall p,In p P -> 0<p.
Lemma positive_step room P G Q H : step room P G Q H -> positive_pennies P -> positive_pennies Q.
Proof. destruct 1 as [P Q G v [[_ _] [gate space]] perm|P Q G v F clean perm|];unfold positive_pennies;intros pos p I;auto.
 - apply (Permutation_in _ perm) in I;destruct I as [<-|I];[destruct gate as [->|[L _]];lia|auto].
 - apply pos;apply (Permutation_in _ (Permutation_sym perm));right;auto.
Qed.
Lemma positive_path room P G Q H : path room P G Q H -> positive_pennies P -> positive_pennies Q.
Proof. induction 1;eauto using positive_step. Qed.
Lemma can_turn room P H v : In (b,A) H -> In k A -> well_formed P H -> can_place room P H v ->
 can_place room (turned P) (turned_ghosts H) v.
Proof. intros BA KA [nd [sep sup]] [F [O space]].
 assert (B:~In b P) by (intro I;apply (sep b I);exists A;auto).
 split;[apply turned_absent;auto|split;[apply turned_gate;auto|]].
 rewrite enough_space;auto;eapply sup;eassumption.
Qed.
Lemma turn_step room P H Q J : step room P H Q J -> well_formed P H -> positive_pennies P ->
 In (b,A) H -> In k A -> 0<b ->
 step room (turned P) (turned_ghosts H) (turned Q) (turned_ghosts J).
Proof.
 intros S0 W pos BA KA B;pose proof (step_keeps_table _ _ _ _ _ S0 W) as W'.
 destruct S0 as [P Q H v F perm|P Q H v F clean perm|P H v X absent0 gate NE I U].
 - assert (KP:In k P) by (destruct W as [_ [_ sup]];exact (sup _ _ BA _ KA)).
   eapply place;[eapply can_turn;eassumption|apply turned_perm;auto;destruct F as [[N _] _];congruence].
 - assert (K:ridden H k) by (exists b,A;auto).
   assert (V:v<>b).
   { intro E;subst. destruct F as [[_ N] _]. apply N;exists A;auto. }
   eapply remove;[eapply can_turn;eassumption|eapply pivot_clean;eassumption|apply turned_perm;auto;congruence].
 - assert (D:v<>b) by (intro E;subst;destruct absent0 as [_ N];apply N;exists A;auto).
   cbn [turned_ghosts];rewrite (proj2 (Nat.eqb_neq _ _) D).
   destruct W as [nd [sep sup]].
   assert (BP:~In b P) by (intro Y;apply (sep _ Y);exists A;auto).
   destruct (changed_support _ _ _ _ BA KA (sup _ _ BA) I NE U gate BP B pos) as [N [S0 X0]].
   eapply join;auto using turned_absent,turned_gate.
Qed.
Lemma turn_suffix room P G Q H : path room P G Q H -> well_formed P G -> positive_pennies P ->
 In (b,A) G -> In k A -> 0<b -> path room (turned P) (turned_ghosts G) (turned Q) (turned_ghosts H).
Proof. intro R;induction R as [|U V L J pre IH move];intros W pos I K B;[apply here|].
 eapply next;[apply IH;auto|apply turn_step;auto;eauto using path_well,positive_path].
 eapply (path_ghosts _ _ _ _ _ pre);exact I.
Qed.
Lemma untouched_base G : ~named G b -> ~ridden G k -> turned_ghosts G=G.
Proof. induction G as [|[c X] G IH];auto. intros N U.
 assert (D:c<>b) by (intro E;apply N;subst;exists X;left;auto).
 assert (K:~In k X) by (intro I;apply U;exists c,X;split;auto;left;auto).
 cbn [turned_ghosts];rewrite (proj2 (Nat.eqb_neq _ _) D). unfold replace_support;rewrite (proj2 (has_no _ _) K).
 rewrite IH;auto.
 - intros [Y I];apply N;exists Y;right;auto.
 - intros [j [Y [I Z]]];apply U;exists j,Y;split;auto;right;auto.
Qed.
Lemma remove_present P : NoDup P -> In k P -> Permutation P (k::drop k P).
Proof. induction 1 as [|p P N D IH];intro I;[contradiction|].
 cbn [drop filter];destruct (Nat.eqb_spec p k) as [->|E].
 - apply perm_skip. assert (T:drop k P=P).
   { clear I IH D. induction P as [|x P IH];auto. cbn [drop filter];rewrite (proj2 (Nat.eqb_neq x k) ltac:(intro E;apply N;left;auto));cbn [negb];f_equal;apply IH;intro Y;apply N;right;auto. }
   rewrite T;reflexivity.
 - cbn [negb]. transitivity (p::k::drop k P);[apply perm_skip,IH;destruct I;congruence|apply perm_swap].
Qed.
Lemma room_bound room P G Q H : path room P G Q H -> length P<=room -> length Q<=room.
Proof. induction 1 as [|P' H' Q' J' run IH move];intro space;auto.
 destruct move as [L L' J v [_ [_ size]] perm|L L' J v X clean0 perm|];auto;
 apply Permutation_length in perm;specialize (IH space);cbn [length] in perm;lia.
Qed.
Theorem exchange_reaches_turn room P G Q H :
 path room [] [] P G -> ~ridden G k -> absent P G b -> open_gate P G b ->
 A<>[] -> incl A P -> ~In (b-1) A -> In k A ->
 path room P ((b,A)::G) Q H -> open_gate Q H k ->
 path room [] [] (turned Q) (turned_ghosts H).
Proof.
 intros pre clear F O NE AP NG KA tail final_gate.
 assert (join0:step room P G P ((b,A)::G)) by (apply join;auto).
 pose proof (reached_table _ _ _ pre) as W.
 pose proof (step_keeps_table _ _ _ _ _ join0 W) as W0.
 pose proof (path_well _ _ _ _ _ tail W0) as WQ.
 pose proof (path_ghosts _ _ _ _ _ tail) as I.
 assert (BA:In (b,A) H) by (apply I;left;auto).
 assert (KQ:In k Q) by (destruct WQ as [_ [_ sup]];exact (sup _ _ BA _ KA)).
 pose proof (room_bound _ _ _ _ _ (append _ _ _ _ _ _ _ (next pre join0) tail) ltac:(simpl;lia)) as sizeQ.
 pose proof (room_bound _ _ _ _ _ pre ltac:(simpl;lia)) as sizeP.
 destruct (rewind_around_penny _ _ _ _ _ _ _ _ W0 KA tail) as [out back].
 assert (smallerQ:length (drop k Q)<room) by
  (pose proof (enough_space Q (proj1 WQ) KQ);unfold turned in H0;cbn [length] in H0;lia).
 assert (smallerP:length (drop k P)<room) by
  (pose proof (enough_space P (proj1 W) (AP _ KA));unfold turned in H0;cbn [length] in H0;lia).
 assert (cut:step room Q G (drop k Q) G).
 { eapply remove with (k:=k);[|exact clear|apply remove_present;auto;apply WQ].
   split;[split;[rewrite in_drop;tauto|idtac]|].
   - intro N;apply (proj1 (proj2 WQ) _ KQ);eapply named_in;[|exact N];intros x X;apply I;right;auto.
   - split;auto;destruct final_gate as [T|[L [J U]]];[left;auto|right;split;auto;split].
     + apply in_drop;split;auto;lia.
     + intro X;apply U;eapply ridden_in;[|exact X];intros z Z;apply I;right;auto. }
 assert (putb:step room (drop k P) G (turned P) G).
 { eapply place with (k:=b);[|reflexivity]. split;[destruct F as [X Y];split;[rewrite in_drop;tauto|auto]|].
   split;auto. destruct O as [T|[L [J U]]];[left;auto|right;split;auto;split;auto].
   apply in_drop;split;auto;congruence. }
 pose proof (next (append _ _ _ _ _ _ _ (next (append _ _ _ _ _ _ _ pre out) cut) back) putb) as start0.
 assert (pos:positive_pennies P) by (eapply positive_path;[exact pre|intros p X;contradiction]).
 assert (B:0<b) by (destruct O as [->|[L _]];lia).
 pose proof (turn_suffix _ _ _ _ _ tail W0 pos ltac:(left;auto) KA B) as finish.
 cbn [turned_ghosts] in finish;rewrite Nat.eqb_refl,untouched_base in finish;[|apply F|exact clear].
 eapply append;eassumption.
Qed.
Lemma first_rider room Q H :
 path room [] [] Q H -> ridden H k ->
 exists P G b0 A0, path room [] [] P G /\ ~ridden G k /\
 absent P G b0 /\ open_gate P G b0 /\ A0<>[] /\ incl A0 P /\
 ~In (b0-1) A0 /\ In k A0 /\ path room P ((b0,A0)::G) Q H.
Proof.
 intros run;induction run as [|P G Q H pre IH move];intro RD;[destruct RD as [c [X [[] _]]]|].
 destruct (existsb (fun ax=>has k (snd ax)) G) eqn:E.
 - apply existsb_exists in E as [[c X] [Y Z]];apply has_yes in Z.
   destruct (IH ltac:(exists c,X;auto)) as (P0&G0&b'&A'&r&rest).
   destruct rest as (cl&f&o&ne&inc&ng&kk&tail). exists P0,G0,b',A'.
   repeat (split;[assumption|]);eapply next;eassumption.
 - assert (free:~ridden G k).
   { intros [c [X [Y Z]]];assert (T:existsb (fun ax:nat*list nat=>has k (snd ax)) G=true).
     { apply existsb_exists;exists (c,X);split;auto;apply has_yes;auto. } congruence. }
   destruct move as [P Q G v C perm|P Q G v C U perm|P G v X F O NE I NG];try contradiction.
   destruct RD as [c [Y [[eq|J] K]]];[inversion eq;subst|exfalso;apply free;exists c,Y;auto].
   exists P,G,c,Y;repeat (split;[assumption|]);apply here.
Qed.
Lemma suffix_ghosts room P G Q H : path room P G Q H -> exists new, H=new++G.
Proof. induction 1 as [|U T V W prefix IH last];[exists [];auto|]. destruct IH as [new E]. destruct last as [P1 Q1 G1 v F order|P1 Q1 G1 v F U order|P1 G1 v X F O NE AP NG];subst;eauto.
 exists ((v,X)::new);reflexivity. Qed.
Lemma no_duplicate_names room P G Q H : path room P G Q H ->
 NoDup(map fst G) -> NoDup(map fst H).
Proof.
 induction 1 as [|U T V W prefix IH last];auto;intro N;apply IH in N. destruct last as [| |P0 G0 c0 B0 F0 O0 NE0 I0 Z0];auto.
 cbn [map fst];constructor;auto. intro I;apply in_map_iff in I as [[v B] [E J]].
 cbn [fst] in E;subst;destruct F0 as [_ F];apply F;exists B;auto.
Qed.
Lemma labels_cons c B G p : labels ((c,B)::G) p =
 if has p B then N.lxor (e c) (labels G p) else labels G p.
Proof. reflexivity. Qed.
Lemma labels_plain G p : ~ridden G p -> labels G p=e p.
Proof.
 induction G as [|[c B] G IH];auto;intro R;rewrite labels_cons.
 assert (K:~In p B) by (intro X;apply R;exists c,B;split;auto;left;auto).
 rewrite (proj2 (has_no _ _) K);apply IH. intros [v [Y [J I]]];apply R;exists v,Y;split;auto;right;auto.
Qed.
Lemma switched_bit B p : p<>b -> has p (replace_support B) =
 xorb (has p B) (has k B && has p A).
Proof.
 intro D;apply eq_true_iff_eq;rewrite has_yes,changed_in.
 destruct (has k B) eqn:K,(has p A) eqn:X,(has p B) eqn:Y;
 apply has_yes in X || apply has_no in X;apply has_yes in Y || apply has_no in Y;
 simpl;intuition discriminate.
Qed.
Lemma head_bit B : ~In b B -> has b (replace_support B)=has k B.
Proof. intro N;apply eq_true_iff_eq;rewrite has_yes,changed_in;intuition congruence. Qed.
Definition plus_if (flag:bool) (x y:N) := if flag then N.lxor x y else y.
Lemma switched_sums f g m x z y :
 plus_if (xorb g (f && m)) x (plus_if m z y) =
 plus_if m (plus_if f x z) (plus_if g x y).
Proof. destruct f,g,m;cbn [plus_if xorb andb];try reflexivity;xsolve. Qed.
Lemma clear_plus c f x : c<>k ->
 N.ldiff (plus_if f (e c) x) (e k) = plus_if f (e c) (N.ldiff x (e k)).
Proof. intro D;destruct f;auto;cbn [plus_if];rewrite ldiff_xor,mask_unit,(proj2 (Nat.eqb_neq _ _) D);reflexivity. Qed.
Lemma base_not_ridden P G : well_formed P G -> ~In b P -> ~ridden G b.
Proof. intros [_ [_ S0]] N [c [Y [I Z]]];apply N;eapply S0;eassumption. Qed.
Lemma rows_of_exchange new base :
 ~named base b -> ~ridden base k -> ~ridden base b -> k<>b -> In k A ->
 (forall c B,In (c,B) new -> c<>k /\ c<>b /\ ~In b B) ->
 let H:=new++(b,A)::base in
 labels (turned_ghosts H) b=N.ldiff (labels H k) (e k) /\
 (forall p,p<>k -> p<>b -> labels (turned_ghosts H) p =
 plus_if (has p A) (N.ldiff (labels H k) (e k)) (labels H p)).
Proof.
 intros NB RK RB D KA;induction new as [|[c B] new IH];intros valid;cbn [app].
 - cbn [turned_ghosts];rewrite Nat.eqb_refl,untouched_base by assumption.
   rewrite !labels_cons,(proj2 (has_yes _ _) KA),labels_plain by assumption.
   rewrite ldiff_xor,!mask_unit,?Nat.eqb_refl,(proj2 (Nat.eqb_neq b k) ltac:(congruence)). rewrite (labels_plain base k RK),mask_unit,Nat.eqb_refl,N.lxor_0_r.
   split;[reflexivity|intros p X Y;rewrite labels_cons;destruct (has p A);cbn [plus_if];auto].
   rewrite <-N.lxor_assoc,N.lxor_nilpotent,N.lxor_0_l;reflexivity.
 - destruct (valid c B ltac:(left;auto)) as [C [B0 R]].
   destruct (IH ltac:(intros x Z I;apply valid;right;auto)) as [pivot rows].
   cbn [turned_ghosts];rewrite (proj2 (Nat.eqb_neq _ _) B0);rewrite !labels_cons,head_bit by auto.
   split.
   + change (plus_if (has k B) (e c) (labels (turned_ghosts (new++(b,A)::base)) b)=
     N.ldiff (plus_if (has k B) (e c) (labels (new++(b,A)::base) k)) (e k)).
   rewrite clear_plus by auto;rewrite pivot;reflexivity.
   + intros p X Y.
   rewrite !labels_cons,switched_bit by auto. rewrite rows by auto.
   set (H:=new++(b,A)::base) in *.
   change (plus_if (xorb (has p B) (has k B && has p A)) (e c) (plus_if (has p A) (N.ldiff (labels H k) (e k)) (labels H p)) =
      plus_if (has p A) (N.ldiff (plus_if (has k B) (e c) (labels H k)) (e k)) (plus_if (has p B) (e c) (labels H p))).
   rewrite clear_plus by auto;apply switched_sums.
Qed.
Lemma pivot_column new G p :
 ~named G b -> p<>b -> (forall j B,In (j,B) new -> j<>b) ->
 tb (labels (new++(b,A)::G) p) b=has p A.
Proof.
 intros N D. induction new as [|[c X] new IH];cbn [app];intro J;rewrite labels_cons.
 - assert (T:tb (labels G p) b=false) by (rewrite tags by auto;apply Nat.eqb_neq;congruence).
   destruct (has p A);rewrite ?tb_xor,?tb_e,?Nat.eqb_refl,T;reflexivity.
 - assert (C:c<>b) by (eapply J;left;reflexivity).
   destruct (has p X);rewrite ?tb_xor,?tb_e,?(proj2 (Nat.eqb_neq b c) ltac:(congruence));cbn [xorb];
   apply IH;intros j B I;eapply J;right;exact I.
Qed.
Theorem exchange_board room P G Q H :
 path room [] [] P G -> ~ridden G k -> absent P G b -> open_gate P G b ->
 A<>[] -> incl A P -> ~In (b-1) A -> In k A ->
 path room P ((b,A)::G) Q H ->
 same (board (turned Q) (turned_ghosts H)) (map (fun v=>N.ldiff v (e k)) (board Q H)).
Proof.
 intros pre RK F O NE AP NG KA tail.
 pose proof (reached_table _ _ _ pre) as W.
 assert (J:step room P G P ((b,A)::G)) by (apply join;auto).
 pose proof (append _ _ _ _ _ _ _ (next pre J) tail) as all.
 destruct (suffix_ghosts _ _ _ _ _ tail) as [new ->].
 set (H:=new++(b,A)::G) in *.
 destruct (reached_table _ _ _ all) as [D [apart sup]].
 assert (BA:In (b,A) H) by (unfold H;apply in_or_app;right;left;auto).
 assert (K:In k Q) by (exact (sup _ _ BA _ KA)).
 assert (BQ:~In b Q) by (intro I;apply (apart _ I);exists A;auto).
 assert (uniq:NoDup(map fst H)) by (eapply no_duplicate_names;[exact all|constructor]).
 assert (valid:forall j X,In (j,X) new -> j<>k /\ j<>b /\ ~In b X).
 { intros j X I. assert (Y:In (j,X) H) by (apply in_or_app;auto).
   split;[intro T;subst;apply (apart _ K);exists X;auto|]. split.
   - unfold H in uniq;rewrite map_app in uniq;cbn [map fst] in uniq.
     pose proof (NoDup_remove_2 _ _ _ uniq) as miss. intro E;subst.
     apply miss,in_or_app;left;apply in_map_iff;exists (b,X);auto.
   - intro Z;apply BQ;eapply sup;eassumption. }
 destruct (rows_of_exchange new G (proj2 F) RK (base_not_ridden _ _ W (proj1 F))
   ltac:(congruence) KA valid) as [pivot rows]. fold H in pivot,rows.
 assert (col:forall p,p<>b -> tb (labels H p) b=has p A).
 { intros p N;unfold H;apply pivot_column;[apply F|auto|intros j X I;apply (proj1 (proj2 (valid _ _ I)))]. }
 assert (T:forall p, In p Q -> labels (turned_ghosts H) (TurnCoordinates.rename k b p) =
   TurnCoordinates.turned (labels H) k b p).
 { intros p I;unfold TurnCoordinates.rename,TurnCoordinates.turned,TurnCoordinates.pivot,TurnCoordinates.clear_k.
   destruct (Nat.eqb_spec p k) as [->|E];auto. rewrite rows,col by congruence.
   unfold plus_if;destruct (has p A);auto using N.lxor_comm. }
 assert (samekeys:forall x, In x (turned Q) <-> In x (map (TurnCoordinates.rename k b) Q)).
 { intro x;rewrite turned_member,in_map_iff;split.
   - intros [->|[I N]];[exists k|exists x];unfold TurnCoordinates.rename;
     rewrite ?Nat.eqb_refl,?(proj2 (Nat.eqb_neq _ _) N);auto.
   - intros [p [<- I]];unfold TurnCoordinates.rename;destruct (Nat.eqb_spec p k);auto. }
 assert (S0:same (board (turned Q) (turned_ghosts H)) (map (TurnCoordinates.turned (labels H) k b) Q)).
 { intro v;split;apply span_incl;intros y Y;apply span_in,in_map_iff;apply in_map_iff in Y as [p [<- I]].
   - apply samekeys,in_map_iff in I as [q [<- V]];exists q;split;auto;symmetry;apply T;auto.
   - exists (TurnCoordinates.rename k b p);split;[apply T;auto|apply samekeys,in_map;auto]. }
 unfold board at 2;rewrite map_map. intros v;rewrite (S0 v).
 apply TurnCoordinates.turn_preserves_cleared_span;auto. intros p j I Z;apply tags,apart,Z.
Qed.
End Turn.
Lemma supported_bit room P G p c A :
 path room [] [] P G -> In p P -> In (c,A) G -> tb (labels G p) c=has p A.
Proof.
 intros R I J. apply in_split in J as [pre [post ->]].
 pose proof (no_duplicate_names _ _ _ _ _ R (NoDup_nil _)) as D.
 rewrite map_app in D;cbn [map fst] in D;apply NoDup_remove_2 in D.
 apply pivot_column.
 - intros [B E];apply D,in_or_app;right;apply in_map_iff;exists (c,B);auto.
 - intro E;subst;destruct (reached_table _ _ _ R) as [_ [F _]];apply (F _ I).
   exists A;apply in_or_app;right;left;auto.
 - intros j B X E;subst;apply D,in_or_app;left;apply in_map_iff;exists (c,B);auto.
Qed.
Lemma whole_penny room P G j : path room [] [] P G -> span (board P G) (e j) ->
 In j P /\ ~ridden G j.
Proof.
 intros R H. destruct (leave_free_board _ _ _ R) as [_ all]. pose proof (all _ H) as J.
 destruct (reached_table _ _ _ R) as [D [sep sup]].
 assert (T:forall p q, In p P -> In q P -> tb (labels G p) q=(q=?p)) by (intros;apply tags,sep;auto).
 assert (L:labels G j=e j).
 { eapply TableCoordinates.projection_one_to_one;[exact D|exact T|apply span_in,in_map,J|exact H|].
   intros p I;rewrite T,tb_e;auto. }
 split;auto. intros [c [A [E I]]]. pose proof (supported_bit _ _ _ _ _ _ R J E) as X.
 rewrite L,tb_e,(proj2 (has_yes _ _) I) in X. apply Nat.eqb_eq in X;subst.
 apply (sep _ J);exists A;auto.
Qed.
Lemma legal_gate room P G k : path room [] [] P G -> 1<=k ->
 (2<=k -> span (board P G) (e (k-1))) -> open_gate P G k.
Proof. intros R K F;destruct (Nat.eq_dec k 1);[left;auto|right;split;[lia|]].
 apply (whole_penny room);auto;apply F;lia.
Qed.
Lemma clear_clean room P G k : path room [] [] P G -> In k P -> ~ridden G k ->
 open_gate P G k -> path room [] [] (drop k P) G /\
 same (board (drop k P) G) (map (clr k) (board P G)).
Proof.
 intros R K U O. destruct (reached_table _ _ _ R) as [D [sep sup]].
 pose proof (remove_present _ _ D K) as perm.
 split.
 - eapply next;[exact R|eapply remove with (k:=k);[|exact U|exact perm]].
   split;[split;[rewrite in_drop;tauto|apply sep;auto]|]. split.
   + destruct O as [O|[L [J N]]];[left;auto|right;split;auto;split;auto;apply in_drop;split;auto;lia].
   + pose proof (room_bound _ _ _ _ _ R ltac:(simpl;lia)) as space.
     apply Permutation_length in perm;cbn [length] in perm;lia.
 - assert (other:forall p,In p P -> p<>k -> clr k (labels G p)=labels G p).
   { intros p I N;apply vext;intro j;rewrite tb_clr.
     destruct (Nat.eqb_spec j k) as [->|Y];[rewrite tags by (apply sep;auto);
       rewrite (proj2 (Nat.eqb_neq k p) ltac:(congruence));auto|apply andb_true_r]. }
   unfold board;rewrite map_map;intro v;split;apply span_incl;intros x I;apply in_map_iff in I as [p [<- I]].
   + apply in_drop in I as [I N];apply span_in,in_map_iff;exists p;auto.
   + destruct (Nat.eq_dec p k) as [->|N].
     * rewrite labels_plain by auto;unfold clr;rewrite mask_unit,Nat.eqb_refl;apply span_0.
     * rewrite other by auto;apply span_in,in_map,in_drop;auto.
Qed.
Theorem eliminate_leave room P G k : path room [] [] P G -> open_gate P G k ->
 exists Q H, path room [] [] Q H /\ same (board Q H) (map (clr k) (board P G)).
Proof.
 intros R O. destruct (in_dec Nat.eq_dec k P) as [K|N].
 - destruct (existsb (fun ax=>has k (snd ax)) G) eqn:E.
   + apply existsb_exists in E as [[c A] [I Y]];apply has_yes in Y.
     destruct (first_rider k _ _ _ R ltac:(exists c,A;auto)) as (L&J&b&B&pre&rk&f&o&ne&i&gd&kb&tail).
     exists (turned k b P),(turned_ghosts k b B G);split.
     * eapply exchange_reaches_turn;eassumption.
     * eapply exchange_board;eassumption.
   + assert (F:~ridden G k).
     { intros [c [B [X I]]];assert (T:existsb (fun ax:nat*list nat=>has k (snd ax)) G=true).
       { apply existsb_exists;exists (c,B);split;auto;apply has_yes;auto. } congruence. }
     exists (drop k P),G;eapply clear_clean;eassumption.
 - destruct (clear_ghost _ _ _ _ R N) as [H [T E]];exists P,H;split;auto;rewrite E;intro v;reflexivity.
Qed.
Print Assumptions eliminate_leave.
End PivotPath.

(* A physical query factors through the board with its queried bit cleared.
   Reconstruct the outgoing table by lifting its rows back to the new span. *)
Module QueryTables.
Import TableReplay PivotPath.
Lemma touches_named room P G k : path room [] [] P G -> named G k -> touch (board P G) k.
Proof.
 intro R;intros [A I].
 assert (nonempty:forall J H Q L, path room J H Q L ->
   (forall c B, In (c,B) H -> B<>[]) -> forall c B,In (c,B) L -> B<>[]).
 { intros J H Q L run;induction run as [|U V T W pre IH mov];auto;intro N;specialize (IH N).
   destruct mov;auto;intros c B [E|E];[inversion E;subst;auto|eauto]. }
 destruct A as [|p A];[exfalso;apply (nonempty _ _ _ _ R ltac:(intros c B Z;contradiction) _ _ I);auto|].
 destruct (reached_table _ _ _ R) as [_ [_ sup]]. assert (Pp:In p P) by (apply (sup _ _ I);left;auto).
 exists (labels G p);split;[apply span_in,in_map;auto|].
 rewrite (supported_bit _ _ _ _ _ _ R Pp I);apply has_yes;left;auto.
Qed.
Lemma cleared_absent room P G k Y : path room [] [] P G ->
 same (board P G) (map (clr k) Y) -> absent P G k.
Proof.
 intros R E. assert (off:~touch (board P G) k).
 { intros [v [V B]];apply E in V;apply span_map in V as [x [J ->]];[|apply linear_clr].
   rewrite tb_clr,Nat.eqb_refl,andb_false_r in B;discriminate. }
 split.
 - intro I;apply off;exists (labels G k);split;[apply span_in,in_map;auto|].
   destruct (reached_table _ _ _ R) as [_ [sep _]];rewrite tags by (apply sep;auto);apply Nat.eqb_refl.
 - intro N;apply off;eapply touches_named;eassumption.
Qed.
Lemma inverse_clear k x : x=clr k x \/ x=N.lxor (clr k x) (e k).
Proof. destruct (tb x k) eqn:E;[right;rewrite clr_as_xor,xor_cancel by auto|left;rewrite clr_keep by auto];auto. Qed.
Lemma clear_toggle k x : clr k (N.lxor x (e k))=clr k x.
Proof. rewrite clr_xor,clr_e_same,N.lxor_0_r;auto. Qed.
Lemma same_clear k X Y : same (ins (e k) X) (ins (e k) Y) ->
 same (map (clr k) X) (map (clr k) Y).
Proof.
 intro both. assert (one:forall A B,same (ins (e k) A) (ins (e k) B) ->
   sub (map (clr k) A) (map (clr k) B)).
 { intros A B H v V;apply span_map in V as [x [I ->]];[|apply linear_clr].
   assert (span (ins (e k) B) x) by (apply H,span_ins;auto).
   apply span_map;[apply linear_clr|]. apply span_ins in H0 as [T|T];[exists x;auto|].
   exists (N.lxor x (e k));rewrite clear_toggle;auto. }
 intro v;split;apply one;auto;intro u;symmetry;auto.
Qed.
Lemma rank_table row P : NoDup P -> (forall p j,In p P -> In j P -> tb (row p) j=(j=?p)) ->
 length (canon (map row P))=length P.
Proof.
 induction 1 as [|p P N D IH];intro T;[auto|].
 cbn [map canon fold_right length]. change (length (ins (row p) (canon (map row P)))=S (length P)).
 rewrite length_ins_out;[f_equal;apply IH;intros;apply T;right;auto|apply canonical_canon|].
 intro I;apply (proj1 (span_canon _ _)) in I.
 assert (Z:tb (row p) p=false).
 { eapply span_bit_false;[|exact I]. intros y Y;apply in_map_iff in Y as [q [<- J]].
   rewrite T by (simpl;auto);apply Nat.eqb_neq;congruence. }
 rewrite T,Nat.eqb_refl in Z by (left;auto);discriminate.
Qed.
Lemma insert_room room P G k Y : path room [] [] P G -> same (board P G) (map (clr k) Y) ->
 canonical Y -> length Y<=room -> span Y (e k) -> length P<room.
Proof.
 intros R S0 canonY size EK. destruct (reached_table _ _ _ R) as [D [sep sup]].
 assert (r:length (canon (board P G))=length P) by (apply rank_table;auto;intros;apply tags,sep;auto).
 assert (out:~span (canon (board P G)) (e k)).
 { intro T;apply (proj1 (span_canon _ _)),S0 in T;apply span_map in T as [x [V E]];[|apply linear_clr].
   assert (tb (e k) k=false) by (rewrite E,tb_clr,Nat.eqb_refl,andb_false_r;auto).
   rewrite tb_e,Nat.eqb_refl in H;discriminate. }
 assert (sub0:sub (board P G) Y).
 { intros v V;apply S0 in V;apply span_map in V as [x [I ->]];[|apply linear_clr].
   destruct (tb x k) eqn:B;[rewrite clr_as_xor by auto;apply span_xor;auto|rewrite clr_keep by auto;auto]. }
 assert (bound:length (ins (e k) (canon (board P G)))<=length Y).
 { apply sub_length;auto using canonical_ins,canonical_canon.
   intros v V;apply span_ins in V as [I|I];apply (proj1 (span_canon _ _)),sub0 in I;auto.
   rewrite <- (xor_cancel v (e k));auto using span_xor. }
 rewrite length_ins_out,r in bound by auto using canonical_canon;lia.
Qed.
Lemma clear_image k v : clr k (clr k v)=clr k v.
Proof. apply clr_keep;rewrite tb_clr,Nat.eqb_refl,andb_false_r;reflexivity. Qed.
Lemma shared_guard room P G k Y : path room [] [] P G ->
 same (board P G) (map (clr k) Y) -> 1<=k -> (2<=k -> span Y (e (k-1))) -> open_gate P G k.
Proof. intros R E K W;apply (legal_gate room);auto;intro B;apply E,span_map;[apply linear_clr|].
 exists (e (k-1));split;auto;rewrite clr_e_other by lia;auto.
Qed.
Lemma read_in_cleared P G k Y : same (board P G) (map (clr k) Y) -> forall p,In p P ->
 exists y,span Y y /\ labels G p=clr k y.
Proof. intros E p I;apply (span_map (clr k) Y _ (linear_clr k)),E,span_in,in_map;auto. Qed.
Definition member X v := if span_dec (canon X) v (canonical_canon _) then true else false.
Lemma member_yes X v : member X v=true <-> span X v.
Proof. unfold member;destruct span_dec as [I|I];rewrite <-span_canon;intuition discriminate. Qed.
Lemma member_no X v : member X v=false <-> ~span X v.
Proof. rewrite <-member_yes;destruct (member X v);intuition discriminate. Qed.
Definition lifted X k v := if member X v then v else N.lxor (e k) v.
Lemma lift_rows P G k Y : same (board P G) (map (clr k) Y) ->
 forall p,In p P -> span Y (lifted Y k (labels G p)) /\ clr k (lifted Y k (labels G p))=labels G p.
Proof.
 intros E p I;destruct (read_in_cleared _ _ _ _ E p I) as [y [V C]].
 unfold lifted;destruct (member Y (labels G p)) eqn:M.
 - apply member_yes in M;rewrite C;split;auto using clear_image;congruence.
 - apply member_no in M;destruct (inverse_clear k y) as [F|F];[rewrite <-C in F;congruence|].
   rewrite <-C in F;rewrite N.lxor_comm;split;[congruence|rewrite clear_toggle,C;apply clear_image].
Qed.
Lemma no_kernel k X Y : sub X Y -> ~span Y (e k) -> sub (map (clr k) Y) (map (clr k) X) -> same X Y.
Proof.
 intros sub0 N proj;intro w;split;[apply sub0|intro V].
 assert (H:span (map (clr k) X) (clr k w)) by
   (apply proj,span_map;[apply linear_clr|exists w;auto]).
 apply span_map in H as [z [Z E]];[|apply linear_clr]. assert (ZY:=sub0 _ Z).
 destruct (inverse_clear k w) as [W|W],(inverse_clear k z) as [F|F];try (assert (w=z) by congruence;congruence).
 all:exfalso;apply N;assert (sum:span Y (N.lxor w z)) by auto using span_xor.
 - assert (E0:z=N.lxor w (e k)) by (rewrite F;f_equal;congruence).
   rewrite E0,<-N.lxor_assoc,N.lxor_nilpotent,N.lxor_0_l in sum;exact sum.
 - assert (E0:w=N.lxor z (e k)) by (rewrite W;f_equal;congruence).
   rewrite N.lxor_comm,E0,<-N.lxor_assoc,N.lxor_nilpotent,N.lxor_0_l in sum;exact sum.
Qed.
Lemma restore room P G k Y : canonical Y -> length Y<=room ->
 path room [] [] P G -> same (board P G) (map (clr k) Y) ->
 1<=k -> (2<=k -> span Y (e (k-1))) ->
 exists Q H,path room [] [] Q H /\ same (board Q H) Y.
Proof.
 intros CY size R E K guard. pose proof (cleared_absent _ _ _ _ _ R E) as F.
 pose proof (shared_guard _ _ _ _ _ R E K guard) as O.
 destruct (span_dec Y (e k) CY) as [EK|no].
 - exists (k::P),G;split.
   + eapply next;[exact R|eapply place with (k:=k);[split;[exact F|split;[exact O|eapply insert_room;eassumption]]|reflexivity]].
   + assert (clean:~ridden G k).
     { intros [c [A [I X]]];destruct (reached_table _ _ _ R) as [_ [_ sup]];apply (proj1 F);eapply sup;eassumption. }
     change (same (labels G k::board P G) Y);rewrite labels_plain by auto.
     assert (sub0:sub (board P G) Y).
     { intros v V;apply E in V;apply span_map in V as [x [I ->]];[|apply linear_clr].
       destruct (tb x k) eqn:B;[rewrite clr_as_xor by auto;apply span_xor;auto|rewrite clr_keep by auto;auto]. }
     intro v;split.
     * apply span_incl;intros x [<-|X];auto;apply sub0,span_in;auto.
     * intro V;assert (C:span (board P G) (clr k v)) by (apply E,span_map;[apply linear_clr|exists v;auto]).
       apply span_cons;destruct (tb v k) eqn:B;
       [right;rewrite <-clr_as_xor by auto|left;rewrite clr_keep in C by auto];auto.
 - set (rs:=map (fun p=>lifted Y k (labels G p)) P).
   assert (S0:same rs Y).
   { apply (no_kernel k);auto.
     - intros v;apply span_incl;intros x X;apply in_map_iff in X as [p [<- I]];apply (proj1 (lift_rows _ _ _ _ E p I)).
     - assert (M:map (clr k) rs=board P G).
       { unfold rs,board;rewrite map_map;apply map_ext_in;intros p I;apply (proj2 (lift_rows _ _ _ _ E p I)). }
       rewrite M;intro v;apply E. }
   set (B:=filter (fun p=>negb(member Y (labels G p))) P).
   assert (supp:forall p,In p P -> has p B=negb(member Y (labels G p))).
   { intros p I;apply eq_true_iff_eq;rewrite has_yes;unfold B;rewrite filter_In;tauto. }
   destruct B as [|q bs] eqn:Bform.
   + exists P,G;split;auto. assert (same_rows:board P G=rs).
     { unfold rs,board;apply map_ext_in;intros p I;specialize (supp p I).
       change (false=negb(member Y (labels G p))) in supp;unfold lifted.
       destruct (member Y (labels G p));simpl in supp;congruence. }
     rewrite same_rows;exact S0.
   + assert (inside:incl (q::bs) P).
     { intros x X;rewrite <-Bform in X;apply filter_In in X;tauto. }
     assert (safe:~In (k-1) (q::bs)).
     { intro X;assert (I:=inside _ X);apply (proj2 (has_yes _ _)) in X;rewrite supp in X by auto.
       apply negb_true_iff,member_no in X.
       destruct O as [->|[L [J U]]].
       - pose proof (positive_path _ _ _ _ _ R ltac:(intros p Z;contradiction) 0 I);lia.
       - rewrite labels_plain in X by auto;apply X,guard;lia. }
     exists P,((k,q::bs)::G);split.
     * eapply next;[exact R|apply join;auto;discriminate].
     * assert (M:board P ((k,q::bs)::G)=rs).
       { unfold board,rs;apply map_ext_in;intros p I;rewrite labels_cons,supp by auto.
         unfold lifted;destruct (member Y (labels G p));reflexivity. }
       rewrite M;exact S0.
Qed.
Definition represented room X := exists P G,path room [] [] P G /\ same (board P G) X.
Lemma next_query room X Y k : represented room X -> query_at k X Y -> canonical Y ->
 length Y<=room -> represented room Y.
Proof.
 intros [P [G [pre S0]]] [K [aug guards]] CY roomY.
 assert (O:open_gate P G k) by
 (apply (legal_gate room);auto;intro L;apply S0,(proj1 (guards L))).
 destruct (eliminate_leave _ _ _ _ pre O) as [P' [G' [replay clear]]].
 apply (restore _ _ _ k _ CY roomY replay);auto;[|intro L;apply (proj2 (guards L))].
 intro v;rewrite (clear v),<-(same_clear _ _ _ aug v);rewrite !span_map by apply linear_clr.
 split;intros [x [I V]];exists x;split;auto;apply S0;auto.
Qed.
Theorem mixing_boards_have_pennies s m X : play s m X -> m=0 ->
 exists P G,path (S(S s)) [] [] P G /\ same (board P G) X /\ pennies (S(S s)) P /\
 (forall k,span X (e k) -> In k P).
Proof.
 intros run;assert (rep:m=0 -> represented (S(S s)) X).
 { induction run;intro zero.
   - exists [],[];split;[apply here|intro v;reflexivity].
   - eapply next_query;eauto.
   - discriminate. }
 intro zero;destruct (rep zero) as [P [G [R E]]];destruct (leave_free_board _ _ _ R) as [P0 all].
 exists P,G;repeat (split;[assumption|]);intros k I;apply all,E;auto.
Qed.
Print Assumptions mixing_boards_have_pennies.
Lemma query_tick A r B k : 1<=k -> (2<=k -> In (e(k-1)) (A++B)) ->
 query_at k (canon (A++r::B)) (canon (A++N.lxor r (e k)::B)).
Proof. intros K G;split;auto;split;[rewrite !canon_mid;apply same_query|].
 intro L;specialize (G L);unfold whole;rewrite !span_canon;split;apply span_in;
 rewrite in_app_iff in *;cbn [In];tauto.
Qed.
Theorem tables_for_machine_runs n m R : run n m R -> m=0 -> represented n (canon R).
Proof.
 intro run0;assert (size:length R=n).
 { induction run0;[apply repeat_length|destruct H;rewrite length_mid with (r:=r);auto]. }
 revert size;induction run0 as [|m w a z pre IH move];intros size zero.
 - rewrite canon_zeros;exists [],[];split;[apply here|intro v;reflexivity].
 - assert (before:length a=n) by (destruct move;rewrite !app_length in *;simpl in *;lia).
   specialize (IH before ltac:(lia)).
   destruct move as [A r B|A r B k K G|A r B y Y|A r B];try lia.
   + eapply next_query;[exact IH|apply query_tick;intros;lia|apply canonical_canon|].
     rewrite <-size;apply length_canon.
   + eapply next_query;[exact IH|apply query_tick;auto;lia|apply canonical_canon|].
     rewrite <-size;apply length_canon.
   + rewrite !canon_mid in *. assert (E:ins (N.lxor r y) (canon (A++B))=ins r (canon (A++B))).
     { apply ins_cong;[apply canonical_canon|].
       replace (N.lxor (N.lxor r y) r) with y by xs;apply span_canon,span_in;auto. }
     rewrite E;auto.
Qed.
Theorem machine_board_reconstruction n R : run n 0 R -> exists P G,
 path n [] [] P G /\ pennies n P /\ same (board P G) R /\ length P=length (canon R) /\
 (forall k,span R (e k) -> In k P) /\
 (forall x y,span R x -> span R y -> (forall p,In p P -> tb x p=tb y p) -> x=y).
Proof.
 intro r;destruct (tables_for_machine_runs n 0 R r eq_refl) as [P [G [run0 eq]]].
 assert (E:same (board P G) R) by (intro v;rewrite (eq v),span_canon;reflexivity).
 destruct (reached_table _ _ _ run0) as [D [sep sup]].
 assert (T:forall p j,In p P -> In j P -> tb (labels G p) j=(j=?p)) by (intros;apply tags,sep;auto).
 assert (basis:canon (board P G)=canon R) by
   (apply sp_ext;auto using canonical_canon;intro v;rewrite !span_canon;apply E).
 exists P,G;split;auto;split;[apply (proj1 (leave_free_board _ _ _ run0))|];split;auto;split.
 - rewrite <-basis;symmetry;apply rank_table;auto.
 - split.
   + intros k I;apply (proj2 (leave_free_board _ _ _ run0)),E,I.
   + intros x y X Y readings;eapply TableCoordinates.projection_one_to_one;
      [exact D|exact T|apply E,X|apply E,Y|exact readings].
Qed.
Print Assumptions machine_board_reconstruction.
End QueryTables.
