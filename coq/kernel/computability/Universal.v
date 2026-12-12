(** Universal: one fixed finite Turing machine that runs every finite
    Turing machine table, and one fixed Thiele machine that does the same.

    [UTM] is the interpreter [U] of UInterp.v compiled by WTuring.v into a
    finite table.  Given a table [M] and an input [w], written onto its
    tape as [win UK (uinit M w)], it halts exactly when [M] halts on [w],
    and the tape it halts with reads back, through [uread], as the tape
    [M] halts with.

    The universal Thiele machine is [UTM] carried with a bit that its first
    tick puts up, every tick charged 1 ([tick_lift] of TuringComplete.v).
    It is one machine, fixed once; the table it runs is part of its input.

    Results (closed):
      U_regs                      [U] uses registers below [UK].
      universal_turing_machine    [UTM] halts on the coded pair exactly when
                                  [M] halts on [w], with [M]'s tape read
                                  back from its own.
      thiele_computes_map         a Thiele machine that computes a relation
                                  computes any relation read through fixed
                                  input and output maps.
      universal_thiele_machine    the tick lift of [UTM] computes, from the
                                  pair [(M, w)], exactly the tape [M] halts
                                  with on [w], for every finite table [M]. *)

From Coq Require Import List Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele ProperSubsumption ShadowTuring TuringComplete
  WLang WLib WTuring UInterp.
Import ProperSubsumption.

Lemma U_regs : wvars UK U.
Proof. unfold UK. cbv. repeat split; lia. Qed.

(** The universal Turing machine, as a finite table. *)
Definition UTM : ftm := wtm U UK.

(** Its input for the table [M] and the input [w]. *)
Definition uinput (M : ftm) (w : list Symbol) : list Symbol := win UK (uinit M w).

(** The tape of [M], read back from the tape [UTM] halts with. *)
Definition uread (t : Tape) : Tape :=
  {| tape_left := ldec (tread rL t); tape_head := tread rH t; tape_right := ldec (tread rR t) |}.

Theorem universal_turing_machine : forall (M : ftm) (w : list Symbol) (t : Tape),
  tm_computes (ftm_delta M) w t <->
  exists t', tm_computes (ftm_delta UTM) (uinput M w) t' /\ uread t' = t.
Proof.
  intros M w t. destruct (U_correct M w) as [Hfwd Hbwd].
  assert (HK : 0 < UK) by (unfold UK; lia).
  destruct (w_to_turing U UK HK U_regs (uinit M w)) as [Hc1 Hc2].
  assert (Hread : forall t' v, (forall x, x < UK -> tread x t' = v x) -> uread t' = utape v).
  { intros t' v Hx. unfold uread, utape. rewrite !Hx by (unfold UK; lia). reflexivity. }
  split.
  - intro Ht. destruct (Hfwd t Ht) as [v [Hx Hv]].
    destruct (Hc1 v Hx) as [t' [Ht' Hr]]. exists t'. split; [exact Ht' |].
    rewrite (Hread t' v Hr). exact Hv.
  - intros [t' [Ht' Hu]]. destruct (Hc2 t' Ht') as [v [Hx Hr]].
    rewrite <- Hu, (Hread t' v Hr). apply Hbwd. exact Hx.
Qed.

(** * Reading a Thiele machine's answers through fixed maps *)

Lemma thiele_computes_map :
  forall (A : Type) (P : BPre A) (X : AxSys A P) (starts : ax_state A P X -> Prop)
         (I O I' O' : Type) (tick : ax_instr A P X) (input : I -> ax_state A P X)
         (stopped : ax_state A P X -> Prop) (output : ax_state A P X -> O)
         (f : I -> O -> Prop) (g : I' -> I) (h : O -> O') (f' : I' -> O' -> Prop),
  thiele_computes A P X starts I O tick input stopped output f ->
  (forall x o', f' x o' <-> exists o, f (g x) o /\ h o = o') ->
  thiele_computes A P X starts I' O' tick (fun x => input (g x)) stopped (fun s => h (output s)) f'.
Proof.
  intros A P X starts I O I' O' tick input stopped output f g h f' [Ht [Hs Hf]] Hrel.
  split; [exact Ht |]. split; [intro x; apply Hs |].
  intros x o'. rewrite Hrel. split.
  - intros [o [Hfo Ho]]. apply Hf in Hfo. destruct Hfo as [n [Hst [Hout Hb]]].
    exists n. split; [exact Hst |]. split; [rewrite Hout; exact Ho | exact Hb].
  - intros [n [Hst [Hout Hb]]]. exists (output (ax_run (repeat tick n) (input (g x)))).
    split; [| exact Hout]. apply Hf. exists n. split; [exact Hst |]. split; [reflexivity | exact Hb].
Qed.

(** * The universal Thiele machine *)

Definition UThiele : AxSys bool two_pre := tick_lift (ftm_delta UTM).

Definition uthiele_input (Mw : ftm * list Symbol) : ax_state bool two_pre UThiele :=
  tick_input (uinput (fst Mw) (snd Mw)).

Definition uthiele_output (p : ax_state bool two_pre UThiele) : Tape := uread (tick_output p).

Theorem universal_thiele_machine :
  thiele_computes bool two_pre UThiele tick_starts (ftm * list Symbol) Tape tt
    uthiele_input (tick_stopped (ftm_delta UTM)) uthiele_output
    (fun Mw t => tm_computes (ftm_delta (fst Mw)) (snd Mw) t).
Proof.
  apply (thiele_computes_map bool two_pre UThiele tick_starts (list Symbol) Tape _ Tape tt
           tick_input (tick_stopped (ftm_delta UTM)) tick_output (tm_computes (ftm_delta UTM))
           (fun Mw => uinput (fst Mw) (snd Mw)) uread).
  - apply tick_lift_computes.
  - intros [M w] t. simpl. apply universal_turing_machine.
Qed.
