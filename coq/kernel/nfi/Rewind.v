(** Rewind: what a holder who can save and restore can do, and what a
    point kept outside the restorable state stops.

    A base is ShadowLift's: states, moves, a step.  A holder of a base who
    may save its state and put it back is the base [rw B]: the base's own
    moves, a save, a restore.

    Base side, for every base B:
      rewind_two_continuations    one run of [rw B] from s passes through
                                  the end of any continuation from s and
                                  ends at the end of any other.
      rewind_all                  one run of [rw B] from s passes through
                                  the end of every continuation in any
                                  finite list, and comes back to s.
      rewind_sees_exactly_reachable
                                  the states a rewinding holder can pass
                                  through from s are exactly the finite
                                  sets of states the base reaches from s.
      base_equivocates, base_equivocation_iff
                                  for ANY reading g of the base state as a
                                  point: one rewinding run shows shut-as-A
                                  and shut-as-B exactly when both are still
                                  reachable at s.
      base_one_shot_many          any procedure run from s, on any list of
                                  inputs, all outputs in one rewinding run.
      restore_is_an_added_rule, restore_rubs_out
                                  restore-to-s is ShadowLift's [add_rule]
                                  with the constant rule; a point encoded
                                  in the base state is lowered by it.
      soft_otm_honest_one, soft_otm_rewound_both
                                  a one-time memory written in base state:
                                  one secret per plain run; both secrets in
                                  one rewinding run.

    Lift side, for every base B (so also for [rw B] and every [add_rule]):
      point_lift_is_thiele        the base with a three-state point and a
                                  ledger beside it is a Thiele machine over
                                  the order open <= shut-A, open <= shut-B,
                                  once the check lets some closing through
                                  at a base state a start reaches.
      shut_stays_shut             once shut, the point reads the same after
                                  every run.
      no_two_answers              no run has the point read shut-as-A at
                                  one moment and shut-as-B at another.
      at_most_once                the gated procedure fires at most once in
                                  any run from any state.
      fired_is_paid               every firing is paid for.
      base_moves_keep_point       no base move, restore included, moves the
                                  point.
      rewind_gets_base_not_point  save, answer A, restore, answer B,
                                  where the check lets A through: the base
                                  is back, the point is shut as A, the
                                  second answer is refused and charged.
      lift_holds_a_choice         over the rewinding base: each answer the
                                  check lets through is reachable from the
                                  open start, and no run shows both,
                                  whatever the check.
      otm_one_secret              the one-time memory gated by the point
                                  hands over at most one secret in any run
                                  of the rewinding holder.

    Scope.  The point sits outside the state the holder can restore BY
    CONSTRUCTION: the holder's moves are [PBase], [PRead], [PClose] and
    nothing else.  The theorems say what follows from that; they do not
    say any device has it.  Whether a closing is let through is a check
    [ok] on the base state, left free: the bounds hold for every check,
    and a run that shows a closing going through assumes the check lets
    it through.  Nothing here separates computable functions. *)

From Coq Require Import List Bool Arith.PeanoNat Lia.
Import ListNotations.
From Kernel Require Import AxCore AxThiele.
From Kernel Require Import ShadowLift.

(** * The point (as in monograph/checks/ch00_two_sides.v) *)

Inductive latch_state : Type := open_both | closed_is | closed_isnt.
Inductive closing : Type := close_is | close_isnt.

Definition close (s : latch_state) (c : closing) : latch_state :=
  match s with
  | open_both => match c with close_is => closed_is | close_isnt => closed_isnt end
  | _ => s
  end.

(** Open is below both ways of being shut; the two ways are apart. *)
Definition pt_leb (x y : latch_state) : bool :=
  match x, y with
  | open_both, _ => true
  | closed_is, closed_is => true
  | closed_isnt, closed_isnt => true
  | _, _ => false
  end.

Definition point_pre : BPre latch_state.
Proof.
  refine {| bp_leb := pt_leb |}.
  - intros []; reflexivity.
  - intros [] [] []; simpl; auto.
Defined.

Lemma point_antisym : bp_antisym point_pre.
Proof. intros [] [] H1 H2; unfold bp_le in *; simpl in *; try reflexivity; discriminate. Qed.

(** * Runs and what a run passes through *)

Lemma brun_app : forall (B : Base) l1 l2 s,
  brun B (l1 ++ l2) s = brun B l2 (brun B l1 s).
Proof. intros B l1. induction l1; intros; simpl; auto. Qed.

Definition visits (B : Base) (tr : list (bs_mv B)) (s0 s : bs_st B) : Prop :=
  exists pre post, tr = pre ++ post /\ brun B pre s0 = s.

Definition breach (B : Base) (s t : bs_st B) : Prop := exists tr, brun B tr s = t.

Lemma visits_end : forall B tr s0, visits B tr s0 (brun B tr s0).
Proof. intros. exists tr, []. rewrite app_nil_r. auto. Qed.

Lemma visits_after : forall B pre tr s0 s,
  visits B tr (brun B pre s0) s -> visits B (pre ++ tr) s0 s.
Proof.
  intros B pre tr s0 s [p [q [E H]]]. exists (pre ++ p), q. split.
  - rewrite E, app_assoc. reflexivity.
  - rewrite brun_app. exact H.
Qed.

Lemma visits_before : forall B tr post s0 s,
  visits B tr s0 s -> visits B (tr ++ post) s0 s.
Proof.
  intros B tr post s0 s [p [q [E H]]]. exists p, (q ++ post). split.
  - rewrite E, app_assoc. reflexivity.
  - exact H.
Qed.

(** * The rewinding holder *)

Section Rewind.

Variable B : Base.

Inductive rmove : Type :=
| RDo (i : bs_mv B)
| RSave
| RRestore.

(** Current state and one saved state. *)
Definition rw : Base :=
  mk_base (bs_st B * bs_st B)%type rmove
    (fun p m => match m with
                | RDo i => (bs_step B (fst p) i, snd p)
                | RSave => (fst p, fst p)
                | RRestore => (snd p, snd p)
                end).

Lemma rw_do : forall tr s v,
  brun rw (map RDo tr) (s, v) = (brun B tr s, v).
Proof. induction tr as [| i rest IH]; intros s v; simpl; [reflexivity | apply IH]. Qed.

(** Two continuations from one saved state, in one run. *)
Theorem rewind_two_continuations : forall s v trA trB,
  visits rw (RSave :: map RDo trA ++ RRestore :: map RDo trB) (s, v) (brun B trA s, s) /\
  brun rw (RSave :: map RDo trA ++ RRestore :: map RDo trB) (s, v) = (brun B trB s, s).
Proof.
  intros s v trA trB. split.
  - exists (RSave :: map RDo trA), (RRestore :: map RDo trB). split; [reflexivity |].
    simpl. apply rw_do.
  - simpl. rewrite brun_app, rw_do. simpl. apply rw_do.
Qed.

(** Any finite list of continuations from s, all in one run, ending back
    at s. *)
Theorem rewind_all : forall s (trs : list (list (bs_mv B))),
  exists run, brun rw run (s, s) = (s, s) /\
    forall tr, In tr trs -> visits rw run (s, s) (brun B tr s, s).
Proof.
  intros s trs. induction trs as [| tr0 rest [run [Hend Hall]]].
  - exists []. split; [reflexivity | intros tr []].
  - exists ((map RDo tr0 ++ [RRestore]) ++ run).
    assert (Hpre : brun rw (map RDo tr0 ++ [RRestore]) (s, s) = (s, s)).
    { rewrite brun_app, rw_do. reflexivity. }
    split.
    + rewrite brun_app, Hpre. exact Hend.
    + intros tr [<- | Hin].
      * apply visits_before. exists (map RDo tr0), [RRestore].
        split; [reflexivity | apply rw_do].
      * apply visits_after. rewrite Hpre. apply Hall. exact Hin.
Qed.

(** A rewinding run from (s, s) never leaves what the base reaches from s. *)
Lemma rw_stays_reachable : forall s run c v,
  breach B s c -> breach B s v ->
  breach B s (fst (brun rw run (c, v))) /\ breach B s (snd (brun rw run (c, v))).
Proof.
  intros s run. induction run as [| m rest IH]; intros c v Hc Hv; [split; assumption |].
  destruct m as [i | |]; simpl.
  - apply IH; [| exact Hv]. destruct Hc as [tr E]. exists (tr ++ [i]).
    rewrite brun_app, E. reflexivity.
  - apply IH; assumption.
  - apply IH; assumption.
Qed.

Lemma breach_refl : forall s, breach B s s.
Proof. intro s. exists []. reflexivity. Qed.

(** The states a rewinding holder can pass through in one run from s are
    exactly the finite sets of states the base reaches from s. *)
Theorem rewind_sees_exactly_reachable : forall s (ts : list (bs_st B)),
  (forall t, In t ts -> breach B s t) <->
  (exists run, forall t, In t ts -> exists v, visits rw run (s, s) (t, v)).
Proof.
  intros s ts. split.
  - induction ts as [| t0 rest IH]; intro H.
    + exists []. intros t [].
    + destruct (H t0 (or_introl eq_refl)) as [tr0 E0].
      destruct (IH (fun t Ht => H t (or_intror Ht))) as [run Hrun].
      exists ((map RDo tr0 ++ [RRestore]) ++ run).
      assert (Hpre : brun rw (map RDo tr0 ++ [RRestore]) (s, s) = (s, s)).
      { rewrite brun_app, rw_do. reflexivity. }
      intros t [<- | Hin].
      * exists s. apply visits_before. exists (map RDo tr0), [RRestore].
        split; [reflexivity |]. rewrite rw_do, E0. reflexivity.
      * destruct (Hrun t Hin) as [v Hv]. exists v.
        apply visits_after. rewrite Hpre. exact Hv.
  - intros [run Hrun] t Hin. destruct (Hrun t Hin) as [v [pre [post [_ E]]]].
    pose proof (rw_stays_reachable s pre s s (breach_refl s) (breach_refl s)) as [H1 _].
    rewrite E in H1. exact H1.
Qed.

(** ** Equivocation *)

(** A run shows both answers: it passes through a state read as shut-as-A
    and a state read as shut-as-B. *)
Definition equivocates (X : Base) (g : bs_st X -> latch_state)
    (run : list (bs_mv X)) (s0 : bs_st X) : Prop :=
  exists sA sB, visits X run s0 sA /\ visits X run s0 sB /\
    g sA = closed_is /\ g sB = closed_isnt.

(** For any reading g of the base state as a point, whatever the base's
    own moves do to respect it: if both answers are still possible at s,
    the rewinding holder shows both.  Each of the two states shown is the
    end of a plain base run from s. *)
Theorem base_equivocates : forall (g : bs_st B -> latch_state) s trA trB,
  g (brun B trA s) = closed_is -> g (brun B trB s) = closed_isnt ->
  equivocates rw (fun p => g (fst p))
    (RSave :: map RDo trA ++ RRestore :: map RDo trB) (s, s).
Proof.
  intros g s trA trB HA HB.
  destruct (rewind_two_continuations s s trA trB) as [V E].
  exists (brun B trA s, s), (brun B trB s, s). split; [exact V |]. split.
  - rewrite <- E. apply visits_end.
  - split; assumption.
Qed.

(** And only then: the rewinding holder can show both answers from s
    exactly when the answer is not already fixed at s. *)
Theorem base_equivocation_iff : forall (g : bs_st B -> latch_state) s,
  (exists run, equivocates rw (fun p => g (fst p)) run (s, s)) <->
  (exists trA trB, g (brun B trA s) = closed_is /\ g (brun B trB s) = closed_isnt).
Proof.
  intros g s. split.
  - intros [run [[a va] [[b vb] [[p1 [q1 [_ E1]]] [[p2 [q2 [_ E2]]] [HA HB]]]]]].
    pose proof (rw_stays_reachable s p1 s s (breach_refl s) (breach_refl s)) as [[trA EA] _].
    pose proof (rw_stays_reachable s p2 s s (breach_refl s) (breach_refl s)) as [[trB EB] _].
    rewrite E1 in EA. rewrite E2 in EB. simpl in *.
    exists trA, trB. rewrite EA, EB. split; assumption.
  - intros [trA [trB [HA HB]]]. eexists. apply (base_equivocates g s trA trB HA HB).
Qed.

(** ** A one-shot procedure, run as often as the holder likes *)

(** A procedure is a way to turn an input into base moves; its output is
    read off the state it ends in.  Whatever the base does afterwards to
    refuse a second input, the rewinding holder gets the output on every
    input in any finite list, each one equal to the output of the plain
    one-shot run from s. *)
Theorem base_one_shot_many : forall (In_ Out : Type)
    (proc : In_ -> list (bs_mv B)) (out : bs_st B -> Out) s (xs : list In_),
  exists run, forall x, In x xs ->
    exists p, visits rw run (s, s) p /\ out (fst p) = out (brun B (proc x) s).
Proof.
  intros In_ Out proc out s xs.
  destruct (rewind_all s (map proc xs)) as [run [_ H]].
  exists run. intros x Hx. exists (brun B (proc x) s, s). split; [| reflexivity].
  apply H. apply in_map. exact Hx.
Qed.

(** ** Restore is an added rule *)

(** Restoring to s is ShadowLift's [add_rule] with the constant rule. *)
Theorem restore_is_an_added_rule : forall s trA trB,
  visits (add_rule B (fun _ => s)) (map Some trA ++ None :: map Some trB) s (brun B trA s) /\
  brun (add_rule B (fun _ => s)) (map Some trA ++ None :: map Some trB) s = brun B trB s.
Proof.
  intros s trA trB. split.
  - exists (map Some trA), (None :: map Some trB). split; [reflexivity | apply brun_add_rule].
  - rewrite brun_app, brun_add_rule. simpl. apply brun_add_rule.
Qed.

End Rewind.

Arguments RDo {B} i.
Arguments RSave {B}.
Arguments RRestore {B}.

(** A point written into the base state, under any price list. *)
Definition encoded_point (B : Base) (c : bs_mv B -> nat) (g : bs_st B -> latch_state)
    : AxSys latch_state point_pre :=
  mk_axsys latch_state point_pre (bs_st B) (bs_mv B) (bs_step B) c g.

(** Restore lowers it: with the point open at s and shut at any t, the base
    with restore-to-s added does not keep the encoded point, at any prices
    and from any starts. *)
Theorem restore_rubs_out : forall (B : Base) (g : bs_st B -> latch_state) s t c starts,
  g s = open_both -> g t <> open_both ->
  ~ ax_thiele (encoded_point (add_rule B (fun _ => s)) c g) starts.
Proof.
  intros B g s t c starts Hs Ht [_ [Hg _]]. specialize (Hg t None).
  unfold bp_le in Hg. simpl in Hg. rewrite Hs in Hg.
  destruct (g t); [contradiction | discriminate | discriminate].
Qed.

(** * The point beside the base *)

Section PointLift.

Variable B : Base.
Variable start : bs_st B -> Prop.
(** [ok c b]: closing as c is allowed when the base is at b.
    [deliver c b]: what the gated procedure does to the base when it fires.
    [see r b]: the base reads the point, free. *)
Variable ok : closing -> bs_st B -> bool.
Variable deliver : closing -> bs_st B -> bs_st B.
Variable see : latch_state -> bs_st B -> bs_st B.

Definition PState : Type := (bs_st B * latch_state * nat)%type.

Inductive pmove : Type :=
| PBase (i : bs_mv B)
| PRead
| PClose (c : closing).

Definition fires (b : bs_st B) (r : latch_state) (c : closing) : bool :=
  match r with open_both => ok c b | _ => false end.

Definition pstep (p : PState) (m : pmove) : PState :=
  let '(b, r, l) := p in
  match m with
  | PBase i => (bs_step B b i, r, l)
  | PRead => (see r b, r, l)
  | PClose c => if fires b r c then (deliver c b, close r c, l + 1) else (b, r, l + 1)
  end.

Definition pcost (m : pmove) : nat :=
  match m with PClose _ => 1 | _ => 0 end.

Definition pbase (p : PState) : bs_st B := fst (fst p).
Definition prec (p : PState) : latch_state := snd (fst p).
Definition pledger (p : PState) : nat := snd p.

Definition plift : AxSys latch_state point_pre :=
  mk_axsys latch_state point_pre PState pmove pstep pcost prec.

Definition pstart (p : PState) : Prop :=
  start (pbase p) /\ prec p = open_both /\ pledger p = 0.

Lemma prun_bases : forall tr b r l,
  ax_run (X := plift) (map PBase tr) (b, r, l) = (brun B tr b, r, l).
Proof. induction tr as [| i rest IH]; intros b r l; simpl; [reflexivity | apply IH]. Qed.

(** One step: the point either stays or goes from open to shut. *)
Lemma pstep_point : forall p m,
  prec (pstep p m) = prec p \/
  (prec p = open_both /\ exists c, m = PClose c /\ prec (pstep p m) = close open_both c).
Proof.
  intros [[b r] l] m. destruct m as [i | | c]; simpl; auto.
  unfold fires. destruct r; simpl; auto.
  destruct (ok c b); simpl; auto. right. split; [reflexivity |]. exists c. auto.
Qed.

(** No base move and no read moves the point. *)
Theorem base_moves_keep_point : forall p i,
  prec (pstep p (PBase i)) = prec p /\ prec (pstep p PRead) = prec p.
Proof. intros [[b r] l] i. split; reflexivity. Qed.

(** Shut stays shut the way it shut. *)
Theorem shut_stays_shut : forall tr p,
  prec p <> open_both -> prec (ax_run (X := plift) tr p) = prec p.
Proof.
  induction tr as [| m rest IH]; intros p H; [reflexivity |]. simpl.
  destruct (pstep_point p m) as [E | [E _]]; [| contradiction].
  rewrite IH; [exact E | rewrite E; exact H].
Qed.

(** The point lift is a Thiele machine over the three-point order. *)
Theorem point_lift_is_thiele :
  (exists s0 tr c, start s0 /\ ok c (brun B tr s0) = true) ->
  ax_thiele plift pstart.
Proof.
  intros [s0 [tr [c [Hs Hok]]]]. unfold ax_thiele. split; [| split].
  - intros p m Hex. destruct m as [i | | c']; simpl.
    + exfalso. apply Hex. destruct p as [[b r] l]. apply bp_le_refl.
    + exfalso. apply Hex. destruct p as [[b r] l]. apply bp_le_refl.
    + lia.
  - intros p m. destruct (pstep_point p m) as [E | [E _]]; unfold bp_le; simpl.
    + change (pt_leb (prec p) (prec (pstep p m)) = true). rewrite E.
      destruct (prec p); reflexivity.
    + change (pt_leb (prec p) (prec (pstep p m)) = true). rewrite E. reflexivity.
  - exists (s0, open_both, 0), (map PBase tr ++ [PClose c]). split.
    + unfold pstart, pbase, prec, pledger. simpl. auto.
    + rewrite (ax_run_app latch_state point_pre plift), prun_bases. simpl.
      rewrite Hok. unfold bp_le. simpl. destruct c; simpl; discriminate.
Qed.

Lemma app_eq_split : forall (T : Type) (a b c d : list T),
  a ++ b = c ++ d -> (exists e, c = a ++ e) \/ (exists e, a = c ++ e).
Proof.
  intros T a. induction a as [| x a IH]; intros b c d H.
  - left. exists c. reflexivity.
  - destruct c as [| y c].
    + right. exists (x :: a). reflexivity.
    + simpl in H. injection H as -> H. destruct (IH _ _ _ H) as [[e ->] | [e ->]].
      * left. exists e. reflexivity.
      * right. exists e. reflexivity.
Qed.

(** Non-equivocation: no run, from any state, has the point read
    shut-as-A at one moment and shut-as-B at another. *)
Theorem no_two_answers : forall run p0 pre1 post1 pre2 post2,
  run = pre1 ++ post1 -> run = pre2 ++ post2 ->
  ~ (prec (ax_run (X := plift) pre1 p0) = closed_is /\
     prec (ax_run (X := plift) pre2 p0) = closed_isnt).
Proof.
  intros run p0 pre1 post1 pre2 post2 E1 E2 [HA HB]. subst run.
  destruct (app_eq_split _ _ _ _ _ E2) as [[e ->] | [e ->]].
  - rewrite (ax_run_app latch_state point_pre plift) in HB.
    rewrite shut_stays_shut in HB; [congruence | rewrite HA; discriminate].
  - rewrite (ax_run_app latch_state point_pre plift) in HA.
    rewrite shut_stays_shut in HA; [congruence | rewrite HB; discriminate].
Qed.

(** How often the gated procedure fires along a run. *)
Fixpoint fired (tr : list pmove) (p : PState) : nat :=
  match tr with
  | [] => 0
  | m :: rest =>
      (match m with
       | PClose c => if fires (pbase p) (prec p) c then 1 else 0
       | _ => 0
       end) + fired rest (pstep p m)
  end.

Lemma fired_shut : forall tr p, prec p <> open_both -> fired tr p = 0.
Proof.
  induction tr as [| m rest IH]; intros p H; [reflexivity |]. simpl.
  rewrite IH.
  - destruct m as [i | | c]; try reflexivity. unfold fires.
    destruct (prec p); [contradiction | reflexivity | reflexivity].
  - destruct (pstep_point p m) as [E | [E _]]; [rewrite E; exact H | contradiction].
Qed.

(** At most once, in any run from any state, whatever the base moves are. *)
Theorem at_most_once : forall tr p, fired tr p <= 1.
Proof.
  induction tr as [| m rest IH]; intro p; simpl; [lia |].
  destruct m as [i | | c]; try (specialize (IH (pstep p (PBase i))); lia);
    try (specialize (IH (pstep p PRead)); lia).
  destruct (fires (pbase p) (prec p) c) eqn:F; [| specialize (IH (pstep p (PClose c))); lia].
  rewrite fired_shut; [lia |].
  destruct p as [[b r] l]. unfold pbase, prec in *. simpl in *. rewrite F. simpl.
  unfold fires in F. destruct r; try discriminate. destruct c; discriminate.
Qed.

(** Every firing is paid for. *)
Theorem fired_is_paid : forall tr p, ax_total (X := plift) tr >= fired tr p.
Proof.
  induction tr as [| m rest IH]; intro p; simpl; [lia |].
  specialize (IH (pstep p m)). destruct m as [i | | c]; simpl; try lia.
  destruct (fires (pbase p) (prec p) c); lia.
Qed.

(** A run in which the procedure never fires leaves the point where it
    was. *)
Theorem unfired_point_unmoved : forall tr p,
  fired tr p = 0 -> prec (ax_run (X := plift) tr p) = prec p.
Proof.
  induction tr as [| m rest IH]; intros p H; [reflexivity |]. simpl in *.
  rewrite IH by lia.
  destruct p as [[b r] l]. destruct m as [i | | c]; try reflexivity.
  unfold pbase, prec in *. simpl in *.
  destruct (fires b r c); [lia | reflexivity].
Qed.

End PointLift.

Arguments PBase {B} i.
Arguments PRead {B}.
Arguments PClose {B} c.

(** * The point beside a rewinding base *)

Section RewindLift.

Variable B : Base.
Variable d : closing -> bs_st B -> bs_st B.

(** The holder may save and restore the base.  Whether a closing is let
    through is a check [ok] on the base state, and it is left free: the
    bounds below hold for every check, and each run that shows a closing
    going through assumes the check lets that closing through.  The gated
    procedure acts on the current base state. *)
Variable ok : closing -> bs_st (rw B) -> bool.
Definition rl_deliver (c : closing) (p : bs_st (rw B)) : bs_st (rw B) := (d c (fst p), snd p).
Definition rl_see (r : latch_state) (p : bs_st (rw B)) : bs_st (rw B) := p.

Definition rlift := plift (rw B) ok rl_deliver rl_see.

(** Restoring the base does not lower the point. *)
Theorem restore_keeps_point : forall p,
  prec (rw B) (pstep (rw B) ok rl_deliver rl_see p (@PBase (rw B) RRestore)) = prec (rw B) p.
Proof. intros [[b r] l]. reflexivity. Qed.

(** Save, answer A, restore, answer B, where the check lets A through: the
    base is back at s, the point is shut as A, the second answer did nothing
    and was charged. *)
Theorem rewind_gets_base_not_point : forall s v,
  ok close_is (s, s) = true ->
  ax_run (X := rlift)
    [@PBase (rw B) RSave; @PClose (rw B) close_is; @PBase (rw B) RRestore; @PClose (rw B) close_isnt]
    ((s, v), open_both, 0) = ((s, s), closed_is, 2).
Proof. intros s v H. cbn. rewrite H. reflexivity. Qed.

(** The lift holds a choice against the rewinding holder: from the open
    start each answer the check lets through can be given, and no run shows
    both, whatever the check. *)
Theorem lift_holds_a_choice : forall s v,
  (ok close_is (s, v) = true ->
   exists tr, prec (rw B) (ax_run (X := rlift) tr ((s, v), open_both, 0)) = closed_is) /\
  (ok close_isnt (s, v) = true ->
   exists tr, prec (rw B) (ax_run (X := rlift) tr ((s, v), open_both, 0)) = closed_isnt) /\
  (forall run pre1 post1 pre2 post2,
     run = pre1 ++ post1 -> run = pre2 ++ post2 ->
     ~ (prec (rw B) (ax_run (X := rlift) pre1 ((s, v), open_both, 0)) = closed_is /\
        prec (rw B) (ax_run (X := rlift) pre2 ((s, v), open_both, 0)) = closed_isnt)).
Proof.
  intros s v. split; [intro H; exists [PClose close_is]; cbn; rewrite H; reflexivity |].
  split; [intro H; exists [PClose close_isnt]; cbn; rewrite H; reflexivity |].
  intros run pre1 post1 pre2 post2. apply no_two_answers.
Qed.

(** The gated procedure fires at most once however the holder saves and
    restores. *)
Theorem rewind_at_most_once : forall tr p,
  fired (rw B) ok rl_deliver rl_see tr p <= 1.
Proof. intros. apply at_most_once. Qed.

(** It is a Thiele machine as soon as the check lets some closing through
    at some base state a start can reach. *)
Theorem rlift_is_thiele : forall (start : bs_st (rw B) -> Prop),
  (exists s0 tr c, start s0 /\ ok c (brun (rw B) tr s0) = true) ->
  ax_thiele rlift (pstart (rw B) start).
Proof. intros start H. apply point_lift_is_thiele. exact H. Qed.

End RewindLift.

(** * A one-time memory, both ways *)

Section OneTimeMemory.

Variable K : Type.
Variable sec : closing -> K.

(** ** Written in base state *)

(** State: the gate and what the holder has been handed.  The step honours
    the gate. *)
Definition soft_otm : Base :=
  mk_base (latch_state * list K)%type closing
    (fun p c => match fst p with
                | open_both => (close open_both c, sec c :: snd p)
                | _ => p
                end).

(** A plain run hands over at most one secret. *)
Theorem soft_otm_honest_one : forall tr,
  length (snd (brun soft_otm tr (open_both, []))) <= 1.
Proof.
  assert (Hshut : forall tr r ks, r <> open_both -> brun soft_otm tr (r, ks) = (r, ks)).
  { induction tr as [| c rest IH]; intros r ks H; [reflexivity |]. simpl.
    destruct r; [contradiction | apply IH; discriminate | apply IH; discriminate]. }
  intros [| c rest]; simpl; [lia |].
  rewrite Hshut; [simpl; lia | destruct c; discriminate].
Qed.

(** A rewinding run hands over both. *)
Theorem soft_otm_rewound_both :
  visits (rw soft_otm)
    [@RSave soft_otm; @RDo soft_otm close_is; @RRestore soft_otm; @RDo soft_otm close_isnt]
    ((open_both, []), (open_both, []))
    ((closed_is, [sec close_is]), (open_both, [])) /\
  brun (rw soft_otm)
    [@RSave soft_otm; @RDo soft_otm close_is; @RRestore soft_otm; @RDo soft_otm close_isnt]
    ((open_both, []), (open_both, []))
  = ((closed_isnt, [sec close_isnt]), (open_both, [])).
Proof.
  split; [| reflexivity].
  exists [@RSave soft_otm; @RDo soft_otm close_is], [@RRestore soft_otm; @RDo soft_otm close_isnt]. split; reflexivity.
Qed.

(** ** Gated by a point beside the base *)

Variable B : Base.
Variable learn : K -> bs_st B -> bs_st B.

(** Which closings are let through is again a free check [ok]. *)
Variable ok : closing -> bs_st (rw B) -> bool.
Definition otm_deliver (c : closing) (p : bs_st (rw B)) : bs_st (rw B) :=
  (learn (sec c) (fst p), snd p).
Definition otm_see (r : latch_state) (p : bs_st (rw B)) : bs_st (rw B) := p.

Definition otm := plift (rw B) ok otm_deliver otm_see.

(** The choices whose secrets were handed over along a run. *)
Fixpoint handed (tr : list (pmove (rw B))) (p : PState (rw B)) : list closing :=
  match tr with
  | [] => []
  | m :: rest =>
      (match m with
       | PClose c => if fires (rw B) ok (pbase (rw B) p) (prec (rw B) p) c then [c] else []
       | _ => []
       end) ++ handed rest (pstep (rw B) ok otm_deliver otm_see p m)
  end.

Lemma handed_length : forall tr p,
  length (handed tr p) = fired (rw B) ok otm_deliver otm_see tr p.
Proof.
  induction tr as [| m rest IH]; intro p; [reflexivity |]. simpl.
  rewrite app_length, IH. destruct m as [i | | c]; try reflexivity.
  destruct (fires (rw B) ok (pbase (rw B) p) (prec (rw B) p) c); reflexivity.
Qed.

(** At most one secret is ever handed over, in any run of the holder who
    saves and restores the base as it likes. *)
Theorem otm_one_secret : forall tr p, length (handed tr p) <= 1.
Proof. intros. rewrite handed_length. apply at_most_once. Qed.

End OneTimeMemory.

Print Assumptions rewind_two_continuations.
Print Assumptions rewind_all.
Print Assumptions rewind_sees_exactly_reachable.
Print Assumptions base_equivocates.
Print Assumptions base_equivocation_iff.
Print Assumptions base_one_shot_many.
Print Assumptions restore_is_an_added_rule.
Print Assumptions restore_rubs_out.
Print Assumptions point_lift_is_thiele.
Print Assumptions base_moves_keep_point.
Print Assumptions shut_stays_shut.
Print Assumptions no_two_answers.
Print Assumptions at_most_once.
Print Assumptions fired_is_paid.
Print Assumptions unfired_point_unmoved.
Print Assumptions restore_keeps_point.
Print Assumptions rewind_gets_base_not_point.
Print Assumptions lift_holds_a_choice.
Print Assumptions rewind_at_most_once.
Print Assumptions rlift_is_thiele.
Print Assumptions soft_otm_honest_one.
Print Assumptions soft_otm_rewound_both.
Print Assumptions otm_one_secret.
