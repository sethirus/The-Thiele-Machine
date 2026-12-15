(* Two seats, any fixed order of visits, even with repeated positions.
   A visit costs one iff some bit sends both seats to the same seat. *)
From Coq Require Import List Bool PeanoNat Lia.
Import ListNotations.

Definition visit := (nat * (bool -> bool -> bool))%type.
Definition row := nat -> bool.
Definition free (f : bool -> bool -> bool) :=
  xorb (f false false) (f false true) && xorb (f true false) (f true true).
Fixpoint paid (p : list visit) : list nat :=
  match p with
  | [] => []
  | (i,f)::t => if free f then paid t else i :: paid t
  end.
Fixpoint play (p : list visit) (x : row) (q : bool) :=
  match p with
  | [] => q
  | (i,f)::t => play t x (f (x i) q)
  end.

(* The four corners stay even. Group by the bit that this visit reads. *)
Definition even4 a b c d := xorb a b = xorb c d.
Lemma common (f : bool -> bool) a b c d :
  even4 a b c d -> even4 (f a) (f b) (f c) (f d).
Proof. unfold even4. destruct a,b,c,d; destruct (f true),(f false); simpl; congruence. Qed.
Lemma perm (f : bool -> bool -> bool) u a b :
  free f = true -> xorb (f u a) (f u b) = xorb a b.
Proof.
  unfold free. destruct u,a,b; destruct (f true true),(f true false),(f false true),(f false false);
    simpl; congruence.
Qed.
Lemma turn a b c d : even4 a b c d -> even4 a c b d.
Proof. unfold even4; destruct a,b,c,d; simpl; congruence. Qed.

Definition blank : row := fun _ => false.
Definition one i : row := fun j => Nat.eqb i j.
Definition pair i j : row := fun k => one i k || one j k.
Lemma four p i j : i <> j -> ~ In i (paid p) -> ~ In j (paid p) ->
  forall a b c d, even4 a b c d ->
  even4 (play p blank a) (play p (one i) b) (play p (one j) c) (play p (pair i j) d).
Proof.
  induction p as [|[k f] p IH]; simpl; [auto|].
  intros D A B a b c d E.
  apply IH; [exact D|destruct (free f); simpl in *; tauto|destruct (free f); simpl in *; tauto|].
  unfold blank,pair,one.
  destruct (Nat.eqb i k) eqn:I, (Nat.eqb j k) eqn:J; simpl.
  - apply Nat.eqb_eq in I,J. congruence.
  - apply Nat.eqb_eq in I. subst k. assert (F:free f=true) by (destruct (free f); simpl in *; tauto).
    apply turn. unfold even4. rewrite !perm by exact F. now apply turn.
  - apply Nat.eqb_eq in J. subst k. assert (F:free f=true) by (destruct (free f); simpl in *; tauto).
    unfold even4. rewrite !perm by exact F. exact E.
  - apply common. exact E.
Qed.

Definition solves (p : list visit) q n :=
  forall x, (exists i, i<n /\ x i=true) -> play p x q <> play p blank q.
Lemma at_most_one p q n i j : solves p q n -> i<n -> j<n ->
  ~ In i (paid p) -> ~ In j (paid p) -> i=j.
Proof.
  intros H I J A B. destruct (Nat.eq_dec i j) as [|D]; [assumption|exfalso].
  pose proof (four p i j D A B q q q q eq_refl) as E.
  assert (L:play p (one i) q <> play p blank q) by
    (apply H; exists i; unfold one; auto using Nat.eqb_refl).
  assert (R:play p (one j) q <> play p blank q) by
    (apply H; exists j; unfold one; auto using Nat.eqb_refl).
  assert (T:play p (pair i j) q <> play p blank q).
  { apply H; exists i; split; [assumption|]. unfold pair,one; now rewrite Nat.eqb_refl. }
  unfold even4 in E. destruct (play p blank q), (play p (one i) q),
    (play p (one j) q), (play p (pair i j) q); simpl in *; congruence.
Qed.

Lemma cover (xs ys : list nat) : incl xs ys \/ exists i, In i xs /\ ~ In i ys.
Proof.
  induction xs as [|i xs IH]; [left; intros x E; inversion E|].
  destruct (in_dec Nat.eq_dec i ys) as [H|H].
  - destruct IH as [I|[j [J N]]].
    + left. intros x [<-|M]; auto.
    + right; exists j; auto using in_cons.
  - right; exists i; auto using in_eq.
Qed.

Theorem repeated_lower p q n : solves p q n -> n <= 1 + length (paid p).
Proof.
  intro H. destruct (cover (seq 0 n) (paid p)) as [I|[i [I A]]].
  - pose proof (NoDup_incl_length (seq_NoDup n 0) I). rewrite seq_length in *. lia.
  - assert (M: incl (seq 0 n) (i::paid p)).
    { intros j J. apply in_seq in I,J. destruct (in_dec Nat.eq_dec j (paid p)) as [|B]; [now right|].
      left. eapply at_most_one; eauto; lia. }
    pose proof (NoDup_incl_length (seq_NoDup n 0) M). rewrite seq_length in *. exact H0.
Qed.

Definition gather (l : list nat) : list visit :=
  map (fun i => (i,orb)) l.
Definition first_pass (n : nat) : list visit :=
  match n with
  | 0 => []
  | S m => (0,xorb) :: gather (seq 1 m)
  end.
Definition idle n : list visit :=
  map (fun i => (i,fun (_ q : bool) => q)) (seq 0 n).
Fixpoint passes (n r : nat) :=
  match r with
  | 0 => first_pass n
  | S k => passes n k ++ idle n
  end.

Lemma gather_result l x q : play (gather l) x q = (q || existsb x l).
Proof.
  revert q. induction l as [|i l IH]; intros q; [simpl; symmetry; apply orb_false_r|].
  change (play (gather l) x (x i || q) = q || (x i || existsb x l)).
  rewrite IH. destruct q,(x i); reflexivity.
Qed.

Lemma idle_result n p :
  paid (p ++ idle n) = paid p /\
  forall x q, play (p ++ idle n) x q = play p x q.
Proof.
  unfold idle. generalize (seq 0 n) as l.
  induction p as [|[i f] p IH]; intro l.
  - induction l as [|a l IH]; simpl; [auto|exact IH].
  - destruct (IH l) as [B P]. simpl. now rewrite B.
Qed.

Lemma gather_paid l : paid (gather l) = l.
Proof. induction l; [reflexivity|]. simpl in *. now rewrite IHl. Qed.

Definition position (m : visit) := fst m.
Theorem repeated_upper n r :
  map position (passes n r) = concat (repeat (seq 0 n) (S r)) /\
  length (paid (passes n r)) = n-1 /\
  forall x, play (passes n r) x false = existsb x (seq 0 n).
Proof.
  induction r as [|r [I [B P]]].
  - simpl. rewrite app_nil_r. destruct n as [|m]; [repeat split; auto|].
    split.
    + change (0 :: map position (gather (seq 1 m)) = 0 :: seq 1 m).
      unfold gather. rewrite map_map. now rewrite map_id.
    + split.
      * change (length (paid (gather (seq 1 m))) = m-0).
        rewrite gather_paid, seq_length. lia.
      * intro x. change (play (gather (seq 1 m)) x (xorb (x 0) false) =
                          (x 0 || existsb x (seq 1 m))).
        rewrite gather_result. destruct (x 0); reflexivity.
  - cbn [passes].
    split.
    + rewrite map_app, I. unfold idle. rewrite map_map, map_id.
      clear I B P. induction (S r) as [|k IH]; [simpl; now rewrite app_nil_r|].
      change ((seq 0 n ++ concat (repeat (seq 0 n) k)) ++ seq 0 n = seq 0 n ++ concat (repeat (seq 0 n) (S k))).
      now rewrite <- app_assoc, IH.
    + destruct (idle_result n (passes n r)) as [K L].
      rewrite K. split; [assumption|]. intro x. now rewrite L.
Qed.

(* Either input selects one of two columns. Count both preimages of
   each state, including ones not reached on this particular input. *)
Definition largest (f : bool -> bool -> bool) :=
  let size := fun b y => (if Bool.eqb (f b false) y then 1 else 0) +
                         (if Bool.eqb (f b true) y then 1 else 0) in
  Nat.max (Nat.max (size false false) (size false true))
          (Nat.max (size true false) (size true true)).

Lemma visit_pile f : largest f = if free f then 1 else 2.
Proof.
  unfold largest,free.
  destruct (f true false),(f true true),(f false false),(f false true); reflexivity.
Qed.

Theorem product_is_power p :
  fold_right Nat.mul 1 (map (fun m : visit => largest (snd m)) p) =
  2 ^ length (paid p).
Proof.
  induction p as [|[i f] p IH]; [reflexivity|].
  cbn [map snd fold_right paid]. rewrite visit_pile, IH.
  destruct (free f); simpl; lia.
Qed.

Theorem exact_two n r :
  (forall p q, solves p q n -> n-1 <= length (paid p)) /\
  exists p, map position p = concat (repeat (seq 0 n) (S r)) /\
    length (paid p) = n-1 /\ solves p false n /\
    forall x, play p x false = existsb x (seq 0 n).
Proof.
  split.
  - intros p q H. pose proof (repeated_lower p q n H). lia.
  - destruct (repeated_upper n r) as [A [B C]].
    exists (passes n r). split; [exact A|]. split; [exact B|]. split; [|exact C].
    intros x [i [I V]] E. rewrite !C in E.
    assert (F : existsb x (seq 0 n) = true).
    { apply existsb_exists. exists i. split; [apply in_seq; lia|exact V]. }
    rewrite E in F. apply existsb_exists in F.
    destruct F as [j [_ G]]. discriminate.
Qed.

Require Import UniversalCertificationCost.
(* Meter paid visits, with the input row fixed for the whole run. *)
Definition visit_meter (x : row) : CertificationSystem.
Proof.
  refine (mk_cert_system (bool*bool) visit
    (fun s v => (snd v (x (fst v)) (fst s), snd s || negb (free (snd v))))
    (fun v => if free (snd v) then 0 else 1) snd _).
  intros [q b] [i f] H. simpl in H. subst b. cbn [snd negb orb]. destruct (free f); simpl; intros; try discriminate; lia.
Defined.
Lemma show_bill x p : length (paid p) = cs_total_cost (visit_meter x) p.
Proof.
  induction p as [|[i f] t IH]; simpl; [reflexivity|].
  destruct (free f); simpl; congruence.
Qed.
Theorem scan_bill x p q n (H : solves p q n) :
  n <= 1 + cs_total_cost (visit_meter x) p.
Proof.
  rewrite <- (show_bill x p). exact (repeated_lower p q n H).
Qed.
