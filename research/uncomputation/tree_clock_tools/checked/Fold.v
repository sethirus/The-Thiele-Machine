From Coq Require Import List Arith Bool PArith Lia.
Require Import ch22_tree_floors TreeView.
Import ListNotations.

(* A sparse table numbered 1,2,3,... . Missing rows have no meaning.
   Check all supplied cells, and prove separately that the empty cell is
   present and no move from a supplied cell needs a missing one. *)
Inductive table (A:Type) :=
| End | Node (x:option A) (even odd:table A).
Arguments End {A}.
Arguments Node {A} _ _ _.
Fixpoint get {A} (t:table A) (p:positive) : option A :=
  match t with
  | End => None
  | Node x l r => match p with xH => x | xO i => get l i | xI i => get r i end
  end.
Fixpoint every {A} (f:positive -> A -> bool) (t:table A) : bool :=
  match t with
  | End => true
  | Node x l r =>
     (match x with None => true | Some a => f xH a end) &&
     every (fun p => f (xO p)) l && every (fun p => f (xI p)) r
  end.
Lemma every_get {A} (f:positive -> A -> bool) t p x :
  every f t = true -> get t p = Some x -> f p x = true.
Proof.
  revert f p. induction t as [|o l L r R]; intros f p H G; [discriminate|].
  cbn [every] in H. rewrite !andb_true_iff in H. destruct H as [[X Y] Z].
  destruct p as [p|p|]; cbn [get] in G.
  - exact (R _ _ Z G).
  - exact (L _ _ Y G).
  - now rewrite G in X.
Qed.

Record row := Row { used:nat; marked:bool; edges:list positive }.
Definition graph := table row.
Definition fits (p:picture) (r:row) := load p = used r /\ top p = marked r.
Definition valid h cap (g:graph) :=
  exists rep:picture -> positive -> Prop,
    (forall i, rep (view h i empty) xH) /\
    forall t a, rep t a -> exists r, get g a=Some r /\ fits t r /\
      forall u, tick t u -> load u <= cap ->
        exists d, In d (edges r) /\ rep u d.

Definition leaves := Node (Some (Row 0 false [2%positive]))
                    (Node (Some (Row 1 true [1%positive])) End End) End.
Lemma base cap : valid 0 cap leaves.
Proof.
  exists (fun t a => (t=tip false /\ a=xH) \/ (t=tip true /\ a=xO xH)).
  split; [intro; now left|].
  intros t a [[-> ->]|[-> ->]]; eexists; split; [reflexivity| |reflexivity|];
    split; [split;reflexivity| |split;reflexivity|]; intros u T _; inversion T;subst.
  - exists (xO xH);split; [now left|now right].
  - exists xH;split; [now left|now left].
Qed.

Definition grid := table (table positive).
Definition at_pair (g:grid) l r :=
  match get g l with Some line => get line r | None => None end.
Definition all_pairs (f:positive -> positive -> positive -> bool) (g:grid) :=
  every (fun l line => every (f l) line) g.
Lemma pair_ok f g l r a : all_pairs f g = true -> at_pair g l r = Some a ->
  f l r a = true.
Proof.
  unfold all_pairs,at_pair. intros E A.
  destruct (get g l) as [line|] eqn:G; [|discriminate].
  exact (every_get (f l) line r a (every_get _ _ _ _ E G) A).
Qed.

Definition size b x y := one b + used x + used y.
Definition points (dest:option positive) r :=
  match dest with
  | None => false
  | Some d => existsb (Pos.eqb d) (edges r)
  end.
Lemma points_ok k r : points k r = true -> exists d, k=Some d /\ In d (edges r).
Proof.
  destruct k as [d|]; [|discriminate]. cbn [points].
  rewrite existsb_exists. intros [x [X E]]. apply Pos.eqb_eq in E. subst.
  exists x. auto.
Qed.
Definition step_fits cap count k r := (cap <? count) || points k r.
Lemma affordable cap count k r : step_fits cap count k r=true ->
  count<=cap -> exists d, k=Some d /\ In d (edges r).
Proof.
  unfold step_fits. rewrite orb_true_iff,Nat.ltb_lt.
  intros [H|H] L; [lia|now apply points_ok].
Qed.

(* A row for (root, left, right) must pay attention to every child move.
   We can add extra edges but cannot drop a required one. *)
Definition test_cell cap (g out:graph) (same other:grid) b l r a :=
  match get g l, get g r, get out a with
  | Some x, Some y, Some z =>
      (size b x y =? used z) && Bool.eqb b (marked z) &&
      (negb (marked x && marked y) ||
       step_fits cap (size (negb b) x y) (at_pair other l r) z) &&
      forallb (fun p => match get g p with
        | None => false
        | Some x' => step_fits cap (size b x' y) (at_pair same p r) z
        end) (edges x) &&
      forallb (fun p => match get g p with
        | None => false
        | Some y' => step_fits cap (size b x y') (at_pair same l p) z
        end) (edges y)
  | _,_,_ => false
  end.
Definition join cap g out low high :=
  match at_pair low xH xH with
  | Some xH =>
    all_pairs (test_cell cap g out low high false) low &&
    all_pairs (test_cell cap g out high low true) high
  | _ => false
  end.

Lemma together h cap g out low high :
  valid h cap g -> join cap g out low high = true -> valid (S h) cap out.
Proof.
  intros [rep [zero cover]].
  unfold join. destruct (at_pair low xH xH) as [[p|p|]|] eqn:E; try discriminate.
  rewrite andb_true_iff. intros [L H].
  set (grid_at:=fun b:bool => if b then high else low).
  assert (ok:forall b, all_pairs
    (test_cell cap g out (grid_at b) (grid_at (negb b)) b) (grid_at b) = true).
  { destruct b;assumption. }
  exists (fun t a => exists b u v l r, t=fork b u v /\ rep u l /\ rep v r /\
                                    at_pair (grid_at b) l r=Some a).
  split.
  { intro i. exists false,(view h (2*i+1) empty),(view h (2*i+2) empty),xH,xH.
    split; [reflexivity|]. split; [apply zero|]. split; [apply zero|exact E]. }
  intros t a (b&u&v&l&r&->&U&V&X).
  pose proof (pair_ok _ _ _ _ _ (ok b) X) as F.
  destruct (cover _ _ U) as (x&Gx&[ux tx]&Sx).
  destruct (cover _ _ V) as (y&Gy&[uy ty]&Sy).
  unfold test_cell in F. rewrite Gx,Gy in F.
  destruct (get out a) as [z|] eqn:Gz; [|discriminate].
  rewrite !andb_true_iff in F. destruct F as [[[[N B] P] A] D].
  apply Nat.eqb_eq in N. apply Bool.eqb_prop in B.
  exists z. split; [reflexivity|]. split.
  { split; [cbn [load]; now rewrite ux,uy|exact B]. }
  intros t T W. inversion T; subst; cbn [load] in W.
  - rewrite <-tx,<-ty,H4,H5 in P. cbn [negb andb orb] in P.
    destruct (affordable _ _ _ _ P ltac:(unfold size;now rewrite <-ux,<-uy)) as (d&I&J).
    exists d. split;[assumption|]. do 5 eexists. split;[reflexivity|]. repeat split; eassumption.
  - destruct (Sx x' ltac:(assumption) ltac:(lia)) as (p&I&J).
    destruct (cover _ _ J) as (x1&G1&[ux1 _]&_).
    apply forallb_forall with (x:=p) in A;[|exact I]. rewrite G1 in A.
    destruct (affordable _ _ _ _ A ltac:(unfold size;now rewrite <-ux1,<-uy)) as (d&K&M).
    exists d. split; [assumption|]. do 5 eexists. split;[reflexivity|]. repeat split; eassumption.
  - destruct (Sy y' ltac:(assumption) ltac:(lia)) as (p&I&J).
    destruct (cover _ _ J) as (y1&G1&[uy1 _]&_).
    apply forallb_forall with (x:=p) in D;[|exact I]. rewrite G1 in D.
    destruct (affordable _ _ _ _ D ltac:(unfold size;now rewrite <-ux,<-uy1)) as (d&K&M).
    exists d. split; [assumption|]. do 5 eexists. split;[reflexivity|]. repeat split; eassumption.
Qed.

(* The number on a row may underestimate its distance from empty. It
   starts at zero and increases by at most one per directed edge.
   A missing clean bound means no represented row can be clean. *)
Definition at_least (c:option nat) d :=
  match c with Some n => n <=? d | None => false end.
Definition tags (labels:table nat) (visit:nat) (alone:option nat) a z :=
  match get labels a with
  | None => false
  | Some d =>
      (negb (marked z) || ((visit <=? d) && (negb (used z =? 1) || at_least alone d))) &&
      forallb (fun u => match get labels u with
         | None => false
         | Some e => e <=? S d
         end) (edges z)
  end.
Definition check (g:graph) labels visit alone :=
  match get labels xH with Some 0 => every (tags labels visit alone) g
                        | _ => false end.
Definition bounds h cap visit alone := forall ms,
  legal (tree_size h) (heap_kids (tree_size h)) cap empty ms ->
  run empty ms 0=true ->
  visit <= length ms /\
  ((forall u, u<tree_size h -> (run empty ms u=true <-> u=0)) ->
    match alone with Some d => d<=length ms | None => False end).

Lemma clock h cap g labels visit alone :
  valid h cap g -> check g labels visit alone=true -> bounds h cap visit alone.
Proof.
  intros [rep [E M]]. unfold check.
  destruct (get labels xH) as [[|q]|] eqn:B; try discriminate.
  intros H ms G R.
  assert (path:forall b n a d, held (tree_size h) b<=cap ->
    rep (view h 0 b) a -> get labels a=Some d ->
    legal (tree_size h) (heap_kids (tree_size h)) cap b n ->
    exists i k, rep (view h 0 (run b n)) i /\ get labels i=Some k /\ k<=d+length n).
  { intros b n. revert b. induction n as [|v n IH]; intros b a d A F L W.
    - exists a,d. split;[exact F|]. split; [assumption|lia].
    - destruct W as [U W].
      assert (J:held (tree_size h) (toggle v b)<=cap).
      { destruct (held_step _ _ _ _ _ U);lia. }
      destruct (M _ _ F) as (z&Z&_&T).
      destruct (T _ (heap_step _ _ _ _ U) ltac:(now rewrite total_view)) as (i&I&P).
      pose proof (every_get _ _ _ _ H Z) as Y. unfold tags in Y. rewrite L in Y.
      apply andb_true_iff in Y as [_ Y].
      apply forallb_forall with (x:=i) in Y; [|assumption].
      destruct (get labels i) as [e|] eqn:K;[|discriminate]. apply Nat.leb_le in Y.
      destruct (IH _ _ _ J P K W) as (j&f&O&Q&D).
      exists j,f. rewrite run_cons. split;[exact O|]. split;[exact Q|]. cbn [length]. lia. }
  destruct (path empty ms xH 0 ltac:(unfold held;rewrite filter_empty;lia) (E 0) B G)
    as (a&d&A&D&K).
  destruct (M _ _ A) as (z&Z&[N T]&_).
  pose proof (every_get _ _ _ _ H Z) as Y.
  rewrite roots,R in T. unfold tags in Y. rewrite D,<-T in Y.
  cbn [negb orb] in Y. apply andb_true_iff in Y as [Y _].
  apply andb_true_iff in Y as [V Y]. apply Nat.leb_le in V.
  split; [lia|]. intro C.
  assert (size_one:used z=1).
  { rewrite <-N,total_view. unfold held.
    assert (P: tree_size h = S (tree_size h-1)) by (rewrite tree_size_odd;lia).
    rewrite P at 1. cbn [seq filter]. rewrite R. cbn [length].
    assert (Q:forall l, (forall i, In i l -> 0<i<tree_size h) ->
                        filter (run empty ms) l=[]).
    { induction l as [|u l IH]; [reflexivity|]. intro F.
      specialize (IH ltac:(intros i I;apply F;now right)).
      specialize (F u (or_introl eq_refl)). cbn [filter].
      destruct (run empty ms u) eqn:X; [apply C in X;lia|exact IH]. }
    rewrite Q; [reflexivity|intros i I;apply in_seq in I;lia]. }
  rewrite size_one in Y. destruct alone;cbn [negb Nat.eqb orb at_least] in Y;
    [apply Nat.leb_le in Y;lia|discriminate].
Qed.
Print Assumptions clock.
Print Assumptions together.
