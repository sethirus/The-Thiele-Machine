(* Checking a level graph whose child pairs are stored once, in sorted
   order. Both orders of the two children read the same entry, so the
   test visits the exits of both children of every stored pair. *)
From Coq Require Import List Arith Bool PArith Lia.
Require Import ch22_tree_floors TreeView Fold SlotGen.
Import ListNotations.

(* ---------- facts about the tries ---------- *)

Lemma get_end {A} p : get (@End A) p = None.
Proof. destruct p; reflexivity. Qed.

Lemma get_tset {A} (t:table A) p q v :
  get (tset t p v) q = if Pos.eqb p q then Some v else get t q.
Proof.
  revert t q. induction p as [p IH|p IH|]; intros t q.
  - destruct t as [|x l r]; destruct q as [q|q|]; cbn [tset get Pos.eqb];
      rewrite ?IH, ?get_end; auto; destruct (Pos.eqb p q); auto using get_end.
  - destruct t as [|x l r]; destruct q as [q|q|]; cbn [tset get Pos.eqb];
      rewrite ?IH, ?get_end; auto; destruct (Pos.eqb p q); auto using get_end.
  - destruct t as [|x l r]; destruct q as [q|q|]; cbn [tset get Pos.eqb]; auto.
Qed.

Lemma get_tupd {A} (t:table A) p q f :
  get (tupd t p f) q = if Pos.eqb p q then Some (f (get t p)) else get t q.
Proof.
  revert t q. induction p as [p IH|p IH|]; intros t q.
  - destruct t as [|x l r].
    + cbn [tupd]. rewrite get_tset, get_end. reflexivity.
    + destruct q as [q|q|]; cbn [tupd get Pos.eqb]; auto.
  - destruct t as [|x l r].
    + cbn [tupd]. rewrite get_tset, get_end. reflexivity.
    + destruct q as [q|q|]; cbn [tupd get Pos.eqb]; auto.
  - destruct t as [|x l r].
    + cbn [tupd]. rewrite get_tset, get_end. reflexivity.
    + destruct q as [q|q|]; cbn [tupd get Pos.eqb]; auto.
Qed.

Lemma get_tmap {A B} (f:positive -> A -> B) t p :
  get (tmap f t) p = match get t p with Some a => Some (f p a) | None => None end.
Proof.
  revert f p. induction t as [|x l L r R]; intros f p; [now destruct p|].
  destruct p as [p|p|]; cbn [tmap get]; rewrite ?L, ?R; auto; now destruct x.
Qed.

Lemma tfold_ind {A B} (P:B -> Prop) (f:positive -> A -> B -> B) t acc :
  P acc -> (forall p a b, get t p = Some a -> P b -> P (f p a b)) -> P (tfold f t acc).
Proof.
  revert f acc. induction t as [|x l L r R]; intros f acc H S; [exact H|].
  cbn [tfold]. apply R; [apply L|].
  - destruct x as [a|]; [apply (S xH a);auto|exact H].
  - intros p a b G. exact (S (xO p) a b G).
  - intros p a b G. exact (S (xI p) a b G).
Qed.

Lemma tfold_keep {A B} (P:B -> Prop) (f:positive -> A -> B -> B) t acc p a :
  get t p = Some a ->
  (forall b, P (f p a b)) ->
  (forall q c b, get t q = Some c -> P b -> P (f q c b)) -> P (tfold f t acc).
Proof.
  revert f acc p. induction t as [|x l L r R]; intros f acc p G H S;
    [now rewrite get_end in G|].
  cbn [tfold]. destruct p as [p|p|]; cbn [get] in G.
  - apply (R _ _ p G H). intros q c b E. exact (S (xI q) c b E).
  - apply (tfold_ind P); [apply (L _ _ p G H); intros q c b E; exact (S (xO q) c b E)|].
    intros q c b E. exact (S (xI q) c b E).
  - subst x. apply (tfold_ind P); [apply (tfold_ind P)|].
    + apply H.
    + intros q c b E. exact (S (xO q) c b E).
    + intros q c b E. exact (S (xI q) c b E).
Qed.

(* A set of positives read from a list. *)
Definition of_list (l:list positive) : table unit :=
  fold_left (fun t x => tset t x tt) l End.
Lemma of_list_in l d : get (of_list l) d = Some tt -> In d l.
Proof.
  unfold of_list. assert (H:forall t, get (fold_left (fun t x => tset t x tt) l t) d = Some tt ->
    get t d = Some tt \/ In d l).
  { induction l as [|x l IH]; intros t G; [now left|]. cbn [fold_left] in G.
    destruct (IH _ G) as [E|E]; [|right;now right].
    rewrite get_tset in E. destruct (Pos.eqb x d) eqn:X; [apply Pos.eqb_eq in X;subst;right;now left|now left]. }
  intro G. destruct (H _ G) as [E|E]; [now rewrite get_end in E|exact E].
Qed.

Definition esets (out:graph) : table (table unit) := tmap (fun _ r => of_list (edges r)) out.
Definition reach (es:table (table unit)) a d :=
  match get es a with
  | Some s => match get s d with Some _ => true | None => false end
  | None => false
  end.
Lemma reach_ok out a d z : reach (esets out) a d = true -> get out a = Some z -> In d (edges z).
Proof.
  unfold reach,esets. rewrite get_tmap. intros R G. rewrite G in R.
  destruct (get (of_list (edges z)) d) as [[]|] eqn:E; [|discriminate]. now apply of_list_in.
Qed.

(* ---------- the sorted join ---------- *)
Definition slook (m:cmap positive) b i j :=
  if Pos.leb i j then cget m b i j else cget m b j i.
Lemma slook_sym m b i j : slook m b i j = slook m b j i.
Proof.
  unfold slook. destruct (Pos.leb i j) eqn:A, (Pos.leb j i) eqn:B; auto.
  - apply Pos.leb_le in A,B. replace j with i by lia. reflexivity.
  - apply Pos.leb_gt in A,B. lia.
Qed.

Definition sfits cap count es a (k:option positive) :=
  (cap <? count) || match k with Some d => reach es a d | None => false end.
Lemma sfits_ok cap count out a z k : sfits cap count (esets out) a k = true ->
  get out a = Some z -> count <= cap -> exists d, k = Some d /\ In d (edges z).
Proof.
  unfold sfits. rewrite orb_true_iff,Nat.ltb_lt. intros [H|H] G L; [lia|].
  destruct k as [d|]; [|discriminate]. exists d. split; [reflexivity|eapply reach_ok;eassumption].
Qed.

Definition scell cap (g out:graph) es m b i j a : bool :=
  match get g i, get g j, get out a with
  | Some x, Some y, Some z =>
     (size b x y =? used z) && Bool.eqb b (marked z) &&
     (negb (marked x && marked y) || sfits cap (size (negb b) x y) es a (slook m (negb b) i j)) &&
     forallb (fun p => match get g p with
        | None => false
        | Some x' => sfits cap (size b x' y) es a (slook m b p j) end) (edges x) &&
     forallb (fun p => match get g p with
        | None => false
        | Some y' => sfits cap (size b x y') es a (slook m b i p) end) (edges y)
  | _,_,_ => false
  end.
Definition cevery (f:bool -> positive -> positive -> positive -> bool) (m:cmap positive) :=
  every (fun i r => every (fun j a => f false i j a) r) (fst m) &&
  every (fun i r => every (fun j a => f true i j a) r) (snd m).
Lemma cevery_get f m b i j a : cevery f m = true -> cget m b i j = Some a -> f b i j a = true.
Proof.
  unfold cevery,cget. rewrite andb_true_iff. intros [F T].
  destruct b; destruct (get _ i) as [r|] eqn:G; try discriminate; intro H.
  - exact (every_get _ _ _ _ (every_get _ _ _ _ T G) H).
  - exact (every_get _ _ _ _ (every_get _ _ _ _ F G) H).
Qed.

Definition sjoin cap g out m :=
  match slook m false xH xH with
  | Some xH => cevery (scell cap g out (esets out) m) m
  | _ => false
  end.

Lemma size_sym b x y : size b x y = size b y x.
Proof. unfold size. lia. Qed.

(* Whichever order the stored pair uses, the same facts hold. *)
Lemma stored cap g out m b l r a :
  cevery (scell cap g out (esets out) m) m = true -> slook m b l r = Some a ->
  exists x y z, get g l = Some x /\ get g r = Some y /\ get out a = Some z /\
    size b x y = used z /\ b = marked z /\
    (marked x && marked y = true -> sfits cap (size (negb b) x y) (esets out) a (slook m (negb b) l r) = true) /\
    (forall p, In p (edges x) -> exists x', get g p = Some x' /\
        sfits cap (size b x' y) (esets out) a (slook m b p r) = true) /\
    (forall p, In p (edges y) -> exists y', get g p = Some y' /\
        sfits cap (size b x y') (esets out) a (slook m b l p) = true).
Proof.
  intros C S.
  assert (H: exists i j, cget m b i j = Some a /\ (i=l /\ j=r \/ i=r /\ j=l)).
  { unfold slook in S. destruct (Pos.leb l r); [exists l,r|exists r,l]; auto. }
  destruct H as (i&j&G&O).
  pose proof (cevery_get _ _ _ _ _ _ C G) as F. unfold scell in F.
  destruct (get g i) as [xi|] eqn:Gi; [|discriminate].
  destruct (get g j) as [yj|] eqn:Gj; [|discriminate].
  destruct (get out a) as [z|] eqn:Gz; [|discriminate].
  rewrite !andb_true_iff in F. destruct F as [[[[N B] P] A] D].
  apply Nat.eqb_eq in N. apply Bool.eqb_prop in B.
  destruct O as [[-> ->]|[-> ->]].
  - exists xi,yj,z. repeat split; auto.
    + intro M. rewrite M in P. exact P.
    + intros p I. apply forallb_forall with (x:=p) in A; [|exact I].
      destruct (get g p) as [x'|]; [exists x';auto|discriminate].
    + intros p I. apply forallb_forall with (x:=p) in D; [|exact I].
      destruct (get g p) as [y'|]; [exists y';auto|discriminate].
  - exists yj,xi,z. repeat split; auto.
    + now rewrite size_sym.
    + intro M. rewrite andb_comm in M. rewrite M in P. cbn [negb orb] in P.
      now rewrite size_sym, slook_sym.
    + intros p I. apply forallb_forall with (x:=p) in D; [|exact I].
      destruct (get g p) as [y'|]; [exists y'|discriminate].
      split;[reflexivity|]. now rewrite size_sym, slook_sym.
    + intros p I. apply forallb_forall with (x:=p) in A; [|exact I].
      destruct (get g p) as [x'|]; [exists x'|discriminate].
      split;[reflexivity|]. now rewrite size_sym, slook_sym.
Qed.

Theorem together_sorted h cap g out m :
  valid h cap g -> sjoin cap g out m = true -> valid (S h) cap out.
Proof.
  intros [rep [zero cover]]. unfold sjoin.
  destruct (slook m false xH xH) as [[p|p|]|] eqn:E; try discriminate. intro C.
  exists (fun t a => exists b u v l r, t=fork b u v /\ rep u l /\ rep v r /\ slook m b l r = Some a).
  split.
  { intro i. exists false,(view h (2*i+1) empty),(view h (2*i+2) empty),xH,xH.
    split; [reflexivity|]. split; [apply zero|]. split; [apply zero|exact E]. }
  intros t a (b&u&v&l&r&->&U&V&X).
  destruct (stored _ _ _ _ _ _ _ _ C X) as (x&y&z&Gx&Gy&Gz&N&B&P&A&D).
  destruct (cover _ _ U) as (x0&Gx0&[ux tx]&Sx). rewrite Gx in Gx0. injection Gx0 as <-.
  destruct (cover _ _ V) as (y0&Gy0&[uy ty]&Sy). rewrite Gy in Gy0. injection Gy0 as <-.
  exists z. split; [exact Gz|]. split.
  { split; [cbn [load]; rewrite ux,uy; exact N|now rewrite B]. }
  intros t T W. inversion T as [|? ? ? Tx Ty|? ? x' ? Tx|? ? ? y' Ty]; subst; cbn [load] in W.
  - rewrite <-tx,<-ty,Tx,Ty in P. specialize (P eq_refl).
    destruct (sfits_ok _ _ _ _ _ _ P Gz ltac:(unfold size;rewrite <-ux,<-uy;lia)) as (d&I&J).
    exists d. split;[exact J|]. do 5 eexists. split;[reflexivity|]. repeat split; eassumption.
  - destruct (Sx x' ltac:(assumption) ltac:(lia)) as (p&I&J).
    destruct (cover _ _ J) as (x1&G1&[ux1 _]&_).
    destruct (A p I) as (x2&G2&F). rewrite G1 in G2. injection G2 as <-.
    destruct (sfits_ok _ _ _ _ _ _ F Gz ltac:(unfold size;rewrite <-ux1,<-uy;lia)) as (d&K&M).
    exists d. split; [exact M|]. do 5 eexists. split;[reflexivity|]. repeat split; eassumption.
  - destruct (Sy y' ltac:(assumption) ltac:(lia)) as (p&I&J).
    destruct (cover _ _ J) as (y1&G1&[uy1 _]&_).
    destruct (D p I) as (y2&G2&F). rewrite G1 in G2. injection G2 as <-.
    destruct (sfits_ok _ _ _ _ _ _ F Gz ltac:(unfold size;rewrite <-ux,<-uy1;lia)) as (d&K&M).
    exists d. split; [exact M|]. do 5 eexists. split;[reflexivity|]. repeat split; eassumption.
Qed.

(* Generate the levels one after another and check each join. *)
Fixpoint chain cap (ps:list plan) (g:graph) : option graph :=
  match ps with
  | [] => Some g
  | p::ps => let (g', m) := level cap p g in
             if sjoin cap g g' m then chain cap ps g' else None
  end.
Theorem chain_ok cap ps : forall h g g', valid h cap g -> chain cap ps g = Some g' ->
  valid (h + length ps) cap g'.
Proof.
  induction ps as [|p ps IH]; intros h g g' V C; cbn [chain] in C.
  - injection C as <-. now rewrite Nat.add_0_r.
  - destruct (level cap p g) as [g1 m] eqn:L.
    destruct (sjoin cap g g1 m) eqn:J; [|discriminate].
    cbn [length]. rewrite Nat.add_succ_r.
    exact (IH (S h) g1 g' (together_sorted _ _ _ _ _ V J) C).
Qed.
Print Assumptions chain_ok.
