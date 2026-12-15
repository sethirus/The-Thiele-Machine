(* Exact column recurrence. A column specifies both bit tables in every pass.
   A profile stores whole pass maps, not just their values on a single start. *)
From Coq Require Import List Bool PeanoNat Lia.
Import ListNotations.

Definition effect := list (list nat).
Definition column := (effect * effect)%type.
Definition pick (c : column) (b : bool) := if b then snd c else fst c.
Definition append_maps (u v : effect) : effect :=
  map (fun p => map (fun i => nth i (snd p) 0) (fst p)) (combine u v).
Definition advance u c b := append_maps u (pick c b).
Definition finish (u : effect) := fold_left (fun q f => nth q f 0) u 0.
Definition same := list_eq_dec (list_eq_dec Nat.eq_dec).
Definition others (z : effect) (us : list effect) c :=
  nodup same (map (fun u => advance u c false) us ++
              map (fun u => advance u c true) (z::us)).

Fixpoint read (p : list column) (u : effect) (x : list bool) : effect :=
  match p,x with
  | c::t, b::l => read t (advance u c b) l
  | _,_ => u
  end.
Definition final p u x := finish (read p u x).
Definition zero (p : list column) u := final p u (repeat false (length p)).
Definition different p u v x := final p v x <> zero p u.
Definition good p z us :=
  (forall x, length x = length p -> In true x -> different p z z x) /\
  (forall v, In v us -> forall x, length x = length p -> different p z v x).

Lemma in_others v z us c :
  In v (others z us c) <->
  (exists u, In u us /\ advance u c false = v) \/
  (exists u, In u (z::us) /\ advance u c true = v).
Proof. unfold others. rewrite nodup_In, in_app_iff, !in_map_iff. firstorder. Qed.

Theorem one_column c p z us :
  good (c::p) z us <-> good p (advance z c false) (others z us c).
Proof.
  unfold good. split; intros [A B]; split.
  - intros x L T. apply (A (false::x)); simpl; auto.
  - intros v M x L. apply in_others in M.
    destruct M as [[u [U <-]]|[u [[<-|U] <-]]].
    + apply (B u U (false::x)). simpl; auto.
    + apply (A (true::x)); simpl; auto.
    + apply (B u U (true::x)). simpl; auto.
  - intros [|b x] L T; [discriminate|]. simpl in L,T. destruct b.
    + apply (B (advance z c true)); [apply in_others; right; exists z; auto using in_eq|lia].
    + apply (A x); [lia|]. destruct T; congruence.
  - intros v V [|b x] L; [discriminate|]. simpl in L.
    apply (B (advance v c b)); [apply in_others|lia].
    destruct b; [right|left]; exists v; auto using in_cons.
Qed.

Definition separated z us :=
  negb (existsb (fun u => Nat.eqb (finish u) (finish z)) us).

Lemma terminal z us : separated z us = true <-> good [] z us.
Proof.
  unfold separated, good. rewrite negb_true_iff. split.
  - intros H. split.
    + intros [|b x]; simpl; [tauto|discriminate].
    + intros v V [|b x] L E; [|discriminate].
      assert (existsb (fun u => Nat.eqb (finish u) (finish z)) us = true).
      { apply existsb_exists. exists v. split; [assumption|now apply Nat.eqb_eq]. }
      congruence.
  - intros [_ H]. destruct (existsb _ us) eqn:E; [|reflexivity].
    apply existsb_exists in E. destruct E as [v [V K]]. apply Nat.eqb_eq in K.
    exfalso. exact (H v V [] eq_refl K).
Qed.

Section Search.
Variable alphabet : list column.
Variable factor : column -> nat.
Hypothesis positive : forall c, In c alphabet -> 0 < factor c.

Fixpoint product (p : list column) :=
  match p with [] => 1 | c::t => factor c * product t end.
Fixpoint possible n z us budget :=
  match n with
  | 0 => (1 <=? budget) && separated z us
  | S k => existsb (fun c => possible k (advance z c false) (others z us c)
                                      (budget / factor c)) alphabet
  end.

Theorem exact n z us budget :
  possible n z us budget = true <->
  exists p, length p = n /\ Forall (fun c => In c alphabet) p /\
            product p <= budget /\ good p z us.
Proof.
  revert z us budget. induction n; intros z us budget.
  - cbn [possible]. rewrite andb_true_iff, Nat.leb_le, terminal. split.
    + intros [B G]. exists []. repeat split; auto; try apply G.
    + intros [[|c p] [L [_ [B G]]]]; [auto|discriminate].
  - cbn [possible]. rewrite existsb_exists. split.
    + intros [c [C Q]]. apply IHn in Q. destruct Q as [p [L [P [B G]]]].
      exists (c::p). split; [simpl;lia|]. split; [constructor; assumption|]. split.
      * cbn [product]. specialize (positive c C). pose proof (Nat.div_mod budget (factor c) ltac:(lia)). nia.
      * now apply one_column.
    + intros [[|c p] [L [H [B G]]]]; [discriminate|].
      inversion H as [|? ? C P]; subst. exists c. split; [exact C|].
      apply IHn. exists p. split; [simpl in L; lia|]. split; [exact P|]. split.
      * apply Nat.div_le_lower_bound; [specialize (positive c C); lia|exact B].
      * now apply one_column.
Qed.
End Search.

Fixpoint words {A : Type} (alphabet : list A) (n : nat) : list (list A) :=
  match n with
  | 0 => [[]]
  | S k => flat_map (fun a => map (cons a) (words alphabet k)) alphabet
  end.
Lemma words_spec {A : Type} (a : list A) n l :
  In l (words a n) <-> length l = n /\ Forall (fun x => In x a) l.
Proof.
  revert l. induction n; intros [|x l].
  - simpl; intuition.
  - simpl; split; [intros [E|F]; [discriminate|contradiction]|intros [E _]; discriminate].
  - cbn [words]. rewrite in_flat_map. split; [|intros [E _];discriminate].
    intros [y [_ M]]. apply in_map_iff in M. destruct M as [u [E _]]. discriminate.
  - cbn [words]. rewrite in_flat_map. split.
    + intros [y [Y M]]. apply in_map_iff in M. destruct M as [u [E U]].
      inversion E; subst. apply IHn in U. destruct U. split; [simpl;lia|constructor;auto].
    + intros [L F]. inversion F; subst. exists x. split; [assumption|].
      apply in_map_iff. exists l. split; [reflexivity|]. apply IHn. simpl in L; auto.
Qed.

Definition columns w r :=
  let maps := words (words (seq 0 w) w) r in list_prod maps maps.
Definition legal w r (v : effect) :=
  length v = r /\ Forall (fun f => length f = w /\ Forall (fun q => q<w) f) v.
Lemma maps_spec w r v :
  In v (words (words (seq 0 w) w) r) <-> legal w r v.
Proof.
  unfold legal. rewrite words_spec, !Forall_forall.
  assert (H : forall f, In f (words (seq 0 w) w) <->
              length f = w /\ Forall (fun q => q<w) f).
  { intro f. rewrite words_spec, !Forall_forall. split; intros [L A]; split; auto.
    - intros x X. specialize (A x X). apply in_seq in A; lia.
    - intros x X. specialize (A x X). apply in_seq; lia. }
  firstorder.
Qed.
Lemma columns_spec w r c :
  In c (columns w r) <-> legal w r (fst c) /\ legal w r (snd c).
Proof.
  destruct c as [u v]. unfold columns. rewrite in_prod_iff, !maps_spec. reflexivity.
Qed.

Definition biggest w f :=
  fold_right Nat.max 0 (map (fun q => count_occ Nat.eq_dec f q) (seq 0 w)).
Definition price w (c : column) :=
  fold_right Nat.mul 1
    (map (fun fg => Nat.max 1 (Nat.max (biggest w (fst fg)) (biggest w (snd fg))))
         (combine (fst c) (snd c))).
Lemma positive_price w c : 0 < price w c.
Proof. unfold price. induction (combine (fst c) (snd c)); [simpl;lia|].
  cbn [map fold_right]. apply Nat.mul_pos_pos; lia.
Qed.

Definition start w r := repeat (seq 0 w) r.
Definition recognizes w r p :=
  forall x, length x = length p -> In true x ->
    final p (start w r) x <> zero p (start w r).
Theorem sharp w r n b :
  possible (columns w r) (price w) n (start w r) [] b = true <->
  exists p, length p = n /\
            Forall (fun c => legal w r (fst c) /\ legal w r (snd c)) p /\
            product (price w) p <= b /\ recognizes w r p.
Proof.
  rewrite exact by (intros;apply positive_price).
  unfold recognizes,good,different.
  split; intros [p [L [A [B G]]]]; exists p; split; [exact L| |exact L|].
  - split; [|tauto]. apply Forall_forall. intros c C. apply columns_spec.
    now apply Forall_forall with (x:=c) in A.
  - split; [|split; [exact B|split; [exact G|intros v F; contradiction]]].
    apply Forall_forall. intros c C. apply columns_spec.
    now apply Forall_forall with (x:=c) in A.
Qed.

(* Run the same columns one pass at a time, without a summary. *)
Definition table_at (u : effect) j q := nth q (nth j u []) 0.
Fixpoint walk (p : list column) (x : list bool) j q :=
  match p,x with
  | c::t,b::l => walk t l j (table_at (pick c b) j q)
  | _,_ => q
  end.
Definition serial p x r :=
  fold_left (fun q j => walk p x j q) (seq 0 r) 0.

Lemma nth_map A B (f : A -> B) l i d e :
  i < length l -> nth i (map f l) e = f (nth i l d).
Proof.
  intro I. rewrite (@nth_indep B (map f l) i e (f d)) by (rewrite map_length; assumption).
  apply map_nth.
Qed.
Lemma legal_at w r u j : legal w r u -> j<r ->
  length (nth j u []) = w /\ Forall (fun q=>q<w) (nth j u []).
Proof. intros [L H] J. rewrite Forall_forall in H. apply H,nth_In. lia. Qed.

Lemma append_step w r u v : legal w r u -> legal w r v ->
  legal w r (append_maps u v) /\
  forall j q, j<r -> q<w ->
    table_at (append_maps u v) j q = table_at v j (table_at u j q).
Proof.
  intros U V. pose proof (proj1 U) as A. pose proof (proj1 V) as B.
  assert (L : length (combine u v) = r) by (rewrite combine_length; lia).
  unfold append_maps. split.
  - split; [rewrite map_length; auto|].
    rewrite Forall_nth. intros j d J. rewrite map_length,L in J.
    rewrite nth_map with (d:=([],[])) by lia. rewrite combine_nth by lia.
    cbn [fst snd]. destruct (legal_at w r u j U J) as [K M].
    destruct (legal_at w r v j V J) as [P Q].
    split; [rewrite map_length; auto|].
    rewrite Forall_forall. intros y Y. apply in_map_iff in Y.
    destruct Y as [q [<- E]]. rewrite Forall_forall in M,Q.
    apply Q,nth_In. rewrite P. now apply M.
  - intros j q J H. unfold table_at.
    rewrite nth_map with (d:=([],[])) by lia. rewrite combine_nth by lia.
    cbn [fst snd]. rewrite nth_map with (d:=0); [reflexivity|].
    now rewrite (proj1 (legal_at w r u j U J)).
Qed.

Lemma read_walk w r p :
  Forall (fun c => legal w r (fst c) /\ legal w r (snd c)) p ->
  forall x u, legal w r u ->
  legal w r (read p u x) /\
  forall j q, j<r -> q<w -> table_at (read p u x) j q = walk p x j (table_at u j q).
Proof.
  induction 1 as [|c p [A B] P IH]; intros x u U.
  - split; auto.
  - destruct x as [|b x]; [split; auto|]. cbn [read walk].
    destruct (append_step w r u (pick c b) U) as [V E]; [destruct b; auto|].
    destruct (IH x (advance u c b) V) as [G H]. split; [exact G|].
    intros j q J Q. rewrite H by auto. unfold advance. now rewrite E.
Qed.

Lemma read_all w p x u :
  Forall (fun f => length f = w /\ Forall (fun q => q<w) f) u ->
  forall offset q, q<w ->
  (forall j y, j<length u -> y<w -> table_at u j y = walk p x (offset+j) y) ->
  fold_left (fun q f => nth q f 0) u q =
  fold_left (fun q j => walk p x j q) (seq offset (length u)) q.
Proof.
  induction 1 as [|f u [L M] U IH]; intros offset q Q E; [reflexivity|].
  cbn [length seq fold_left].
  pose proof (E 0 q (Nat.lt_0_succ _) Q) as H. rewrite Nat.add_0_r in H.
  change (nth q f 0 = walk p x offset q) in H. rewrite <- H. apply IH.
  - rewrite Forall_forall in M. apply M,nth_In; lia.
  - intros j y J Y. replace (S offset + j) with (offset + S j) by lia.
    apply (E (S j) y); simpl; lia.
Qed.

Theorem actual_passes w r p x :
  0<w -> Forall (fun c => legal w r (fst c) /\ legal w r (snd c)) p ->
  final p (start w r) x = serial p x r.
Proof.
  intros W P.
  assert (I : legal w r (start w r)).
  { unfold start. split; [apply repeat_length|].
    apply Forall_forall. intros f F. apply repeat_spec in F. subst.
    split; [apply seq_length|]. apply Forall_forall. intros q Q. apply in_seq in Q. lia. }
  destruct (read_walk w r p P x (start w r) I) as [[L G] E].
  unfold final,finish,serial. rewrite <- L at 2.
  apply read_all with (w:=w); [exact G|assumption|].
  intros j y J Y. rewrite L in J. rewrite E by auto. unfold table_at,start.
  rewrite (@nth_indep _ (repeat (seq 0 w) r) j [] (seq 0 w)) by (rewrite repeat_length; assumption).
  rewrite nth_repeat,seq_nth by assumption. reflexivity.
Qed.

Definition or_result (p : list column) r :=
  forall x y, length x = length p -> length y = length p ->
  In true x -> ~ In true y -> serial p x r <> serial p y r.

Lemma only_zeros (y : list bool) : ~ In true y -> y = repeat false (length y).
Proof.
  induction y as [|[|] y H]; simpl; intros N; [reflexivity|tauto|].
  f_equal. apply H. tauto.
Qed.

Theorem exact_scan w r n b : 0<w ->
  (possible (columns w r) (price w) n (start w r) [] b = true <->
  exists p, length p = n /\
            Forall (fun c => legal w r (fst c) /\ legal w r (snd c)) p /\
            product (price w) p <= b /\ or_result p r).
Proof.
  intro W. rewrite sharp.
  split; intros [p [L [P [B H]]]]; exists p; split; [exact L| |exact L|];
    split; [exact P| |exact P|]; split; [exact B| |exact B|].
  - intros x y X Y T F. specialize (H x X T). unfold zero in H.
    rewrite (only_zeros y F),Y. now rewrite !actual_passes in H by auto.
  - intros x X T. unfold zero. rewrite !actual_passes by auto.
    apply H; auto using repeat_length. intro G. apply repeat_spec in G. discriminate.
Qed.
Print Assumptions exact_scan.

Require Import UniversalCertificationCost.
(* Pair a column with the input bit actually supplied to that column.
   The reading is the final decision. Charge a tick per column. *)
Definition scanner : CertificationSystem.
Proof.
  refine (mk_cert_system effect (column * bool)
    (fun u i => advance u (fst i) (snd i)) (fun _ => 1)
    (fun u => negb (Nat.eqb (finish u) 0)) _). auto.
Defined.
Theorem compiled_scan p u x :
  cs_run scanner (combine p x) u = read p u x /\
  cs_total_cost scanner (combine p x) = Nat.min (length p) (length x).
Proof.
  revert x u. induction p as [|c p IH]; intros [|b x] u; simpl; auto.
  destruct (IH x (advance u c b)) as [E L]. now rewrite E,L.
Qed.
