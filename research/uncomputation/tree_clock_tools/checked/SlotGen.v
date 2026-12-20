(* Unverified generators for the clipped-peak lower calculation of
   slot_bound.cpp. Nothing here is trusted: SlotCheck tests every
   output with proved boolean checkers. *)
From Coq Require Import List PArith NArith Bool Arith.
Require Import ch22_tree_floors Fold.
Import ListNotations.

(* ---------- positive tries ---------- *)
Fixpoint tset {A} (t:table A) (p:positive) (v:A) : table A :=
  match t with
  | End => match p with
           | xH => Node (Some v) End End
           | xO i => Node None (tset End i v) End
           | xI i => Node None End (tset End i v)
           end
  | Node x l r => match p with
           | xH => Node (Some v) l r
           | xO i => Node x (tset l i v) r
           | xI i => Node x l (tset r i v)
           end
  end.
Fixpoint tupd {A} (t:table A) (p:positive) (f:option A -> A) : table A :=
  match t with
  | End => tset End p (f None)
  | Node x l r => match p with
           | xH => Node (Some (f x)) l r
           | xO i => Node x (tupd l i f) r
           | xI i => Node x l (tupd r i f)
           end
  end.
Fixpoint tfold {A B} (f:positive -> A -> B -> B) (t:table A) (acc:B) : B :=
  match t with
  | End => acc
  | Node x l r =>
      let acc := match x with Some a => f xH a acc | None => acc end in
      let acc := tfold (fun p => f (xO p)) l acc in
      tfold (fun p => f (xI p)) r acc
  end.
Fixpoint tmap {A B} (f:positive -> A -> B) (t:table A) : table B :=
  match t with
  | End => End
  | Node x l r => Node (match x with Some a => Some (f xH a) | None => None end)
                       (tmap (fun p => f (xO p)) l) (tmap (fun p => f (xI p)) r)
  end.
Definition getd {A} (t:table A) p (d:A) := match get t p with Some a => a | None => d end.
Definition tcount {A} (t:table A) : N := tfold (fun _ _ n => N.succ n) t 0%N.

(* ---------- ordered pairs of child cards ---------- *)
Definition cmap A := (table (table A) * table (table A))%type.
Definition cempty {A} : cmap A := (End, End).
Definition cget {A} (m:cmap A) (b:bool) i j :=
  match get (if b then snd m else fst m) i with Some r => get r j | None => None end.
Definition cset {A} (m:cmap A) (b:bool) i j (v:A) : cmap A :=
  let f := fun o => tset (match o with Some r => r | None => End end) j v in
  if b then (fst m, tupd (snd m) i f) else (tupd (fst m) i f, snd m).
Definition cfold {A B} (f:bool -> positive -> positive -> A -> B -> B) (m:cmap A) (acc:B) :=
  let acc := tfold (fun i r acc => tfold (fun j a acc => f false i j a acc) r acc) (fst m) acc in
  tfold (fun i r acc => tfold (fun j a acc => f true i j a acc) r acc) (snd m) acc.
Definition ccount {A} (m:cmap A) := cfold (fun _ _ _ _ n => N.succ n) m 0%N.

(* Each child card with its load, root bit and the loads of its exits. *)
Definition info := (nat * bool * list (positive * nat))%type.
Definition annotate (g:graph) : table info :=
  tmap (fun _ r => (used r, marked r,
    map (fun x => (x, match get g x with Some s => used s | None => 0 end)) (edges r))) g.

Definition cell := (bool * positive * positive)%type.
(* Neighbours of the sorted cell (b,i,j) within cap, as sorted cells. *)
Definition nfold {B} (cap:nat) (b:bool) (i j:positive) (x y:info)
  (f:bool -> positive -> positive -> nat -> B -> B) (acc:B) : B :=
  let '(ni, ri, ei) := x in let '(nj, rj, ej) := y in
  let base := one b in
  let acc := if ri && rj then
               let n := one (negb b) + ni + nj in
               if n <=? cap then f (negb b) i j n acc else acc
             else acc in
  let acc := fold_left (fun acc (e:positive*nat) => let (u, nu) := e in
               let n := base + nu + nj in
               if n <=? cap then (if Pos.leb u j then f b u j n acc else f b j u n acc)
               else acc) ei acc in
  if Pos.eqb i j then acc else
  fold_left (fun acc (e:positive*nat) => let (u, nu) := e in
               let n := base + ni + nu in
               if n <=? cap then (if Pos.leb i u then f b i u n acc else f b u i n acc)
               else acc) ej acc.

Definition zero_info : info := (0, false, []).
Definition cinfo (a:table info) i := getd a i zero_info.

(* Shortest arrival with unit steps from sources with given starting
   values, never exceeding budget. Values are distances plus one. *)
Definition grow_cell (a:table info) (cap budget:nat) (d1:positive)
  (st:cmap positive * list cell) (c:cell) :=
  let '(b, i, j) := c in
  nfold cap b i j (cinfo a i) (cinfo a j) (fun b' u v n st =>
    if n <=? budget then
      let '(vals, nxt) := st in
      match cget vals b' u v with
      | Some e => if Pos.ltb d1 e then (cset vals b' u v d1, (b',u,v)::nxt) else st
      | None => (cset vals b' u v d1, (b',u,v)::nxt)
      end
    else st) st.
Fixpoint sweep (a:table info) (cap budget:nat) (fuel:nat) (d:positive)
  (buckets:table (list cell)) (vals:cmap positive) : cmap positive :=
  match fuel with
  | O => vals
  | S fuel =>
    let d1 := Pos.succ d in
    match get buckets d with
    | None => sweep a cap budget fuel d1 buckets vals
    | Some cs =>
      let buckets := tset buckets d [] in
      let '(vals, nxt) := fold_left (fun st (c:cell) =>
          let '(b, i, j) := c in
          match cget (fst st) b i j with
          | Some e => if Pos.eqb e d then grow_cell a cap budget d1 st c else st
          | None => st
          end) cs (vals, []) in
      let buckets := match nxt with
                     | [] => buckets
                     | _ => tupd buckets d1 (fun o => match o with Some l => nxt ++ l | None => nxt end)
                     end in
      sweep a cap budget fuel d1 buckets vals
    end
  end.
Definition fuel := 2100.
Definition empty_cell : cell := (false, xH, xH).
Definition column a cap s : cmap positive :=
  sweep a cap s fuel xH (tset End xH [empty_cell]) (cset cempty false xH xH xH).

(* Refinement of classes by one column. Value zero (absent) keeps the
   class, so the result is the partition by equal value vectors. *)
Definition base_class (n:nat) (b:bool) := Pos.of_succ_nat (2*n + one b).
Definition refine_by (a:table info) (vals:cmap positive)
  (st:cmap positive * positive) : cmap positive * positive :=
  let '(cls, next, _) := cfold (fun b i j v (st:cmap positive * positive * table (table positive)) =>
      let '(cls, next, memo) := st in
      if (negb b && Pos.eqb i xH && Pos.eqb j xH) then st else
      let old := match cget cls b i j with
                 | Some c => c
                 | None => let '(ni,_,_) := cinfo a i in let '(nj,_,_) := cinfo a j in
                           base_class (one b + ni + nj) b
                 end in
      match get memo old with
      | Some row => match get row v with
                    | Some c => (cset cls b i j c, next, memo)
                    | None => (cset cls b i j next, Pos.succ next, tset memo old (tset row v next))
                    end
      | None => (cset cls b i j next, Pos.succ next, tset memo old (tset End v next))
      end) vals (fst st, snd st, End) in (cls, next).

(* refine(col, from, budget, cut) from slot_bound.cpp. *)
Record spec := Spec { from:nat; budget:nat; cut:nat }.
Definition load_of a (c:cell) := let '(b,i,j) := c in
  let '(ni,_,_) := cinfo a i in let '(nj,_,_) := cinfo a j in one b + ni + nj.
Definition seeded a cap (cols:list (nat * cmap positive)) (sp:spec) (all:cmap positive) :=
  let src := match sp.(from) with
             | O => None
             | f => match find (fun c => Nat.eqb (fst c) f) cols with
                    | Some (_, m) => Some m | None => None end
             end in
  let '(buckets, vals) := cfold (fun b i j _ (st:table (list cell) * cmap positive) =>
      if load_of a (b,i,j) <=? sp.(cut) then
        match sp.(from), src with
        | O, _ => let '(bk, vs) := st in
                  (tupd bk xH (fun o => match o with Some l => (b,i,j)::l | None => [(b,i,j)] end),
                   cset vs b i j xH)
        | _, Some m => match cget m b i j with
                       | Some d => let '(bk, vs) := st in
                         (tupd bk d (fun o => match o with Some l => (b,i,j)::l | None => [(b,i,j)] end),
                          cset vs b i j d)
                       | None => st
                       end
        | _, None => st
        end
      else st) all (End, cempty) in
  sweep a cap sp.(budget) fuel xH buckets vals.

Record plan := Plan { first:nat; extra:list spec }.
Fixpoint downto (s first:nat) : list nat :=
  match s with
  | O => []
  | S t => if s <? first then [] else s :: downto t first
  end.

(* Build the next level: cards and the sorted grid of child pairs. *)
Definition level (cap:nat) (p:plan) (g:graph) : graph * cmap positive :=
  let a := annotate g in
  let '(cls, next, cols) := fold_left (fun (st:cmap positive * positive * list (nat * cmap positive)) s =>
      let '(cls, next, cols) := st in
      let m := column a cap s in
      let '(cls, next) := refine_by a m (cls, next) in
      (cls, next, if (Nat.eqb s 9 || Nat.eqb s 10 || Nat.eqb s 11) then (s, m)::cols else cols))
    (downto cap p.(first)) (cempty, 64%positive, []) in
  let all := match find (fun c => Nat.eqb (fst c) cap) cols with Some (_, m) => m | None => cls end in
  let '(cls, _) := fold_left (fun st sp => refine_by a (seeded a cap cols sp cls) st)
                     p.(extra) (cls, next) in
  let cls := cset cls false xH xH xH in
  (* Renumber the cards 1, 2, 3, ... with the empty card first. *)
  let '(cls, _, _) := cfold (fun b i j c (st:cmap positive * positive * table positive) =>
      let '(acc, next, memo) := st in
      match get memo c with
      | Some c' => (cset acc b i j c', next, memo)
      | None => (cset acc b i j next, Pos.succ next, tset memo c next)
      end) cls (cempty, 2%positive, tset End xH xH) in
  let arcs := cfold (fun b i j c (arcs:table (nat * bool * table unit)) =>
      let x := cinfo a i in let y := cinfo a j in
      let '(ni,_,_) := x in let '(nj,_,_) := y in
      let start := match get arcs c with Some e => e | None => (one b + ni + nj, b, End) end in
      let '(n, r, set) := start in
      let set := nfold cap b i j x y (fun b' u v _ set =>
          match cget cls b' u v with
          | Some d => match get set d with Some _ => set | None => tset set d tt end
          | None => set
          end) set in
      tset arcs c (n, r, set)) cls End in
  (tmap (fun _ (e:nat * bool * table unit) => let '(n, r, set) := e in
          Row n r (tfold (fun d _ l => d :: l) set [])) arcs, cls).

(* ---------- clipped peak offers ---------- *)
Definition mx (a b:nat) := if a <=? b then b else a.
Fixpoint dom (p q:list nat) : bool :=
  match p, q with
  | [], _ => true
  | a::p, b::q => (a <=? b) && dom p q
  | _::_, [] => false
  end.
(* New word at load n: min(n,k) live entries, each the larger of the
   old entry (zero if absent), the load and the floor d. *)
Fixpoint live (n d:nat) (p:list nat) (cnt:nat) : list nat :=
  match cnt with
  | O => []
  | S c => match p with
           | x::p' => mx (mx x n) d :: live n d p' c
           | [] => mx n d :: live n d [] c
           end
  end.
Definition annotated := table (list (positive * nat)).
Definition annot (g:graph) : annotated :=
  tmap (fun _ r => map (fun x => (x, match get g x with Some s => used s | None => 0 end)) (edges r)) g.
Definition offer := (N * list nat)%type.
Definition expand_card k d (an:annotated) (t:N) (i:positive)
  (st:table (list (list nat)) * table (list (list nat)) * table (list offer) * list positive) :=
  let '(low, pend, paths, later) := st in
  let now := getd pend i [] in
  let paths := tupd paths i (fun o => rev_append (map (fun p => (t, p)) now)
                                       (match o with Some l => l | None => [] end)) in
  let pend := tset pend i [] in
  let '(low, pend, later) := fold_left (fun st (e:positive*nat) =>
      let (j, nj) := e in
      match nj with
      | O => st
      | _ =>
        let '(low, pend, later) := st in
        let v := getd low j [] in
        let nx := getd pend j [] in
        let was := match nx with [] => true | _ => false end in
        let cnt := Nat.min nj k in
        let '(v, nx) := fold_left (fun (vn:list (list nat) * list (list nat)) q =>
            let '(v, nx) := vn in
            let q' := live nj d q cnt in
            if existsb (fun p => dom p q') v then vn
            else (q' :: filter (fun p => negb (dom q' p)) v,
                  q' :: filter (fun p => negb (dom q' p)) nx)) now (v, nx) in
        let later := match was, nx with true, _::_ => j :: later | _, _ => later end in
        (tset low j v, tset pend j nx, later)
      end) (getd an i []) (low, pend, later) in
  (low, pend, paths, later).
Fixpoint layers k d an (f:nat) (t:N) (layer:list positive) low pend paths : table (list offer) :=
  match f with
  | O => paths
  | S f => match layer with
           | [] => paths
           | _ => let '(low, pend, paths, later) :=
                    fold_left (fun st i => expand_card k d an t i st) layer (low, pend, paths, []) in
                  layers k d an f (N.succ t) later low pend paths
           end
  end.
(* Offers in increasing order of time at every card. *)
Definition gen_offers (s k:nat) (g:graph) : table (list offer) :=
  let d := s - 1 - k in
  tmap (fun _ l => rev l)
    (layers k d (annot g) fuel 0%N [xH] (tset End xH [[]]) (tset End xH [[]]) (tset End xH [])).
Definition offer_count (o:table (list offer)) : N :=
  tfold (fun _ l n => (n + N.of_nat (length l))%N) o 0%N.
