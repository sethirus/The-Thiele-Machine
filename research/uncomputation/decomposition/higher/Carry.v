(** Try leaving the board alone or dropping a single penny. Once the
    strip is known to fit the free six-penny table we can stop reading. *)
From Coq Require Import List Arith Bool Lia.
Require Import ch22_toll LongBoard Shared SixStrip.
Import ListNotations TriangleFive.

Inductive change : bool -> list bool -> list bool -> Prop :=
| end_change a : change a [] []
| unchanged a x u v : change a u v -> change a (x::u) (x::v)
| drop u v : change false u v -> change true (true::u) (false::v).

Fixpoint inspect width (n:nat) room fresh src strip foot :=
 match src,strip,foot with
 | Leaf false,_,_ | _,Leaf true,_ | _,_,Leaf true => true
 | _,_,_ =>
   match width with
   | 0 => negb (reads 0 [] src) || reads 0 [] strip || reads 0 [] foot
   | S w =>
     let test r a b d :=
       inspect w (Nat.pred n) r a (edge b src)
         (if n then strip else edge d strip) (edge (if n then d else false) foot)
     in test room fresh false false &&
       match room with
       | 0 => true
       | S k => test k fresh true true && (negb fresh || test k false true false)
       end
   end
 end.
Fixpoint erase_head (n:nat) (xs:list bool) :=
 match xs with
 | []=>[]
 | b::ys=>(if n then b else false)::erase_head (Nat.pred n) ys
 end.
