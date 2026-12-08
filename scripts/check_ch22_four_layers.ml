(* The only proposition checked is fixed by ClockLayers.check_four in Coq.
   This reader supplies the finite row function and a lookup hint. The
   extracted checker compares every returned board and verifies its label. *)
let verify path =
  let rows = Layer_table.load path (1 lsl 60) 1 in
  let find = function
    | [a;b;c;d] when (a lor b lor c lor d) land 1 = 0 &&
                       (a lor b lor c lor d) < 65536 ->
      let key = ((a lsr 1) lsl 45) lor ((b lsr 1) lsl 30) lor
                ((c lsr 1) lsl 15) lor (d lsr 1) in
      rows.find key
    | _ -> rows.size
  in
  let row i =
    if i >= rows.size then ([], 38) else
    let key = rows.key i in
    let reg shift = ((key lsr shift) land 32767) lsl 1 in
    ([reg 45; reg 30; reg 15; reg 0], rows.distance i 0)
  in
  if not (Checker.ClockLayers.check_four rows.size row find) then
    failwith "Coq-extracted clock checker rejected the rows";
  Printf.printf "Accepted %d rows. Four registers, answers 11-15: 20 24 28 32 38 ticks.\n" rows.size

let () =
  if Array.length Sys.argv <> 2 then failwith "usage: check_four UNCOMPRESSED_CERTIFICATE";
  verify Sys.argv.(1)
