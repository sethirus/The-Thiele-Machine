let verify path =
  let rows = Layer_table.load path (1 lsl 45) 1 in
  let values = Array.make 497 0 in
  for high = 1 to 31 do
    for low = 0 to high - 1 do
      let id = 1 + high * (high - 1) / 2 + low in
      values.(id) <- (1 lsl high) lor (if low = 0 then 0 else 1 lsl low)
    done
  done;
  let rank v =
    if v = 0 then 0 else
    let high = Layer_table.log2 v in
    let other = v lxor (1 lsl high) in
    1 + high * (high - 1) / 2 + Layer_table.log2 other
  in
  let find = function
    | [a; b; c; d; e] ->
      let bits = a lor b lor c lor d lor e in
      if bits land 1 <> 0 || bits lsr 32 <> 0 then rows.size else
      rows.find ((rank a lsl 36) lor (rank b lsl 27) lor (rank c lsl 18) lor
                 (rank d lsl 9) lor rank e)
    | _ -> rows.size
  in
  let row i =
    if i >= rows.size then ([], 105) else
    let key = rows.key i in
    let reg shift = values.((key lsr shift) land 511) in
    ([reg 36; reg 27; reg 18; reg 9; reg 0], rows.distance i 0)
  in
  if not (Checker.PairReduction.check_five rows.size row find) then
    failwith "five-register clock checker rejected the rows";
  Printf.printf "Accepted %d rows for the five-register clock through tick 104.\n%!" rows.size

let () =
  if Array.length Sys.argv <> 2 then failwith "usage: verify UNCOMPRESSED_CERTIFICATE";
  verify Sys.argv.(1)
