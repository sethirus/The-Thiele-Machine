(* Read the fixed-width table. Stem.check rechecks every returned row. *)
let () =
  let trial, width = match Sys.argv.(1) with
    | "1" -> Checker.Stem.OneMark, 52
    | "2" -> Checker.Stem.TwoMarks, 62
    | "residue" -> Checker.Stem.Residue, 22
    | _ -> failwith "expected one or two marks"
  in
  let channel = open_in_bin Sys.argv.(2) in
  let length = in_channel_length channel in
  let data = really_input_string channel length in
  close_in channel;
  if Sys.int_size < 63 || length mod 9 <> 0 then failwith "invalid stem table";
  let size = length / 9 in
  let row i =
    if i >= size then 0, 2 else
    let key = String.get_int64_le data (9 * i) in
    if key < 0L || key >= Int64.shift_left 1L width then failwith "invalid board";
    Int64.to_int key, Char.code data.[9 * i + 8]
  in
  let index = Hashtbl.create size in
  for i = 0 to size - 1 do Hashtbl.add index (fst (row i)) i done;
  let find key = Option.value ~default:size (Hashtbl.find_opt index key) in
  if not (Checker.Stem.check trial size row find) then failwith "unclosed stem invariant";
  Printf.printf "Coq checker accepted %d rows for %s.\n" size Sys.argv.(1)
