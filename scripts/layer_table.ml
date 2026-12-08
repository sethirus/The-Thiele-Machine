(* A lookup is a hint. The Coq checker checks its row number, key and label. *)
let read_uint input =
  let rec read shift value =
    let byte = input_byte input in
    let digit = byte land 127 in
    if shift >= Sys.int_size - 1 || digit > max_int lsr shift then
      failwith "integer overflow in certificate";
    let value = value lor (digit lsl shift) in
    if byte < 128 then value else read (shift + 7) value
  in
  read 0 0

type t = {size: int; key: int -> int; distance: int -> int -> int; find: int -> int}

let byte_log = Array.init 256 (fun n ->
  let rec count i x = if x < 2 then i else count (i + 1) (x lsr 1) in
  count 0 n)

let log2 x =
  let high, base = if x lsr 32 <> 0 then x lsr 32, 32 else x, 0 in
  let high, base = if high lsr 16 <> 0 then high lsr 16, base + 16 else high, base in
  if high lsr 8 <> 0 then base + 8 + byte_log.(high lsr 8) else base + byte_log.(high)

let load path bound columns =
  if Sys.int_size < 63 then failwith "64-bit OCaml required for packed keys";
  let input = open_in_bin path in
  let size = read_uint input in
  if size > Sys.max_array_length || size > Sys.max_string_length / columns then
    failwith "row count exceeds table capacity";
  let keys = Array.make size 0 and labels = Bytes.create (columns * size) in
  let previous = ref 0 in
  for i = 0 to size - 1 do
    let delta = read_uint input in
    if delta >= bound - !previous || (i > 0 && delta = 0) then
      failwith "invalid key order or width";
    previous := !previous + delta;
    keys.(i) <- !previous;
    really_input input labels (columns * i) columns
  done;
  (match input_char input with
   | _ -> failwith "unexpected data following the rows"
   | exception End_of_file -> close_in input);
  (* Store only row numbers in the index. The 97-million-row certificate
     shares its keys with this table instead of allocating a second copy. *)
  let rec capacity n = if size <= n - n / 4 then n else capacity (2 * n) in
  let slots = Array.make (capacity 2) 0 in
  let mask = Array.length slots - 1 in
  let rec probe x slot =
    let entry = slots.(slot) in
    if entry = 0 || keys.(entry - 1) = x then slot else probe x ((slot + 1) land mask)
  in
  let locate x = probe x ((Hashtbl.hash x) land mask) in
  Array.iteri (fun i x -> slots.(locate x) <- i + 1) keys;
  let find x = let entry = slots.(locate x) in if entry = 0 then size else entry - 1 in
  let key i = if i < size then keys.(i) else 0 in
  let distance i b = if i < size && b < columns then
    Char.code (Bytes.get labels (columns * i + b)) else 255 in
  {size; key; distance; find}
