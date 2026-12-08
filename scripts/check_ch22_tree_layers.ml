let verify mode path =
  let height, columns, check =
    match mode with
    | "7" | "8" | "9" -> 5, 4, Checker.TreeLayers.check_height_five (int_of_string mode)
    | "pace4" -> 4, 5, Checker.TreeLayers.check_small_pace 4
    | "pace5" -> 5, 13, Checker.TreeLayers.check_small_pace 5
    | _ -> failwith "expected 7, 8, 9, pace4 or pace5"
  in
  let rows = Layer_table.load path (Checker.TreeLayers.base height) columns in
  if not (check rows.size rows.key rows.distance rows.find) then
    failwith "tree checker rejected certificate";
  Printf.printf "Accepted %d rows for tree certificate %s.\n%!" rows.size mode

let () =
  if Array.length Sys.argv <> 3 then failwith "usage: verify CASE UNCOMPRESSED_CERTIFICATE";
  verify Sys.argv.(1) Sys.argv.(2)
