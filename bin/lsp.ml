let receive () =
  let rec headers length =
    match String.trim (input_line stdin) with
    | "" -> (match length with
        | Some size when size >= 0 && size <= 64 * 1024 * 1024 -> really_input_string stdin size
        | _ -> failwith "Invalid Content-Length")
    | line ->
        match String.split_on_char ':' line with
        | [key; value] when String.lowercase_ascii key = "content-length" ->
            headers (int_of_string_opt (String.trim value))
        | _ -> headers length in
  headers None

let send message =
  let body = Yojson.Safe.to_string message in
  Printf.printf "Content-Length: %d\r\n\r\n%s%!" (String.length body) body

let () =
  let directories = ref [] in
  Arg.parse ["-I", Arg.String (fun dir -> directories := dir :: !directories), "DIR search for compiled libraries"]
    (fun arg -> raise (Arg.Bad arg)) "optml-lsp [-I DIR]...";
  let state = Language_server.create (List.rev !directories) in
  set_binary_mode_in stdin true;
  set_binary_mode_out stdout true;
  try while true do
    let body = receive () in
    try List.iter send (Language_server.handle state (Yojson.Safe.from_string body)) with
    | Yojson.Json_error _ -> send (`Assoc ["jsonrpc", `String "2.0"; "id", `Null;
        "error", `Assoc ["code", `Int (-32700); "message", `String "Parse error"]])
  done with End_of_file -> exit (if state.shutdown then 0 else 1)