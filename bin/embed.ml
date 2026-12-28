let () =
  print_endline "let sources = [";
  Array.iteri (fun index file ->
    if index > 0 then begin
      let folder = Filename.basename (Filename.dirname file) in
      let path = Filename.concat folder (Filename.basename file) in
      let contents = In_channel.with_open_bin file In_channel.input_all in
      Printf.printf "  %S, %S;\n" path contents
    end) Sys.argv;
  print_endline "]"