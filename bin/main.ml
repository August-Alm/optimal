open Optimal

let () =
	match Sys.argv with
	| [| _; source |] | [| _; source; _ |] ->
		let output =
			if Array.length Sys.argv = 3 then Sys.argv.(2)
			else if Filename.check_suffix source ".opt" then Filename.chop_suffix source ".opt" ^ ".sine"
			else source ^ ".sine"
		in
			(try
				 let program = In_channel.with_open_bin source In_channel.input_all
					 |> Lang.parse |> Desugar.program in
				 let image = Compile.executable program in
				 Sine.save output image
			 with
			 | Lang.Error (position, message) ->
					 Printf.eprintf "%s:%d:%d: %s\n" source position.pos_lnum
						 (position.pos_cnum - position.pos_bol + 1) message;
					 exit 1
			 | Desugar.Error message | Types.Error message | Sys_error message ->
					 prerr_endline message;
					 exit 1)
	| _ -> prerr_endline "usage: optimal SOURCE [IMAGE]"; exit 2
