open Optimal

let usage = "optimal [--library NAME] [-l LIBRARY]... SOURCE [OUTPUT]"

let arguments () =
	let name = ref None and libraries = ref [] and files = ref [] in
	let library value =
		if Option.is_some !name then raise (Arg.Bad "multiple library names");
		name := Some value
	in
	Arg.parse [
		"--library", Arg.String library, "NAME compile a library instead of an executable";
		"-l", Arg.String (fun path -> libraries := path :: !libraries), "FILE link a compiled library"
	] (fun path -> files := path :: !files) usage;
	let source, output = match List.rev !files with
		| [source; output] -> source, output
		| [source] ->
				let base = if Filename.check_suffix source ".opt" then Filename.chop_suffix source ".opt" else source in
				source, base ^ (if Option.is_some !name then ".olib" else ".sine")
		| _ -> prerr_endline usage; exit 2
	in
	!name, List.rev !libraries, source, output

let () =
	let name, libraries, source, output = arguments () in
	try
		let imports = Imports.create (List.map Artifact.load libraries) in
		let text = In_channel.with_open_bin source In_channel.input_all in
		match name with
		| Some name -> Artifact.save output (Package.library ~name imports (Lang.library text))
		| None -> Sine.save output (Compile.client imports (Lang.parse text))
	with
	| Lang.Error (position, message) ->
			Printf.eprintf "%s:%d:%d: %s\n" source position.pos_lnum
				(position.pos_cnum - position.pos_bol + 1) message;
			exit 1
	| Desugar.Error message | Types.Error message | Sys_error message ->
			prerr_endline message;
			exit 1
