open Optimal

let usage = "optimal [--library NAME] [-l LIBRARY]... SOURCE [OUTPUT]"

let arguments () =
	let name = ref None and libraries = ref [] and files = ref [] in
	let stage = ref Fold.Full in
	let library value =
		if Option.is_some !name then raise (Arg.Bad "multiple library names");
		name := Some value
	in
	Arg.parse [
		"--fold", Arg.Symbol (["off"; "local"; "inline"; "fans"; "unfold"; "full"], (function
			| "off" -> stage := Fold.Off | "local" -> stage := Fold.Local
			| "fans" -> stage := Fold.Fans | "unfold" -> stage := Fold.Unfold
			| "inline" -> stage := Fold.Inline | _ -> stage := Fold.Full)), "Set executable graph reduction stage";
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
	let name = match !name with
		| None when Filename.check_suffix output ".olib" ->
			Some (Filename.remove_extension (Filename.basename source))
		| name -> name
	in
	name, List.rev !libraries, source, output, !stage

let imports source files items =
	let loaded = ref (List.map (fun file -> file, Artifact.load file) files) in
	let rec require from name =
		if not (List.exists (fun (_, (lib : Artifact.t)) -> lib.name = name) !loaded) then begin
			let file = Filename.concat (Filename.dirname from) (String.uncapitalize_ascii name ^ ".olib") in
			let lib = Artifact.load file in
			if lib.name <> name then Desugar.fail "%s contains %s, expected %s" file lib.name name;
			loaded := (file, lib) :: !loaded;
			dependencies (file, lib)
		end
	and dependencies (file, (lib : Artifact.t)) =
		List.iter (fun (name, _) -> require file name) lib.requires
	in
	let rec visit = function
		| Ast.Import name -> require source name
		| Module (_, expr) -> visit_module expr
		| _ -> ()
	and visit_module = function
		| Ast.Structure items -> List.iter visit items
		| Functor (_, _, expr) | Seal (expr, _) | Apply (expr, _) -> visit_module expr
		| Path _ -> ()
	in
	List.iter dependencies !loaded;
	List.iter visit items;
	Imports.create (List.map snd !loaded)

let () =
	let name, libraries, source, output, stage = arguments () in
	let current = ref source in
	try
		let text = In_channel.with_open_bin source In_channel.input_all in
		match name with
		| Some name ->
			let items = Lang.library text in
			let file = Filename.remove_extension source ^ ".opti" in
			if not (Sys.file_exists file) then Desugar.fail "missing required library signature: %s" file;
			current := file;
			let signature = Lang.signature (In_channel.with_open_bin file In_channel.input_all) in
			Artifact.save output (Package.library ~name ~signature_file:file ~signature (imports source libraries items) items)
		| None ->
			let program = Lang.parse text in
						Sine.save output (Compile.client ~stage (imports source libraries program.items) program)
	with
	| Lang.Error (position, message) ->
			Printf.eprintf "%s:%d:%d: %s\n" !current position.pos_lnum
				(position.pos_cnum - position.pos_bol + 1) message;
			exit 1
	| Desugar.Error message | Types.Error message | Sys_error message ->
			prerr_endline message;
			exit 1
