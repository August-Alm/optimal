open Optimal

let usage = "optimal [--native [--report] | --library NAME] [-l LIBRARY]... SOURCE [OUTPUT]"

let arguments () =
	let name = ref None and libraries = ref [] and files = ref [] in
	let stage = ref Fold.Full in
	let native = ref false in
	let report = ref false in
	let library value =
		if Option.is_some !name then raise (Arg.Bad "multiple library names");
		name := Some value
	in
	Arg.parse [
		"--native", Arg.Set native, "Build a standalone executable with native scalar functions";
		"--report", Arg.Set report, "Show native signatures and graph fallback reasons (requires --native)";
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
				source, base ^ (if !native then ".exe" else if Option.is_some !name then ".olib" else ".sine")
		| _ -> prerr_endline usage; exit 2
	in
	let name = match !name with
		| None when Filename.check_suffix output ".olib" ->
			Some (Filename.remove_extension (Filename.basename source))
		| name -> name
	in
	if !native && Option.is_some name then (prerr_endline "--native cannot build a library"; exit 2);
	if !report && not !native then (prerr_endline "--report requires --native"; exit 2);
	name, List.rev !libraries, source, output, !stage, !native, !report

let print_report rows =
	let rec io_result = function
		| Core.Arr (_, result) | Pi (_, _, _, result) -> io_result result
		| Data ("Io.t", _) -> true
		| _ -> false in
	let section title select =
		Printf.eprintf "%s:\n" title;
		List.iter (fun (name, ty, reason) ->
			if select reason then
				let detail = match reason, ty with
				| None, _ -> Core.show_type ty
				| Some _, _ when io_result ty -> "IO"
				| Some reason, _ -> reason in
				Printf.eprintf "  %-20s %s\n" name detail) rows in
	section "Native" Option.is_none;
	section "Graph" Option.is_some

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
	let name, libraries, source, output, stage, native, show_report = arguments () in
	let files = Hashtbl.create 2 in
	let read file =
		let text = In_channel.with_open_bin file In_channel.input_all in
		Hashtbl.replace files file text;
		text in
	let show reports =
		prerr_endline (Information.render_all ~source:(Hashtbl.find_opt files) reports);
		exit 1 in
	let compile () =
		let text = read source in
		match name with
		| Some name ->
			let items = Lang.library text in
			let file = Filename.remove_extension source ^ ".opti" in
			if not (Sys.file_exists file) then Desugar.fail "missing required library signature: %s" file;
				let signature = Source.in_file file (fun () -> Lang.signature (read file)) in
			Artifact.save output (Package.library ~name ~signature_file:file ~signature (imports source libraries items) items)
		| None ->
			let program = Lang.parse text in
			let imports = imports source libraries program.items in
			if native then begin
				let loops = Hashtbl.create 8 in
				let rows = ref [] in
				let report = if show_report then Some (fun name ty reason ->
					rows := (name, ty, reason) :: !rows) else None in
				let image = Compile.client ~stage ~loops ?report imports program in
				Native.build source output loops image;
				if show_report then print_report (List.rev !rows)
			end else Sine.save output (Compile.client ~stage imports program)
	in
	try match Source.check source compile with
	| Ok () -> ()
	| Error reports -> show reports
	with
	| Unix.Unix_error (error, operation, path) ->
			show [Information.make ~code:"E0121" (Printf.sprintf "%s %s: %s" operation path (Unix.error_message error))]
	| Sys_error message -> show [Information.make ~code:"E0121" message]
