open Optimal.Types
open Optimal.Terms

let bit = Data (0, [])
let list_of element = Data (1, [element])
let bits = list_of bit
let decls = [
	{ arity = 0; constructors = [[]; []] };
	{ arity = 1; constructors = [[]; [Param 0; list_of (Param 0)]] };
]
let off = Con (0, [], 0, [])
let on = Con (0, [], 1, [])
let nil = Con (1, [bit], 0, [])
let cons head tail = Con (1, [bit], 1, [head; tail])
let group arity signature body = { arity; members = [{ signature; body }] }
let identity = group 1 (Arr (Param 0, Param 0)) (Lam (None, Param 0, Var (0, None)))
let last = group 0 (Arr (bits, bit))
		(Lam (None, bits, CasesOnData (Var (0, None), bit, [off;
			CasesOnData (Var (0, None), bit, [Var (1, None); App (Recur 0, Var (2, None))], 1)], 1)))

let () =
	let library = [last; identity] in
	let main = Bind (None, bits, cons off (cons on nil),
			App (Ref (1, 0, [bit]), App (Ref (0, 0, []), Var (0, None)))) in
	let table, result = admit decls library main bit in
	assert (table_ok decls table && fits table [] bit result);
	assert (rank table result = 0);
	assert (observe ~fuel:100 library main = Some (Node (0, 1, [])));
	assert (not (admits decls [] (cons off off) bits));
	assert (not (admits decls [] (CasesOnData (off, bit, [off], 0)) bit));
	assert (not (admits decls [] (CasesOnData (off, bit, [off; Var (0, None)], 0)) bit));
	assert (not (admits decls [] (Con (0, [], -1, [])) bit))

let () =
	let param = Param 0 in
	let fn = Arr (param, param) in
	let signature = Arr (param, fn) in
	let capture = Lam (None, param, Bind (None, fn, Lam (None, param, Var (1, None)), Var (0, None))) in
	let impossible = group 1 signature capture in
	let direct = group 1 signature (Lam (None, param, Lam (None, param, Var (1, None)))) in
	let target = Arr (bit, Arr (bit, bit)) in
	assert (admits decls [impossible] off bit);
	assert (not (admits decls [impossible] (Ref (0, 0, [bit])) target));
	assert (admits decls [direct] (Ref (0, 0, [bit])) target);
	assert (admits decls [] (Lam (None, bit, Bind (None, Arr (bit, bit), Lam (None, bit, Var (1, None)), Var (0, None)))) target);
	let bad = { arity = 0; members = [{ signature = bit; body = off };
																		 { signature = bit; body = Var (0, None) }] } in
	assert (not (admits decls [bad] (Ref (0, 0, [])) bit));
	let forward = group 0 bit (App (Ref (0, 0, [bit]), on)) in
	assert (admits decls [forward; identity] (Ref (0, 0, [])) bit);
	assert (observe ~fuel:10 [forward; identity] (Ref (0, 0, [])) = Some (Node (0, 1, [])))

let () =
	let fn = Arr (bit, bit) in
	let id = Lam (None, bit, Var (0, None)) in
	let high = CasesOnData (off, fn, [id; id], 0) in
	assert (admits decls [] high fn);
	let mono = group 0 fn id in
	let imported = Ref (0, 0, []) in
	let distinct = CasesOnData (App (imported, off), fn, [imported; imported], 0) in
	assert (admits decls [mono] distinct fn);
	let shared = Bind (None, fn, imported, CasesOnData (App (Var (0, None), off), fn, [Var (0, None); Var (0, None)], 0)) in
	assert (not (admits decls [mono] shared fn));
	let padded = group 0 (Arr (fn, fn))
			(Lam (None, fn, Bind (None, Arr (fn, fn), Lam (None, fn, Var (1, None)), Var (1, None)))) in
	let table, result = admit decls [padded] imported (Arr (fn, fn)) in
	assert (table_ok decls table);
	(match result with
	 | Ranked.Arr (Ranked.Arr (_, _, 1), _, _) -> ()
	 | _ -> assert false);
	let same = group 1 (Arr (Param 0, Arr (Param 0, Param 0)))
			(Lam (None, Param 0, CasesOnData (Var (0, None), Arr (Param 0, Param 0),
				[Lam (None, Param 0, Var (0, None)); Lam (None, Param 0, Var (0, None))], 0))) in
	assert (not (admits decls [same] (Ref (0, 0, [bit])) (Arr (bit, fn))));
	let phantom = [{ arity = 1; constructors = [[]] }] in
	let arg = Arr (Base, Base) in
	let table, result = admit phantom [] (Con (0, [arg], 0, [])) (Data (0, [arg])) in
	assert (table_ok phantom table && rank table result = 0);
	let recursive field = [{ arity = 1; constructors = [[]; [field]] }] in
	let family = Data (0, [Base]) in
	let empty = Con (0, [Base], 0, []) in
	assert (not (admits (recursive (Data (0, [Arr (Param 0, Base)]))) [] empty family));
	assert (not (admits (recursive (Arr (Data (0, [Param 0]), Base))) [] empty family));
	let regular = recursive (Arr (Base, Data (0, [Param 0]))) in
	let table, result = admit regular [] empty family in
	assert (table_ok regular table && rank table result = 1)

let () =
	let loop = group 0 bit (Recur 0) in
	let delayed = cons (Ref (0, 0, [])) nil in
	assert (admits decls [loop] delayed bits);
	assert (observe ~fuel:20 [loop] delayed = None);
	assert (observe ~fuel:20 [loop] (CasesOnData (delayed, bit, [off; on], 1)) =
					Some (Node (0, 1, [])));
	assert (observe ~fuel:20 [] (Lam (None, bit, Var (0, None))) = None)

let surface text = Optimal.Desugar.program (Optimal.Lang.parse text)

let () =
	let rejects_tab parse text =
		try ignore (parse text); assert false with
		| Optimal.Lang.Error (position, message) ->
			assert (position.pos_cnum = String.index text '\t');
			assert (String.starts_with ~prefix:"tabs are not allowed" message) in
	List.iter (rejects_tab Optimal.Lang.parse) [
		"def main: int =\n  \t42"; "def\tmain: int = 42";
		"// comment\t\ndef main: int = 42"; "def main: string = \"a\tb\"" ];
	rejects_tab Optimal.Lang.library "def x: int = 1\t";
	rejects_tab Optimal.Lang.signature "(** doc\t*)\nval x: int";
	assert (Optimal.Lang.parse {|def main: string = "\t"|} =
		Optimal.Lang.parse {|def main: string = "\x09"|})

let () =
	let parse = Optimal.Lang.parse in
	let expression body = parse ("def main: int = " ^ body) in
	List.iter (fun body -> assert (expression body = expression "g (f x)"))
		["x |> f |> g"; "\n  x\n  |> f\n  |> g"; "x\n  |> f\n  |> g"];
	assert (expression "x + 1 < y |> f a |> g" = expression "g (f a (x + 1 < y))");
	let expected = expression "Option.get_or 10 ((fun s => Option.bind s Int.parse) arg)" in
	assert (expression "arg |> fun s => Option.bind s Int.parse |> Option.get_or 10" = expected);
	assert (expression "\n  arg\n  |> fun s => Option.bind s Int.parse\n  |> Option.get_or 10" = expected);
	assert (parse "// comment\r\ndef main: int = 84 / 2// end" = parse "def main: int = 84 / 2");
	assert (parse "def main: string = \"https://example\" // comment" =
		parse "def main: string = \"https://example\"");
	let concat body = parse ("def main: string =\n  let s = \"a\" ++" ^ body ^ "\n  s") in
	List.iter (fun body -> assert (concat body = concat " \"b\" ++ \"c\""))
		["\n  \"b\" ++\n  \"c\""; " // continued\n    \"b\" ++\n    \"c\""];
	assert (parse "def main: int =\n  do Io // action\n// ignored\n    let! x = read\n      // ignored\n    return x" =
		parse "def main: int =\n  do Io\n    let! x = read\n    return x");
	List.iter (fun body ->
		assert (try ignore (parse ("def main: int =" ^ body)); false with Optimal.Lang.Error _ -> true)) [
		"\n  do Io { return 1 }";
		"\n  do Io return 1";
		"\n  do Io\n  return 1";
		"\n  do Io\n    // empty";
		" do Effects.Maybe\n    return 1";
	]

let () =
	let open Optimal in
	let failure code run = match Source.check "example.opt" run with
		| Error [info] when info.code = code -> info, Option.get info.span
		| Error reports -> failwith (Information.render_all reports)
		| Ok _ -> failwith ("expected " ^ code) in
	let check code text = failure code (fun () -> Compile.client (Imports.create []) (Lang.parse text)) in
	let _, invalid = check "E0101" "def \255" in
	assert (invalid.first.column = 5);
	let syntax, _ = check "E0110" "def main: int = if true then 1" in
	assert (syntax.notes <> [] && syntax.definition = Some "main");
	let typo, _ = check "E0201" "def f (count: int): int = coutn\ndef main: int = 0" in
	assert (typo.help = Some "did you mean `count`?");
	let ty, loc = check "E0202" "def main: itn = 1" in
	assert (ty.help = Some "did you mean `int`?" && loc.first.column = 11);
	let text = "def wrong (x: int): int =\n  x + true\ndef main: int = 0" in
	let info, loc = check "E0301" text in
	assert (loc.file = "example.opt" && loc.first.line = 2 && loc.first.column = 7 && loc.last.column = 11);
	assert (info.definition = Some "wrong" && info.message = "expected `int`, found `bool`");
	let source _ = Some text in
	assert (String.ends_with ~suffix:"^^^^" (Information.render ~source info));
	assert (match Information.to_json ~source info with
		| `Assoc fields -> List.assoc "rendered" fields = `String (Information.render ~source info)
		| _ -> false);
	let mismatch, loc = failure "E0302" (fun () ->
		let items = Lang.library "def answer: int = 42" in
		let signature = Source.in_file "example.opti" (fun () -> Lang.signature "val answer: bool") in
		Package.library ~name:"Example" ~signature (Imports.create []) items) in
	assert (loc.file = "example.opti" && (fst (List.hd mismatch.labels)).file = "example.opt");
	let rank, loc = check "E0401" {|
def feed<'a> : 'a -> ('a -> int) -> int =
  fun (x : 'a) =>
    let apply : ('a -> int) -> int = fun (f : 'a -> int) => f x
    if true then apply else apply
def main: int = 0|} in
	assert (rank.definition = Some "feed" && loc.first.line = 4 && loc.first.column = 63 && loc.last.column = 64);
	assert (List.mem "rank(apply) > rank(f) > rank(x) >= rank(apply)" rank.notes);
	assert (match rank.labels with
		| [binding, _] -> binding.first.line = 4 && binding.first.column = 9 && binding.last.column = 14
		| _ -> false);
	let alias, loc = check "E0401" {|
def first: int = 0
and feed (x: int): (int -> int) -> int =
  let alias = x
  let apply = fun (f: int -> int) => f alias
  if true then apply else apply
def main: int = 0|} in
	assert (alias.definition = Some "feed" && loc.first.line = 4 && loc.first.column = 15);
	assert (List.mem "rank(apply) > rank(f) > rank(x) >= rank(apply)" alias.notes);
	let argument, loc = check "E0401" {|
def feed (x: int) (use: ((int -> int) -> int) -> int): int =
  use (fun (f: int -> int) => f x)
def main: int = 0|} in
	assert (loc.first.line = 3 && loc.first.column = 33 && argument.labels = []);
	assert (argument.message = "strict rank cycle: `x` is captured in a function argument");
	assert (Result.is_ok (Source.check "example.opt" (fun () ->
		Compile.client (Imports.create []) (Lang.parse {|
def feed (x: int) (left: int -> int): int =
  let apply = fun (f: int -> int) => f x
  apply left
def main: int = 0|}))));
	assert (not (Source.active ()))

let () =
	let eligible body =
		let program = Optimal.Lang.parse ("def step (count: int) (value: int): int = " ^ body ^
			"\ndef main: int = step 3 1\n") in
		let loops = Hashtbl.create 1 in
		ignore (Optimal.Compile.client ~loops (Optimal.Imports.create []) program);
		Hashtbl.length loops = 1 in
	assert (eligible "if count <= 0 then value else step (count - 1) ((value * 3 + 1) % 100003)");
	assert (not (eligible "if count <= 0 then 42 else step (count - 1) value"));
	assert (not (eligible "if count <= 0 then value else step (count - 1) 42"));
	assert (eligible "if count <= 0 then value else 1 + step (count - 1) value")

let () =
	let open Optimal in
	let extracted body main =
		let program = Lang.parse ("def diverge (n: int): int = diverge n\n" ^
			"def step (used: int) (digits: int): int = if digits = 0 then 0 else " ^ body ^
			"\ndef main: int =\n  " ^ main) in
		let native = ref false in
		let report name _ reason = if name = "step" then native := Option.is_none reason in
		ignore (Compile.client ~loops:(Hashtbl.create 2) ~report (Imports.create []) program);
		!native in
	let count = "(if used % 4 = 0 then 1 else 0) + step (used / 4) (digits - 1)" in
	assert (extracted count "step 42 9");
	assert (not (extracted count "step (diverge 0) 0"));
	assert (not (extracted count "step 42 9 + step (diverge 0) 0"));
	assert (not (extracted count "step 42 (diverge 0)"));
	assert (not (extracted count "let partial = step 42\n  partial 9 + partial 0"));
	assert (not (extracted "step used (digits - 1)" "step (diverge 0) 9"));
	assert (not (extracted "used + step (diverge used) (digits - 1)" "step 42 1"))

let () =
	let open Optimal in
	let native text =
		let names = ref [] in
		let report name _ reason = if Option.is_none reason then names := name :: !names in
		ignore (Compile.client ~loops:(Hashtbl.create 4) ~report (Imports.create []) (Lang.parse text));
		!names in
	let names = native ("type named =\n  | Named: int -> int -> named\n" ^ {|
type triple = int * (int * int)
def sum (parts: triple): int =
  let (first, (second, third)) = parts
  first + second + third
def add (parts: named): int =
  match parts with
  | Named first second => first + second
def internal (parts: int * int): int =|} ^
		"\n  let (a, b) = parts\n  match Named a b with\n  | Named first second => first - second" ^ {|
def main: int = sum (10, (12, 13)) + add (Named 3 4) + internal (5, 4)|}) in
	assert (List.mem "sum" names && not (List.mem "add" names || List.mem "internal" names));
	let loops = Hashtbl.create 4 in
	ignore (Compile.client ~loops (Imports.create []) (Lang.parse {|
def produce (x: int): int * int = (x + 1, x - 2)
def consume (parts: int * int): int =
  let (a, b) = parts
  a * b
def combined (x: int): int = consume (produce x)
def main: int = combined 5|}));
	assert (Hashtbl.to_seq_values loops |> Seq.exists (fun (_, (fn : Scalar.func)) ->
		match fn.body with
		| Binary (Mul, Binary (Add, Variable 0, Constant 1), Binary (Sub, Variable 0, Constant 2)) -> true
		| _ -> false))

let () =
	let source = In_channel.with_open_text "native.opt" In_channel.input_all in
	let functions = Hashtbl.create 16 in
	ignore (Optimal.Compile.client ~loops:functions (Optimal.Imports.create []) (Optimal.Lang.parse source));
	assert (Hashtbl.length functions = 12);
	let entries = Hashtbl.to_seq_values functions |> List.of_seq in
	assert (List.exists (fun (_, (fn : Optimal.Scalar.func)) -> fn.arity = 4) entries);
	assert (List.exists (fun (code, (fn : Optimal.Scalar.func)) -> code <> fn.group) entries);
	assert (List.exists (fun (_, (fn : Optimal.Scalar.func)) ->
		match fn.body with Let (Call _, _) -> true | _ -> false) entries)

let () =
	let open Optimal.Pine in
	let shared label = { root = Lam 0; redexes = []; slots = [|
		Opr (Mul, 1); Pair 5;
		Num 3; Opr (Add, 2);
		Num 1; Opr (Rem, 3);
		Num 17; Dup (label, 4);
		Slot 10; Slot 11;
		Slot 8; Slot 9 |] } in
	let loops = Hashtbl.create 1 in
	let image = Optimal.Scalar.regions loops [|shared 37; shared 81|] in
	assert (Hashtbl.length loops = 1);
	let symbol = Hashtbl.to_seq_keys loops |> List.of_seq |> List.hd in
	Array.iter2 (fun graph label ->
		assert (graph.slots = [| Opr (Native symbol, 1); Pair 3; Num 0; Dup (label, 2);
			Slot 6; Slot 7; Slot 4; Slot 5 |])) image [|37; 81|];
	let split = { root = Lam 0; redexes = []; slots = [|
		Opr (Mul, 1); Pair 5;
		Num 3; Opr (Add, 2);
		Num 1; Dup (37, 3);
		Opr (Rem, 4); Slot 11;
		Num 17; Slot 10;
		Slot 9; Slot 7 |] } in
	assert (Optimal.Scalar.regions loops [|split|] = [|split|]);
	assert (Hashtbl.length loops = 1)

let () =
	let open Optimal.Pine in
	let graph = { root = Lam 0; redexes = [Dup (7, 3), Sup (8, 4)]; slots = [|
		Slot 8; Lam 1; Slot 9; Pair 2; Slot 6; Slot 7; Slot 4; Slot 5; Slot 0; Slot 2 |] } in
	let square = Optimal.Reduce.definition ~commutations:1 graph in
	assert (square.redexes = []);
	let tags = List.map (fun port -> Int64.to_int (encode (Hashtbl.create 0) port) land 15)
		[Lam 0; App 0; Dup (7, 0); Sup (8, 0); Pair 0; Select 0] in
	assert (tags = [8; 11; 9; 12; 13; 14]);
	assert (encode (Hashtbl.create 0) (Tagged (3, 2)) = 0x4003dL);
	assert (encode (Hashtbl.create 0) (Case (5, 2)) = 0x4005fL);
	assert (Array.fold_left (fun count -> function Dup (7, _) -> count + 1 | _ -> count) 0 square.slots = 2);
	assert (Array.fold_left (fun count -> function Sup (8, _) -> count + 1 | _ -> count) 0 square.slots = 2)

let run_bytes ?failure ?max_slots ?max_collections ?(streaming=false) ?(quadratic=false) ?tasks ?futures ?shared_width ?recursive_fans ?(promote=false) ?(local_gc=true) ?pipeline ?auto ?(min_slices=0) ?(workers=4) ?(min_tasks=0) ?subtrees ?min_direct ?reuses input image =
	let file = Filename.temp_file "optimal" ".pine" in
	Fun.protect ~finally:(fun () -> Sys.remove file) (fun () ->
		Optimal.Pine.save file image;
				let command = if Option.is_some auto then
					Printf.sprintf "delete @ENV{qw(PINE_SHARED PINE_QUADRATIC PINE_ASYNC PINE_LINEAR)}; $ENV{PINE_WORKERS}=%d; $ENV{PINE_PROFILE}=1; alarm 3; exec @ARGV" workers
					else if Option.is_some pipeline then
					(if local_gc then "$ENV{PINE_LOCAL_GC}=1; " else "$ENV{PINE_LOCAL_GC}=0; ") ^
					"$ENV{PINE_SHARED}=1; $ENV{PINE_ASYNC}=1; $ENV{PINE_LINEAR}=1; $ENV{PINE_WORKERS}=4; $ENV{PINE_PROFILE}=1; alarm 3; exec @ARGV"
					else if promote || Option.is_some shared_width then
						"$ENV{PINE_SHARED}=1; $ENV{PINE_ASYNC}=1; $ENV{PINE_WORKERS}=4; $ENV{PINE_PROFILE}=1; alarm 3; exec @ARGV"
			else if streaming || Option.is_some tasks then
			(if quadratic then "$ENV{PINE_QUADRATIC}=1; " else "delete $ENV{PINE_QUADRATIC}; ") ^
			"$ENV{PINE_SHARED}=0; $ENV{PINE_WORKERS}=4; $ENV{PINE_PROFILE}=1; alarm 3; exec @ARGV"
			else if Option.is_some max_slots || Option.is_some max_collections then
			"$ENV{PINE_WORKERS}=1; $ENV{PINE_PROFILE}=1; alarm 3; exec @ARGV"
			else "alarm 3; exec @ARGV" in
		let channels = Unix.open_process_args_full "perl"
			[| "perl"; "-e"; command; "./pine-runner"; file |] (Unix.environment ()) in
		let reader, writer, errors = channels in
		output_string writer input;
		close_out writer;
		let output = In_channel.input_all reader in
		let diagnostic = In_channel.input_all errors in
		let status = Unix.close_process_full channels in
		(match failure with
		 | None when Option.is_some auto ->
			(match status with
			 | Unix.WEXITED 0 -> ()
			 | Unix.WEXITED code -> failwith (Printf.sprintf "PINE exit %d: %s" code diagnostic)
			 | Unix.WSIGNALED signal | Unix.WSTOPPED signal ->
				failwith (Printf.sprintf "PINE signal %d: %s" signal diagnostic));
			let header = List.hd (String.split_on_char '\n' diagnostic) in
			let counters = String.split_on_char ' ' header
				|> List.map (fun field -> Scanf.sscanf field "%[^=]=%d" (fun key value -> key, value)) in
			if List.assoc "scheduler" counters <> Option.get auto then failwith header;
			assert (List.assoc "tasks" counters >= min_tasks);
			Option.iter (fun expected ->
				let branches = List.assoc "subtrees" counters in
				let calls = List.assoc "subtree_calls" counters in
				let splits = List.assoc "subtree_splits" counters in
				assert (if expected && workers >= 8 then splits > 0 else splits = 0);
				if expected then begin
					assert (branches > 1 && calls >= 2 * branches);
					assert (List.assoc "peak_workers" counters >= 2);
					assert (List.assoc "tasks" counters + calls / 2 >= 96)
				end
				else assert (branches = 0 && calls = 0)) subtrees;
			assert (List.assoc "serial_slices" counters >= min_slices)
				 | None when Option.is_some pipeline ->
			assert (status = Unix.WEXITED 0);
			let check = Option.get pipeline in
			let lines = String.split_on_char '\n' diagnostic in
			let profile = List.find_opt (String.starts_with ~prefix:"pipelines=") lines in
			(match profile with
			 | None -> check 0 0 0
			 | Some line -> Scanf.sscanf line "pipelines=%d transfers=%d pipe_collections=%d pipe_fallbacks=%d stages=%d sample_work=%d region_collections=%d region_reclaimed=%d region_traced=%d"
				(fun count transfers collections fallbacks stages work regional reclaimed traced ->
					assert (count = 1 && fallbacks = 0 && work >= 4096);
					assert (if regional = 0 then traced = 0 else traced >= regional);
					if local_gc then begin
						assert (collections = 0);
						if regional > 0 then assert (reclaimed > 0)
					end else begin
						assert (regional = 0 && reclaimed = 0 && collections > 0);
						let counters = String.split_on_char ' ' (List.hd lines)
							|> List.map (fun field -> Scanf.sscanf field "%[^=]=%d" (fun key value -> key, value)) in
						let counter key = List.assoc key counters in
						assert (counter "parallel_sweeps" = collections);
						assert (counter "batched" > counter "refills")
					end;
					check stages transfers (if local_gc then regional else collections)))
				 | None when promote || Option.is_some shared_width ->
			assert (status = Unix.WEXITED 0);
			Scanf.sscanf diagnostic "workers=4 tasks=%d total_slots=%d rounds=%d fan_rounds=%d widest=%d claims=%d waits=%d scalars=%d structures=%d constructors=%d fields=%d deliveries=%d promotions=%d suspensions=%d resumes=%d steals=%d"
				(fun count _ rounds fans width claims waits scalars structures constructors fields deliveries promotions suspensions resumes _ ->
					assert (suspensions = resumes && suspensions >= waits);
					assert (count > 0 && rounds > 0);
					assert (claims >= scalars + structures);
					Option.iter (fun (expected_fields, minimum_deliveries) ->
						assert (count = 1 && constructors = structures && fields = expected_fields);
						assert (deliveries >= minimum_deliveries && deliveries <= constructors)) recursive_fans;
										if promote then assert (promotions > 32 && width > 2 && resumes > 0)
										else assert (fans > 0 && Some (width, scalars, structures) = shared_width))
								 | None when streaming || Option.is_some tasks ->
			assert (status = Unix.WEXITED 0);
												Scanf.sscanf diagnostic "workers=4 tasks=%d total_slots=%d suspensions=%d futures=%d"
													(fun count _ _ shared ->
														Option.iter (fun expected -> assert (shared = expected)) futures;
														match tasks with
														| Some expected -> assert (count = expected)
														| None -> assert (count > 32))
		 | None ->
			assert (status = Unix.WEXITED 0);
			(match max_slots, max_collections with
			 | None, None -> assert (diagnostic = "")
			 | _ -> Scanf.sscanf diagnostic "slots=%d fresh=%d collections=%d" (fun slots _ collections ->
				Option.iter (fun limit -> assert (slots <= limit)) max_slots;
				Option.iter (fun limit -> assert (collections <= limit)) max_collections))
		 | Some message -> assert (status = Unix.WEXITED 1 && diagnostic = message));
		if Option.is_some min_direct || Option.is_some reuses then begin
			let line = String.split_on_char '\n' diagnostic
				|> List.find (String.starts_with ~prefix:"direct_calls=") in
			Scanf.sscanf line "direct_calls=%d skipped_binders=%d tail_reuses=%d" (fun calls binders tails ->
				assert (calls >= Option.value min_direct ~default:0 && binders >= 2 * calls);
				Option.iter (fun expected -> if tails <> expected then failwith line) reuses)
		end;
		output)

let run_image image = String.trim (run_bytes "" image)

let () =
	let open Optimal in
	let program = Lang.parse {|
def sum (d: int) (n: int) (acc: int): int =
  if n <= 0 then acc else sum d (n - 1) (acc + d)
def first (n: int) (acc: int): int = if n = 0 then acc else second (n - 1) (acc + 1)
and second (n: int) (acc: int): int = if n = 0 then acc else first (n - 1) acc
def opt (n: int) (fallback: int): int = if n = 0 then fallback else 0
def main: int = sum (opt 0 7) 4 0 + first 4 0
|} in
	let image = Compile.client ~stage:Fold.Off (Imports.create []) program in
	let masks = Array.map (fun (info : Pine.demand) -> info.arity, info.numeric) (Pine.demands image) in
	assert (Array.mem (3, 6) masks && Array.mem (2, 1) masks);
	assert (Array.fold_left (fun count mask -> count + Bool.to_int (mask = (2, 3))) 0 masks = 2);
	assert (run_image image = "30");
	let split = Lang.parse {|
def spin (n: int) (acc: int): int = if n <= 0 then acc else spin (n - 1) (acc + 1)
def forever (n: int): int = forever (n + 1)
def choose (fallback: int) (a: int) (b: int): int =
  if a < 0 then fallback + b else a - b
def main: int = choose (forever 0) (spin 500 42) (spin 500 0)
|} in
	let image = Compile.client ~stage:Fold.Off (Imports.create []) split in
	assert (run_image image = "42");
	assert (run_bytes ~tasks:1 "" image = "42\n");
	let sampled = Lang.parse {|
def count (n: int): int = if n <= 0 then 100 else count (n - 1)
def sum (d: int) (n: int) (acc: int): int =
  if n <= 0 then acc else sum d (n - 1) (acc + d)
def main: int = sum (count 1) (count 1) 0 + count 2
|} in
	let image = Compile.client ~stage:Fold.Off (Imports.create []) sampled in
	assert (run_bytes ~auto:0 ~reuses:100 "" image = "10100\n");
	let trees = Lang.parse {|
type tree =
  | Leaf: tree
  | Node: tree -> tree -> tree
def check (t: tree): int =
  match t with
  | Leaf => 1
  | Node left right => check left + check right + 1
def make (d: int): tree =
  if d = 0 then Leaf else
    let next = d - 1
    Node (make next) (make next)
def sum (d: int) (n: int) (acc: int): int =
  if n <= 0 then acc else sum d (n - 1) (acc + check (make d))
def depth (n: int): int = if n <= 0 then 3 else depth (n - 1)
def main: int = sum (depth 100) 10000 0
|} in
	let image = Compile.client (Imports.create []) trees in
	assert (run_bytes ~max_slots:40000 ~reuses:10000 "" image = "150000\n");
	List.iter (fun stage ->
		let names = ref [] and loops = Hashtbl.create 4 in
		let report name _ reason = if reason = None then names := name :: !names in
		ignore (Compile.client ~stage ~loops ~report (Imports.create []) trees);
		assert (List.mem "check(make)" !names = (stage = Fold.Full));
		assert (not (List.mem "check" !names || List.mem "make" !names))) [Fold.Unfold; Fold.Full]

let () =
	let open Optimal in
	let sparse_heap = Lang.parse {|
type tree =
  | Empty: tree
  | Node: tree -> tree -> tree
def make (d: int): tree =
  if d = 0 then Node Empty Empty else Node (make (d - 1)) (make (d - 1))
def count (t: tree) (acc: int): int =
  match t with
  | Empty => acc
  | Node l r => count r (count l (acc + 1))
def work (n: int): int =
  if n <= 0 then 0 else count (make 5) 0 + work (n - 1)
def main: int = if count (make 13) 0 = 16383 then work 2000 else 0
|} in
	let image = Compile.client ~stage:Fold.Off (Imports.create []) sparse_heap in
	assert (run_bytes ~max_slots:650000 ~max_collections:60 "" image = "126000\n")

let () =
	let open Optimal in
	let program = Lang.parse {|
type choice =
  | Empty: choice
  | Single: int -> choice
  | Two: int -> int -> choice
  | Three: int -> int -> int -> choice
  | Wide: int -> int -> int -> int -> int -> choice
def loop (n: int): int = loop (n + 1)
def read (v: choice): int =
  match v with
  | Empty => 1
  | Single x => x
  | Two x y => x - y
  | Three x y z => x + y - z
  | Wide a b c d _ => a - b + c - d
def main: int =
  let (a, b, c, d, e) = (Empty, Single 2, Two 9 6, Three 3 4 3, Wide 40 7 1 2 (loop 0))
  read a + read b + read c + read d + read e
|} in
	List.iter (fun stage ->
		let image = Compile.client ~stage (Imports.create []) program in
		assert (run_image image = "42")) [Fold.Off; Fold.Local; Fold.Full];
	let strict = Lang.parse {|
def make (n: int): int * int = if n <= 0 then (1, 2) else make (n - 1)
def main: int = match make 1000 with
  | (_, _) => 42
|} in
	List.iter (fun stage ->
		let image = Compile.client ~stage (Imports.create []) strict in
		assert (run_bytes ~auto:0 ~min_slices:1 "" image = "42\n")) [Fold.Off; Fold.Full]

let () =
	let open Optimal in
	let check expected source =
		let program = Lang.parse source in
		let compile stage = Compile.client ~stage (Imports.create []) program in
		let image = compile Fold.Off in
		assert (run_image image = expected);
		assert (run_image (compile Fold.Full) = expected);
		image in
	let rec arity graph = function
		| Pine.Lam node -> 1 + arity graph graph.Pine.slots.(2 * node + 1)
		| _ -> 0 in
	let arguments graph = arity graph graph.Pine.root - 1 in
	let invariant = check "72" {|
def loop (step: int) (n: int) (acc: int): int =
  if n <= 0 then acc else loop step (n - 1) (acc + step)
def main: int = loop 7 6 0 + loop 5 5 0 + loop 5 1 0
|} in
	assert (Array.map arguments invariant = [|0; 2; 2|]);
	let changing = check "18" {|
def loop (step: int) (n: int) (acc: int): int =
  if n <= 0 then acc else loop (step + 1) (n - 1) (acc + step)
def main: int = loop 5 3 0
|} in
	assert (arguments changing.(1) = 3);
	ignore (check "42" {|
def forever (n: int): int = forever (n + 1)
def loop (f: int -> int) (n: int) (acc: int): int =
  if n <= 0 then acc else loop f (n - 1) (f acc)
def run (value: int): int = loop (fun x => x - value) 0 42
def main: int = run (forever 0)
|});
	let overlap = check "15" {|
def loop (factor: int) (f: int -> int) (n: int): int =
  if n <= 0 then 0 else f factor + loop factor f (n - 1)
def main: int = loop 7 (fun x => x - 2) 3
|} in
	assert (arguments overlap.(1) = 1);
	let captured = check "112" {|
def loop (f: int -> int) (n: int) (acc: int): int =
  if n <= 0 then acc else loop f (n - 1) (f acc)
def run (factor: int): int = loop (fun x => x * factor) 3 2
def main: int = run 2 + run 4 - 32
|} in
	assert (Array.exists (function Pine.Opr (Mul, _) -> true | _ -> false) captured.(2).slots);
	let calls_from_recursive_body image =
		Array.exists Fun.id (Array.mapi (fun index graph ->
			let refs = List.filter_map (function Pine.Ref key, Pine.App _ -> Some key | _ -> None)
				graph.Pine.redexes in
			List.mem index refs && List.exists ((<>) index) refs) image) in
	List.iter (fun callback ->
		let image = check "42" (Printf.sprintf {|
type list =
  | Nil: list
  | Cons: int -> list -> list
def map (f: int -> int) (xs: list): list =
  match xs with
  | Nil => Nil
  | Cons x rest => Cons (f x) (map f rest)
def sum (xs: list): int =
  match xs with
  | Nil => 0
  | Cons x rest => x + sum rest
def offset (k: int) (x: int): int = k - x
def run (k: int): int = sum (map (%s) (Cons 1 (Cons 2 Nil)))
def main: int = run 10 + run 14
|} callback) in
		assert (calls_from_recursive_body image)) ["offset k"; "fun x => offset k x"];
	let forwarded = check "42" {|
def spin (n: int): int = spin (n + 1)
def choose (k: int) (x: int): int = if x < 0 then k else x + 1
def repeat (f: int -> int) (n: int) (acc: int): int = if n <= 0 then acc else repeat f (n - 1) (f acc)
def via (f: int -> int) (n: int): int = repeat f n 40
def run (k: int): int = via (choose (spin k)) 2
def main: int = run 0
|} in
	assert (calls_from_recursive_body forwarded);
	let mutual = check "42" {|
def first (step: int) (n: int): int = if n <= 0 then step else second step (n - 1)
and second (step: int) (n: int): int = if n <= 0 then step + 1 else first step (n - 1)
def main: int = first 41 5
|} in
	assert (Array.map arguments mutual = [|0; 1; 1|]);
	let data = check "42" {|
type step =
  | Skip: step
  | By: int -> step
def loop (s: step) (n: int) (acc: int): int =
  if n <= 0 then acc else
    match s with
    | Skip => loop s (n - 1) acc
    | By x => loop s (n - 1) (acc + x)
def main: int = loop (By 7) 6 0 + loop Skip 6 0
|} in
	assert (Array.map arguments data = [|0; 2; 2|]);
	let pipeline = Lang.parse {|
type list =
  | Nil: list
  | Cons: int -> list -> list
def range (n: int): list = if n <= 0 then Nil else Cons n (range (n - 1))
def sum (xs: list) (acc: int): int =
  match xs with
  | Nil => acc
  | Cons x tail => sum tail (acc + x)
def main: int = sum (range 1000) 7
|} in
	let compile stage = Compile.client ~stage (Imports.create []) pipeline in
	let before = compile Fold.Unfold and after = compile Fold.Full in
	assert (Array.length before = 3 && Array.length after = 2);
	assert (run_image before = "500507" && run_image after = "500507")

let native core = run_image (Optimal.Compile.executable core)

let () =
	let source = {|
type list =
  | Nil: list
  | Cons: int -> list -> list

def insert (y: int) (xs: list): list =
  match xs with
  | Nil => Cons y Nil
  | Cons z zs => if y <= z then Cons y (Cons z zs) else Cons z (insert y zs)

def sort (xs: list): list =
  match xs with
  | Nil => Nil
  | Cons x rest => insert x (sort rest)

def sort_into (xs: list) (acc: list): list =
  match xs with
  | Nil => acc
  | Cons x rest => sort_into rest (insert x acc)

def generate (limit: int) (index: int) (acc: list): list =
  if index < limit then generate limit (index + 1) (Cons index acc) else acc

def ascending (count: int) (acc: list): list =
  if count <= 0 then acc else ascending (count - 1) (Cons (count - 1) acc)

def check (expected: int) (xs: list): int =
  match xs with
  | Nil => expected
  | Cons x rest => if x = expected then check (expected + 1) rest else -1

def at (index: int) (xs: list): int =
  match xs with
  | Nil => -1
  | Cons x rest => if index = 0 then x else at (index - 1) rest

def main: int = |} in
	let checked = source ^ "check 0 " in
	List.iter (fun (call, max_slots) ->
		let program = Optimal.Lang.parse (checked ^ call) in
		let image = Optimal.Compile.client (Optimal.Imports.create []) program in
		assert (run_bytes ~max_slots "" image = "100\n"))
		["(sort (generate 100 0 Nil))", 80000; "(sort_into (generate 100 0 Nil) Nil)", 20000];
	let run ?local_gc ?auto expression expected pipeline =
		let program = Optimal.Lang.parse (source ^ expression) in
		let image = Optimal.Compile.client (Optimal.Imports.create []) program in
		Option.iter (fun auto -> assert (run_bytes ~auto "" image = expected ^ "\n")) auto;
		assert (run_bytes ?local_gc ~pipeline "" image = expected ^ "\n") in
	List.iter (fun local_gc ->
		run ~local_gc "check 0 (sort (generate 384 0 Nil))" "384" (fun stages transfers collections ->
			assert (stages = 2 && transfers > 128 && collections > 0))) [true; false];
	run ~auto:2 "check 0 (sort (generate 768 0 Nil))" "768" (fun stages transfers collections ->
		assert (stages = 4 && transfers > 768 && collections > 0));
	let serial stages _ _ = assert (stages = 0) in
	run "check 0 (sort (ascending 768 Nil))" "768" serial;
	run "at 0 (sort (generate 384 0 Nil))" "0" serial;
	run "at 20 (sort (generate 384 0 Nil))" "20" (fun stages transfers _ ->
		assert (stages = 2 && transfers > 0 && transfers < 64))

let () =
	let source = In_channel.with_open_text "../examples/map_parallel.opt" In_channel.input_all in
	let loops = Hashtbl.create 4 in
	let rows = ref [] in
	let report name ty reason = rows := (name, Optimal.Core.show_type ty, reason) :: !rows in
	let hybrid = Optimal.Compile.client ~loops ~report (Optimal.Imports.create []) (Optimal.Lang.parse source) in
	assert (List.mem ("iterate", "int -> int -> int", None) !rows);
	assert (List.mem ("map", "('a -> 'b) -> list<'a> -> list<'b>", Some "polymorphic definition") !rows);
	assert (List.mem ("main", "int", Some "entry point") !rows);
	assert (Hashtbl.length loops = 2);
	let used = ref false in
	let opcode name = used := true; Optimal.Scalar.opcode loops name in
	let file = Filename.temp_file "hybrid" ".pine" in
	Fun.protect ~finally:(fun () -> Sys.remove file) (fun () ->
		Out_channel.with_open_bin file (fun channel -> Optimal.Pine.write ~opcode channel hybrid));
	assert !used;
	let image = Optimal.Compile.executable (surface source) in
	assert (run_bytes ~streaming:true "" image = "-224255\n");
	assert (run_bytes ~auto:1 ~min_direct:1_000_000 "" image = "-224255\n");
	assert (run_bytes ~promote:true "" image = "-224255\n")

let () =
	let program = Optimal.Lang.parse {|
def subtract (left: int) (right: int): int = left - right
def main: int =
  let partial = subtract 49
  partial 7 + partial 4
|} in
	let image = Optimal.Compile.client ~stage:Optimal.Fold.Off (Optimal.Imports.create []) program in
	assert (run_bytes "" image = "87\n")

let () =
	let check reuses expected source =
		let image = Optimal.Compile.client ~stage:Optimal.Fold.Off (Optimal.Imports.create []) (Optimal.Lang.parse source) in
		assert (run_bytes ~auto:0 ~reuses "" image = expected ^ "\n") in
	check 4 "42" {|
def iterate (n: int) (acc: int): int =
  if n <= 3 then acc else iterate (n - 2) (acc + 10)
def main: int = iterate 10 2
|};
	check 3 "21" {|
type list =
  | Nil: list
  | Cons: int -> list -> list
def diverge (n: int): list = diverge (n + 1)
def build (n: int) (xs: list): list =
  if n <= 0 then xs else build (n - 1) (Cons 7 xs)
def take_sum (n: int) (xs: list): int =
  if n <= 0 then 0 else
    match xs with
    | Nil => 0
    | Cons x rest => x + take_sum (n - 1) rest
def main: int = take_sum 3 (build 3 (diverge 0))
|};
	check 0 "45" {|
def sum (n: int) (acc: int): int =
  if n <= 0 then acc else 1 + sum (n - 1) (acc + 10)
def main: int = sum 4 1
|}

let () =
	let check body expected =
		let program = surface ({|
def iterate (count: int) (value: int): int =
  if count <= 0 then value else iterate (count - 1) (value + 1)
|} ^ body) in
		let image = Optimal.Compile.executable program in
		assert (run_image image = expected);
		assert (run_bytes ~streaming:true "" image = expected ^ "\n") in
	check {|
def subtract (count: int): int =
  if count <= 0 then 0 else subtract (count - 1) - iterate 128 count
def phases (n: int): int =
  if n <= 0 then 42 else if subtract 16 = -2184 then phases (n - 1) else 0
def main: int = phases 4
|} "42";
	check {|
def pair (n: int): int = iterate 128 n + iterate 128 (n + 1)
def phases (n: int): int =
  if n <= 0 then 42 else if pair n = 257 + n * 2 then phases (n - 1) else 0
def main: int = phases 48
|} "42"

let () =
	let open Optimal in
	let image = Compile.executable ~stage:Fold.Off (surface {|
def spin (n: int) (v: int): int = if n <= 0 then v else spin (n - 1) (v + 1)
def both (a: int) (b: int): int = if a < 0 then b + 2 else b - 1
def forward (a: int) (b: int): int = both a b
def choose (a: int) (b: int): int = if a < 0 then b + 1 else 0
def loop (n: int): int = loop (n + 1)
def main: int = if choose 1 (loop 0) = 0 then forward (spin 300 0) (spin 300 1) else 0
|}) in
	assert (Array.fold_left (fun acc hint -> acc + Bool.to_int (hint = Pine.Strict_pair))
		  0 (Pine.demand_hints image) = 3);
	assert (run_bytes ~tasks:1 "" image = "300\n");
	let recursive = Compile.executable (surface {|
def spin (n: int) (v: int): int = if n <= 0 then v else spin (n - 1) (v + 1)
def both (a: int) (b: int): int =
  if a < 0 then b + 2 else if b < 0 then both (a + 1) (b + 1) else b - 1
def main: int = both (spin 300 0) (spin 300 1)
|}) in
	assert (run_bytes ~tasks:1 "" recursive = "300\n");
	let partial = Compile.executable ~stage:Fold.Off (surface {|
def both (a: int) (b: int): int = a + b
def loop (n: int): int = loop (n + 1)
def ignore (f: int -> int): int = 42
def main: int = ignore (both (loop 0))
|}) in
	assert (run_bytes ~tasks:0 "" partial = "42\n");
	assert (run_bytes ~auto:0 "" partial = "42\n");
	let nested = Compile.executable (surface {|
def spin (n: int) (v: int): int = if n <= 0 then v else spin (n - 1) (v + 1)
def subtract (n: int): int = if n <= 0 then 0 else subtract (n - 1) - spin 128 n
def phases (n: int): int = if n <= 0 then 42 else if subtract 16 = -2184 then phases (n - 1) else 0
def main: int = phases 17 + phases 19
|}) in
	List.iter (fun quadratic -> assert (run_bytes ~streaming:true ~quadratic "" nested = "84\n")) [false; true]

let () =
	let open Optimal in
	let image = Compile.executable ~stage:Fold.Off (surface {|
type chain =
  | End: chain
  | Next: int -> chain -> chain
def make (n: int): chain = if n <= 0 then End else Next n (make (n - 1))
def sum (xs: chain): int =
  match xs with
  | End => 0
  | Next x rest => x + sum rest
def size (xs: chain): int =
  match xs with
  | End => 0
  | Next _ rest => 1 + size rest
def spin (n: int): int = if n <= 0 then 0 else 1 + spin (n - 1)
def left (xs: chain): int = spin 10000 + sum xs
def right (xs: chain): int = spin 9700 + size xs
def main: int =
  let xs = make 300
  left xs - right xs
|}) in
	assert (run_image image = "45150");
	assert (run_bytes ~auto:2 "" image = "45150\n");
				assert (run_bytes ~shared_width:(2, 0, 301) ~recursive_fans:(300, 0) "" image = "45150\n");
				let lazy_fields = Compile.executable ~stage:Fold.Off (surface {|
type chain =
  | End: chain
  | Next: int -> chain -> chain
def loop (n: int): int = loop (n + 1)
def make (n: int): chain = if n <= 0 then End else Next (loop 0) (make (n - 1))
def size (xs: chain): int =
  match xs with
  | End => 0
  | Next _ rest => 1 + size rest
def main: int =
  let xs = make 16
  size xs + size xs
|}) in
				assert (run_bytes ~shared_width:(2, 0, 17) ~recursive_fans:(32, 17) "" lazy_fields = "32\n")

let () =
	let open Optimal in
	let check ?published tasks source expected =
		let image = Compile.executable ~stage:Fold.Off (surface source) in
		assert (run_image image = expected);
		Option.iter (fun values ->
			assert (run_bytes ~shared_width:(2, values, 0) "" image = expected ^ "\n")) published;
		if tasks > 0 then assert (run_bytes ~auto:1 "" image = expected ^ "\n");
		assert (run_bytes ~tasks ~futures:tasks "" image = expected ^ "\n") in
	check ~published:1 1 {|
def spin (n: int): int = if n <= 0 then 0 else 1 + spin (n - 1)
def first (x: int): int = spin 2000 + x
def second (x: int): int = x + spin 1000
def main: int =
  let shared = spin 3000
  first shared - second shared
|} "1000";
	check ~published:0 0 {|
def loop (n: int): int = loop (n + 1)
def skip (n: int): int = if 1 < 2 then 21 else n + 1
def main: int =
  let shared = loop 0
  skip shared + skip shared
|} "42";
	check ~published:1 1 {|
def produce (s: string): string = s ++ "!"
def main: string =
  let shared = produce "x"
  (produce "a" ++ shared) ++ (produce "b" ++ shared)
|} "\"a!x!b!x!\"";
				check 1 {|
def produce (s: string): string = s ++ "!"
def skip (s: string): string = if 1 < 2 then "b" else s
def main: string =
  let shared = produce "a"
  shared ++ skip shared
|} "\"a!b\"";
				check 48 {|
def produce (n: int): int = n + 1
def use (n: int): int = n * 2
def rounds (n: int): int =
  if n <= 0 then 42 else
    let shared = produce 3
    if shared + use shared = 12 then rounds (n - 1) else 0
def main: int = rounds 48
|} "42";
				check 32 {|
def spin (n: int): int = if n <= 0 then 0 else 1 + spin (n - 1)
def consume (n: int): int = n + 1
def nested (incoming: int): int =
  let shared = spin 50
  (incoming + shared) - consume shared
def rounds (n: int): int =
  if n <= 0 then 42 else
    let shared = spin 100
    if (spin 30 + shared) - nested shared = 31 then rounds (n - 1) else 0
def main: int = rounds 16
|} "42"

let () =
	let open Optimal in
	let under = surface {|
def main : int -> int = fun (x:int) => (fun (y:int) => y) x
|} in
	let reduced = Compile.executable ~stage:Fold.Local under in
	assert (reduced.(0).redexes = []);
	assert (Array.length reduced.(0).slots = 4);
	let erased = surface {|
def loop : int = loop
def main : int = if (3 * 7) = 21 then (100 / 0) + 42 else loop
|} in
	let folded = Compile.executable ~stage:Fold.Local erased in
	assert (Array.length folded = 1);
	assert (folded.(0).slots = [|Pine.Era; Pine.Num 42|]);
	let shared = surface {|
def main : int =
  let f : int -> int = fun (x:int) => x + 1
  f 20 + f 20
|} in
	let before = Compile.executable ~stage:Fold.Inline shared in
	let after = Compile.executable ~stage:Fold.Full shared in
	assert (Array.length after.(0).slots < Array.length before.(0).slots);
	assert (run_image before = "42");
	assert (run_image after = "42")

let () =
	let open Optimal in
	let count = surface {|
def sum : int -> int = fun (n:int) => if n = 0 then 0 else n + sum (n - 1)
def main : int = sum 6
|} in
	assert (Array.length (Compile.executable ~stage:Fold.Fans count) = 2);
	let folded = Compile.executable ~stage:Fold.Unfold count in
	assert (Array.length folded = 1);
	assert (folded.(0).slots = [|Pine.Era; Pine.Num 21|]);
	let dynamic = surface {|
def repeat : (int -> int) -> int -> int = fun (f:int -> int) => fun (n:int) =>
  if n = 0 then 1 else f (repeat f (n - 1))
def main : (int -> int) -> int = fun (f:int -> int) => repeat f 3
|} in
	assert (Array.length (Compile.executable ~stage:Fold.Unfold dynamic) = 1);
	let stuck = surface {|
def spin : int -> int = fun (n:int) => if n = 0 then spin n else 1
def main : int = spin 0
|} in
	assert (Compile.executable ~stage:Fold.Unfold stuck = Compile.executable ~stage:Fold.Fans stuck)

let () =
	let open Optimal in
	let read file = In_channel.with_open_text file In_channel.input_all in
	let build ?(signature = "") name libraries text =
		let file = Filename.temp_file "optimal" ".olib" in
		Fun.protect ~finally:(fun () -> Sys.remove file) (fun () ->
			let library = Package.library ~name ~signature:(Lang.signature signature)
				(Imports.create libraries) (Lang.library text) in
			Artifact.save file library;
			Artifact.load file)
	in
	let link ?stage libraries text = Compile.client ?stage (Imports.create libraries) (Lang.parse text) in
	let rejects action =
		try ignore (action ()); false with Types.Error _ | Desugar.Error _ -> true
	in
	let options = build "option" [] ~signature:(read "../stdlib/option.opti") (read "../stdlib/option.opt") in
	let aliases = build "aliases" [options] ~signature:{|
type masks = int * int * int
type combine<'a> = 'a -> 'a -> 'a
type maybe_pair<'a> = Option.t<'a * 'a>
val fold: combine<int> -> masks -> int
|} {|
import Option
type masks = int * int * int
type combine<'b> = 'b -> 'b -> 'b
type pair<'a> = 'a * 'a
type maybe_pair<'a> = Option.t<pair<'a>>
def fold (op: combine<int>) (units: masks): int =
  let (a, b, c) = units
  op a (op b c)
|} in
	assert (run_image (link [options; aliases] {|
import Aliases
import Option
type box =
  | Box: Aliases.masks -> box
def add: Aliases.combine<int> = fun x y => x + y
def unpack (value: box): int =
  match value with
  | Box units => Aliases.fold add units
def main: int =
  let pair: Aliases.maybe_pair<int> = Option.Some (10, 12)
  match pair with
  | Option.None => 0
  | Option.Some (a, b) => unpack (Box (a, b, 20))
|}) = "42");
	assert (rejects (fun () -> build "bad" [] ~signature:"type t = int * int" "type t = int -> int"));
	assert (rejects (fun () -> build "bad" [] "type t = int * 'missing"));
	assert (rejects (fun () -> link [] "type pair<'a> = 'a * 'a\ndef main: pair = (1, 2)"));
	ignore (link [] "type masks =\n  int * int * int\ndef main: masks -> masks = fun x => x");
	assert (rejects (fun () -> build "copy" [options] ~signature:"type alias<'a> = Option.t<'a>"
		"import Option\ntype alias<'a> =\n  | None: alias<'a>\n  | Some: 'a -> alias<'a>"));
	let compiled = "../stdlib/compiled" in
	let libraries = Sys.readdir compiled |> Array.to_list
		|> List.filter (fun name -> Filename.check_suffix name ".olib")
		|> List.map (fun name -> Artifact.load (Filename.concat compiled name)) in
	let collection ?stage text = link ?stage libraries ("import Stdlib\nopen Stdlib\n" ^ text) in
	assert (run_image (collection {|
type keep(m: nat) = (n: nat) -> vector<int>(m)
def keep_outer (n: nat) (xs: vector<int>(n)): keep(n) = fun (k: nat) => xs
def main: int = 42
|}) = "42");
		let after_setup = collection {|
module Keys = Set(Int)
def iterate (count: int) (value: int): int =
  if count <= 0 then value else iterate (count - 1) (value + 1)
def sum (count: int): int =
  if count <= 0 then 0 else iterate 128 count + sum (count - 1)
def main: int =
  let keys = Keys.from_list (List.initialize 63 (fun index => index))
  if Keys.size keys = 63 then sum 128 else 0
|} in
		assert (run_bytes ~streaming:true "" after_setup = "24640\n");
		let delayed = collection ~stage:Fold.Off {|
def iterate (count: int) (value: int): int =
  if count <= 0 then value else iterate (count - 1) (value + 1)
def sum (count: int): int =
  if count <= 0 then 0 else iterate 128 count + sum (count - 1)
def main: int = if iterate 10000 0 = 10000 then sum 128 else 0
|} in
		assert (run_bytes ~auto:1 ~min_slices:2 "" delayed = "24640\n");
		let adapted = collection {|
module Keys = Set(Int)
def iterate (count: int) (value: int): int =
  if count <= 0 then value else iterate (count - 1) (value + 1)
def transform (key: int): int = iterate 1000 key
def plus (left: int) (right: int): int = left + right
def main: int = Keys.fold_map transform plus 0 (Keys.from_list (List.initialize 31 (fun index => index)))
|} in
		assert (run_bytes ~max_slots:150000 "" adapted = "31465\n");
		let traversal ?(count=127) kind params entry initial combine iterations =
			collection (Printf.sprintf {|
module Items = %s(Int)
def iterate (count: int) (value: int): int =
  if count <= 0 then value else iterate (count - 1) ((value * 3 + 1) %% 100003)
def transform %s: int = iterate %d (%s)
def combine (left: int) (right: int): int = left %s right
def main: int = Items.fold_map transform combine 0 (Items.from_list (List.initialize %d (fun index => %s)))
|} kind params iterations initial combine count entry) in
		let keys = traversal "Set" "(key: int)" "index" "key" in
		assert (run_bytes ~auto:0 "" (keys "+" 0) = "8001\n");
		let check image =
			let expected = run_bytes ~max_slots:1000000 "" image in
			List.iter (fun workers ->
				assert (run_bytes ~auto:1 ~workers ~subtrees:true "" image = expected)) [4; 8] in
		check (keys "+" 1000);
		check (keys "-" 1000);
		check (traversal "Dict" "(key: int) (value: int)" "(index, index + 1)" "key + value" "+" 1000);
		let larger = traversal ~count:255 "Set" "(key: int)" "index" "key" "-" 256 in
		let expected = run_image larger ^ "\n" in
		List.iter (fun workers ->
			assert (run_bytes ~auto:1 ~workers ~subtrees:true "" larger = expected)) [4; 8];
		let text = traversal "Dict" "(key: int) (value: string)" "(index, \"x\")"
			"if String.equal value \"x\" then key else 0" "+" 1000 in
		assert (run_bytes ~auto:0 ~subtrees:false "" text = run_image text ^ "\n");
		assert (run_image (collection {|
def loop (n: int): int = loop (n + 1)
def apply (mapper: int -> int -> int) (count: int): int =
  if count <= 0 then mapper 42 0 else apply mapper (count - 1)
def main: int =
  let fallback = loop 0
  apply (fun key _ => if key < 0 then fallback else key) 2
|}) = "42");
		List.iter (fun stage -> assert (run_image (collection ~stage {|
module Keys = Set(Int)
module Scores = Dict(Int)
def describe (key: int) (value: string): string = Int.to_string key ++ value
def main: int =
  let keys = Keys.from_list (List.Cons 3 (List.Cons 1 (List.Cons 2 List.Nil)))
  let scores = Scores.insert 2 "b" (Scores.singleton 1 "a")
  let text = Keys.fold_map Int.to_string String.append "" keys
  let pairs = Scores.fold_map describe String.append "" scores
  let blank = Scores.fold_map describe String.append "" Scores.empty
  if String.equal (text ++ pairs ++ blank) "1231a2b" then 42 else 0
|}) = "42")) [Fold.Off; Fold.Full];
		let tree_test = "import Int\n" ^ read "../stdlib/binary_tree.opt" ^ {|
def audit (low: int) (high: int) (tree: t<int, int>): int =
  match tree with
  | Empty => 0
  | Node count left key value right =>
    let before = audit low key left
    let after = audit key high right
    if key <= low then -1 else if key >= high then -1 else if value != key then -1
    else if before < 0 then -1 else if after < 0 then -1
    else if count != before + after + 1 then -1
    else if count <= 2 then count
    else if before > 3 * after then -1 else if after > 3 * before then -1 else count
def add_key (tree: t<int, int>) (key: int): t<int, int> = insert Int.compare key key tree
def drop_key (tree: t<int, int>) (key: int): t<int, int> = remove Int.compare key tree
def main: int =
  let ordered = List.foldl add_key Empty (List.initialize 31 (fun index => index))
  let mixed = List.foldl add_key Empty (List.initialize 31 (fun index => (index * 13) % 31))
  let pruned = List.foldl drop_key mixed (List.initialize 20 (fun index => (index * 7) % 31))
  let bulk = from_list Int.compare (List.initialize 32 (fun index => (index, index)))
  if audit (-1) 31 ordered != 31 then 0 else if audit (-1) 31 mixed != 31 then 0
  else if audit (-1) 31 pruned != 11 then 0 else audit (-1) 32 bulk
|} in
		assert (run_image (link libraries tree_test) = "32");
	assert (run_image (collection {|
module Scores = Dict(Int)
module Numbers = Set(Float)
def main: int =
  let scores = Scores.insert 1 42 Scores.empty
  let numbers = Numbers.insert 1.5 Numbers.empty
  if Numbers.mem 1.5 numbers then Option.get_or 0 (Scores.find 1 scores) else 0
|}) = "42");
	let numeric_keys = {|
module Keys = Set(Int)
module Scores = Dict(Float)
def main: int =
  let keys = Keys.insert 2 (Keys.singleton 1)
  let nan = 0.0 / 0.0
  let scores = Scores.insert nan 42 (Scores.singleton 1.5 7)
  if Keys.mem 2 keys then Option.get_or 0 (Scores.find nan scores) else 0
|} in
	List.iter (fun stage ->
		let check text expected = assert (run_image (collection ~stage text) = expected) in
		check "def main: int = Int.compare (-576460752303423488) 576460752303423487" "-1";
		check "def main: int = Int.compare 576460752303423487 (-576460752303423488)" "1";
		check "def main: int = Float.compare (-0.0) 0.0" "0";
		check "def main: int = Float.compare (0.0 / 0.0) 1.0" "-1";
		check "def main: int = Float.compare 1.0 (0.0 / 0.0)" "1";
		check numeric_keys "42") [Fold.Off; Fold.Full];
	let collection_prelude = {|
import Stdlib
open Stdlib
module IntKey = struct
  type t =
    | Key: int -> t
  def compare (left: t) (right: t): int =
    match left with
    | Key left_number =>
      match right with
      | Key right_number =>
        if left_number < right_number then 0 - 1 else if left_number > right_number then 1 else 0
end
module IntDict = Dict(IntKey)
module IntSet = Set(IntKey)
module ReverseKey = struct
  type t = IntKey.t
  def compare (left: t) (right: t): int = IntKey.compare right left
end
module ReverseSet = Set(ReverseKey)
module GroupKey = struct
  type t = IntKey.t
  def compare (left: t) (right: t): int =
    match left with
    | IntKey.Key left_number =>
      match right with
      | IntKey.Key right_number =>
        if left_number / 10 < right_number / 10 then 0 - 1 else if left_number / 10 > right_number / 10 then 1 else 0
end
module GroupDict = Dict(GroupKey)
module GroupSet = Set(GroupKey)
def score (flag: bool): int = if flag then 1 else 0
def key_number (key: IntKey.t): int =
  match key with
  | IntKey.Key number => number
def entry_score (acc: int) (entry: IntKey.t * int): int =
  let (key, value) = entry
  acc * 1000 + key_number key * 100 + value
def key_score (acc: int) (key: IntKey.t): int = acc * 10 + key_number key
|} in
	let check_collection text =
		List.iter (fun stage ->
			try assert (run_image (link ~stage libraries (collection_prelude ^ text)) = "42")
			with exn -> failwith (Printf.sprintf "collection test failed: %s\n%s" (Printexc.to_string exn) text))
			[Fold.Off; Fold.Fans; Fold.Full] in
	check_collection {|
def main: int =
  let original = IntDict.from_list (List.Cons (IntKey.Key 4, 40) (List.Cons (IntKey.Key 2, 20) (List.Cons (IntKey.Key 6, 60) (List.Cons (IntKey.Key 5, 50) (List.Cons (IntKey.Key 7, 70) List.Nil)))))
  let updated = IntDict.insert (IntKey.Key 2) 22 original
  let removed = IntDict.remove (IntKey.Key 4) updated
  let removed = IntDict.remove (IntKey.Key 7) removed
  let removed = IntDict.remove (IntKey.Key 99) removed
  match IntDict.find (IntKey.Key 2) original with
  | Option.None => 0
  | Option.Some old =>
    match IntDict.find (IntKey.Key 2) removed with
    | Option.None => 0
    | Option.Some current =>
      let total = score (old = 20) + score (current = 22) + score (IntDict.size original = 5) + score (IntDict.size removed = 3) + score (IntDict.mem (IntKey.Key 4) original) + score (IntDict.mem (IntKey.Key 5) removed)
      if total = 6 then if IntDict.mem (IntKey.Key 4) removed then 0 else 42 else 0
|};
	check_collection {|
def main: int =
  let dict = IntDict.from_list (List.Cons (IntKey.Key 3, 30) (List.Cons (IntKey.Key 1, 10) (List.Cons (IntKey.Key 2, 20) (List.Cons (IntKey.Key 2, 21) List.Nil))))
  if List.foldl entry_score 0 (IntDict.to_list dict) = 110221330 then 42 else 0
|};
	check_collection {|
def main: int =
  let left = IntSet.from_list (List.Cons (IntKey.Key 3) (List.Cons (IntKey.Key 1) (List.Cons (IntKey.Key 2) (List.Cons (IntKey.Key 2) List.Nil))))
  let removed = IntSet.remove (IntKey.Key 2) left
  let total = score (List.foldl key_score 0 (IntSet.to_list left) = 123) + score (IntSet.size left = 3) + score (IntSet.size removed = 2) + score (IntSet.mem (IntKey.Key 2) left)
  if total = 4 then if IntSet.mem (IntKey.Key 2) removed then 0 else 42 else 0
|};
	check_collection {|
def main: int =
  let left = IntSet.from_list (List.Cons (IntKey.Key 1) (List.Cons (IntKey.Key 2) List.Nil))
  let right = IntSet.from_list (List.Cons (IntKey.Key 2) (List.Cons (IntKey.Key 3) List.Nil))
  if List.foldl key_score 0 (IntSet.to_list (IntSet.union left right)) = 123 then 42 else 0
|};
	check_collection {|
def main: int =
  let left = IntSet.from_list (List.Cons (IntKey.Key 1) (List.Cons (IntKey.Key 2) List.Nil))
  let right = IntSet.from_list (List.Cons (IntKey.Key 2) (List.Cons (IntKey.Key 3) List.Nil))
  if List.foldl key_score 0 (IntSet.to_list (IntSet.intersection left right)) = 2 then 42 else 0
|};
	check_collection {|
def main: int =
  let left = IntSet.from_list (List.Cons (IntKey.Key 1) (List.Cons (IntKey.Key 2) List.Nil))
  let right = IntSet.from_list (List.Cons (IntKey.Key 2) (List.Cons (IntKey.Key 3) List.Nil))
  if List.foldl key_score 0 (IntSet.to_list (IntSet.difference left right)) = 1 then 42 else 0
|};
	check_collection {|
def main: int =
  let dict = IntDict.singleton (IntKey.Key 1) 7
  let set = IntSet.singleton (IntKey.Key 1)
  let total = score (IntDict.is_empty (IntDict.remove (IntKey.Key 1) dict)) + score (IntSet.is_empty (IntSet.remove (IntKey.Key 1) set)) + score (IntDict.size dict = 1) + score (IntSet.size set = 1) + score (IntDict.mem (IntKey.Key 1) dict) + score (IntSet.mem (IntKey.Key 1) set)
  if total = 6 then if IntDict.mem (IntKey.Key 2) dict then 0 else if IntSet.mem (IntKey.Key 2) set then 0 else 42 else 0
|};
	check_collection {|
def main: int =
  let left = ReverseSet.from_list (List.Cons (IntKey.Key 1) (List.Cons (IntKey.Key 2) (List.Cons (IntKey.Key 3) List.Nil)))
  let right = ReverseSet.from_list (List.Cons (IntKey.Key 2) (List.Cons (IntKey.Key 4) List.Nil))
  let total = score (List.foldl key_score 0 (ReverseSet.to_list left) = 321) + score (List.foldl key_score 0 (ReverseSet.to_list (ReverseSet.intersection left right)) = 2) + score (List.foldl key_score 0 (ReverseSet.to_list (ReverseSet.difference left right)) = 31)
  if total = 3 then 42 else 0
|};
	check_collection {|
def main: int =
  let dict = GroupDict.from_list (List.Cons (IntKey.Key 21, 1) (List.Cons (IntKey.Key 22, 42) List.Nil))
  match GroupDict.find (IntKey.Key 29) dict with
  | Option.None => 0
  | Option.Some value =>
    if GroupDict.size dict = 1 then if List.foldl entry_score 0 (GroupDict.to_list dict) = 2242 then value else 0 else 0
|};
	check_collection {|
def main: int =
  let left = IntDict.remove (IntKey.Key 2) (IntDict.insert (IntKey.Key 1) 1 (IntDict.singleton (IntKey.Key 2) 2))
  let right = IntDict.remove (IntKey.Key 1) (IntDict.insert (IntKey.Key 2) 2 (IntDict.singleton (IntKey.Key 1) 1))
  let total = score (IntDict.size left = 1) + score (IntDict.mem (IntKey.Key 1) left) + score (IntDict.size right = 1) + score (IntDict.mem (IntKey.Key 2) right)
  if total = 4 then 42 else 0
|};
		check_collection {|
def main: int =
  let left = GroupSet.from_list (List.Cons (IntKey.Key 21) (List.Cons (IntKey.Key 22) List.Nil))
  let right = GroupSet.singleton (IntKey.Key 29)
  if List.foldl key_score 0 (GroupSet.to_list (GroupSet.union left right)) != 22 then 0
  else if List.foldl key_score 0 (GroupSet.to_list (GroupSet.intersection left right)) != 22 then 0
  else if GroupSet.is_empty (GroupSet.difference left right) then 42 else 0
|};
		let sizes = build "sizes" libraries ~signature:{|
val next: Nat.t -> Nat.t
val pair: Vector.t<int>(next (Succ Zero))|} {|
import Stdlib
open Stdlib
@total
def next (n: nat): nat = Succ n
def pair: vector<int>(next (Succ Zero)) = VCons 1 (VCons 42 VNil)|} in
	assert (run_image (link (sizes :: libraries) {|
import Sizes
import Stdlib
open Stdlib
def main: int = Vector.head (Vector.tail Sizes.pair)|}) = "42");
		List.iter (fun text -> assert (rejects (fun () -> collection (text ^ "\ndef main: int = 0")))) [
			"def plain (n: nat): nat = n\ndef xs: vector<int>(plain Zero) = VNil";
			"@total\ndef loop (n: nat): nat = loop n";
			"@total\ndef first (n: nat): nat = n\nand second (n: nat): nat = second n";
			"def plain (n: nat): nat = n\n@total\ndef wrapper (n: nat): nat = plain n";
			"def wrong {m: nat} {n: nat} (xs: vector<int>(m)): vector<int>(Nat.add m n) = xs";
			"def wrong: vector<int>(Nat.add Zero (Succ Zero)) = VNil";
		];
	List.iter (fun stage ->
		let check text expected = assert (run_image (collection ~stage text) = expected) in
						check {|
@total
def first (n: nat): nat =
  match n with
  | Zero => Zero
  | Succ rest => Succ (second rest)
and second (n: nat): nat =
  match n with
  | Zero => Zero
  | Succ rest => Succ (first rest)
def total (total: int): int =
  total
def xs: vector<int>(second (Succ (Succ Zero))) = Vector.append (VCons 40 VNil) (VCons 2 VNil)
def main: int = total (Vector.head xs + Vector.head (Vector.tail xs))|} "42";
						check {|
def xs: vector<int>(Succ (Succ Zero)) = Vector.replicate (Nat.add (Succ Zero) (Succ Zero)) 21
def main: int = Vector.foldl (fun acc x => acc + x) 0 xs|} "42";
		check {|
def step (n: int): option<int * int> = if n > 3 then None else Some (n, n + 1)
def xs: list<int> = List.unfold 1 step
def main: int =
  let left = List.foldl (fun acc x => acc * 10 + x) 0 xs
  let right = List.foldr (fun x acc => acc * 10 + x) 0 xs
  left * 1000 + right|} "123321";
		check {|
def xs: List.t<int> = List.initialize 5 (fun i => i)
def main: int =
  let ys = List.reverse (List.filter (fun x => x > 1) xs)
  let zs = List.append (List.take 1 ys) (List.drop 2 ys)
  List.foldl (fun acc x => acc * 10 + x) 0 zs|} "42";
		check {|
def scale (factor: int) (x: int): int = factor * x
def times (f: int -> int) (n: int) (acc: int): int = if n <= 0 then acc else times f (n - 1) (f acc)
def via (f: int -> int) (n: int): int = times f n 1
def powers (factor: int) (xs: list<int>): list<int> = List.map (via (scale factor)) xs
def main: int = List.foldl (fun acc x => acc + x) 0 (powers 3 (List.initialize 5 (fun idx => idx)))|} "121";
		check {|
def main: int =
  let empty = List.initialize (-1) (fun i => i)
  Option.get_or 40 (List.head empty) + List.length (List.zip (List.replicate 2 true) (List.replicate 3 false))|} "42";
		check {|
def xs: vector<int>(Succ (Succ Zero)) = Vector.initialize (Succ (Succ Zero)) (fun i => 10 + i)
def ys: Vector.t<int>(Succ (Succ Zero)) = VCons 10 (VCons 11 VNil)
def main: int =
  let sums = Vector.map2 (fun x y => x + y) xs ys
  Vector.head sums + Vector.head (Vector.tail sums)|} "42";
		check {|
def main: int =
  let n = Nat.add (Nat.of_int 2) (Succ Zero)
  let xs = Vector.unfold n 1 (fun i => (i, i + 1))
  let ys = Vector.map (fun x => x * 7) xs
  Vector.foldr (fun x acc => x + acc) 0 ys|} "42";
		check {|
def main: int =
  let xs = Vector.replicate (Succ (Succ Zero)) 21
  Vector.foldl (fun acc x => acc + x) 0 xs + List.length (Vector.to_list VNil<int>)|} "42")
		[Fold.Off; Fold.Full];
	assert (rejects (fun () -> collection "def main: int = Vector.head VNil<int>"));
	assert (rejects (fun () -> collection "def main: int = Vector.length (Vector.zip (VCons 1 VNil) VNil<int>)"));
	let floats = build "float" [options] ~signature:(read "../stdlib/float.opti") (read "../stdlib/float.opt") in
	let float_client stage text = link ~stage [floats; options] ("import Float\n" ^ text) in
	List.iter (fun stage ->
		let check text expected = assert (run_image (float_client stage text) = expected) in
		check "def neg (x:float): float = -x\ndef main: float = neg (1.25e1 * 2.0 - 1.5) % 4.0" "-3.5";
		check "def main: float = Float.pow (-2.0) (-3) + Float.powf 9.0 0.5" "2.875";
		check "def main: float = Float.pow (-1.0) 9007199254740993" "-1";
		check "def main: float = Float.exp (Float.log 1.0) + Float.floor 1.9 + Float.ceiling 2.1 + Float.round (-2.5)" "2";
		check "def main: int = Float.to_int (Float.of_int 43 / 2.0)" "21";
		check "def main: int = Float.to_int (1.0 / 0.0)" "0";
		check "def main: float = (1.0 + 1e-15) - 1.0" "0";
		check "def main: bool = 1.0000000000000002 = 1.0" "1";
		check "def main: bool = -0.0 = 0.0" "1";
		List.iter (fun op ->
			check ("def main: bool = 0.0 / 0.0 " ^ op ^ " 1.0") (if op = "!=" then "1" else "0"))
			["="; "!="; "<"; "<="; ">"; ">="];
		check "def main: bool = if -2.0 < -1.0 then 1.5 >= 1.5 else false" "1") [Fold.Off; Fold.Full];
	List.iter (fun text -> assert (rejects (fun () -> float_client Fold.Full text))) [
		"def main: float = 1 + 2.0"; "def main: bool = 1.0 = 1";
		"def main: float = Float.pow 2.0 3.0"; "def main: float = Float.powf 2.0 3";
	];
	let result = build "result" [] ~signature:(read "../stdlib/result.opti") (read "../stdlib/result.opt") in
	let ints = build "int" [options] ~signature:(read "../stdlib/int.opti") (read "../stdlib/int.opt") in
	let bools = build "bool" [options] ~signature:(read "../stdlib/bool.opti") (read "../stdlib/bool.opt") in
	List.iter (fun stage ->
		let check text expected =
			let imports = "import Option\nimport Result\nimport Int\nimport Float\nimport Bool\n" in
			assert (run_image (link ~stage [options; result; ints; floats; bools] (imports ^ text)) = expected) in
		let conversion name (input, expected) =
			check (Printf.sprintf {|def main: string = Option.get_or "invalid" (Option.map %s.to_string (%s.parse "%s"))|}
				name name input) (Printf.sprintf "%S" expected) in
		List.iter (conversion "Int") [
			"+0042", "42"; "-576460752303423488", "-576460752303423488";
			"576460752303423487", "576460752303423487"; "576460752303423488", "invalid";
			"-576460752303423489", "invalid"; "", "invalid"; "-", "invalid"; "1.0", "invalid";
		];
		List.iter (conversion "Float") [
			"-12,5", "-12.5"; "+0.1", "0.1"; "-0.0", "-0"; "42", "42";
			".", "invalid"; "1,2.3", "invalid"; "1e3", "invalid"; "1\\0", "invalid";
		];
		List.iter (conversion "Bool") [
			"true", "true"; "false", "false"; "True", "invalid"; "false ", "invalid"; "1", "invalid";
		];
		check {|
def add (text: string): Option.t<int> =
  do Option
    let! value = Int.parse text
    return value + 1
def main: int = Option.get_or 0 (add "40") + Option.get_or 1 (add "bad")|} "42";
		check {|
def inc (x: int): int = x + 1
def main: int =
  let ok = Result.map inc (Result.Ok<int,int> 19)
  let err = Result.map_error inc (Result.Err<int,int> 20)
  match err with
  | Result.Ok _ => 0
  | Result.Err n => Result.get_or 0 ok + Result.get_or 1 err + n|} "42") [Fold.Off; Fold.Full];
	let lists = build "list" [options] ~signature:(read "../stdlib/list.opti") (read "../stdlib/list.opt") in
	let io = build "io" [result; lists; options] ~signature:(read "../stdlib/io.opti") (read "../stdlib/io.opt") in
	let io_client stage text = link ~stage [io; result; lists; options] ("import Io\n" ^ text) in
	let io_main body =
		"def main: Io.t<unit> =\n  do Io\n" ^
		(String.split_on_char '\n' body |> List.map (fun line -> "    " ^ line) |> String.concat "\n") in
	let action stage body = io_client stage (io_main body) in
	let io_work = io_client Fold.Off {|
def spin (n: int) (acc: int): int = if n <= 0 then acc else spin (n - 1) (acc + 1)
def main: Io.t<unit> =
  do Io
    let! line = Io.get_line
    let! _ = Io.put_str "before:"
    return! Io.put_line (if spin 5000 42 - spin 5000 0 = 42 then line else "bad")
|} in
	List.iter (fun workers ->
		assert (run_bytes ~workers ~auto:2 ~min_tasks:1 "ok\n" io_work = "before:ok\n")) [4; 8];
	let io_records = io_client Fold.Off {|
external length: string -> int = "LEN"
def work (n: int) (acc: int): int =
  if n <= 0 then acc else work (n - 1) (acc + 1)
def count (line: string) (n: int): int =
  if n >= length line then 0
  else work (if n = 1 then 50000 else 5000) n - count line (n + 1)
def main: Io.t<unit> =
  do Io
    let! line = Io.get_line
    return! Io.put_line (if count line 0 = -45004 then "yes" else "no")
|} in
	assert (run_bytes ~workers:4 ~auto:1 ~min_tasks:6 "abcdefgh\n" io_records = "yes\n");
	let io_echo = io_client Fold.Off {|
def forever (n: int): int = forever (n + 1)
def main: Io.t<unit> =
  do Io
    let! line = Io.get_line
    return! Io.put_line (if true then line else if forever 0 + forever 1 = 0 then "bad" else "no")
|} in
	assert (run_bytes ~auto:0 "echo\n" io_echo = "echo\n");
	assert (run_image (link [result] {|
import Result
def main: int =
    let result: Result.t<int, string> =
      do Result
        let! x = Result.Err<int, string> "stop"
        return x
    match result with
    | Result.Ok _ => 0
    | _ => 42|}) = "42");
	assert (run_image (link [] "def main: int =\n  match 0 with\n  | _ => 42") = "42");
	assert (run_image (link [] "def main: int =\n  match 0 : int with\n  | _ => 42") = "42");
	assert (rejects (fun () -> link [] "def main: int =\n  match 0 : bool with\n  | _ => 42"));
	List.iter (fun arms -> assert (rejects (fun () -> link [result]
		("import Result\ndef main: int =\n  match Result.Ok<int, int> 2 with\n" ^ arms)))) [
		"  | _ => 1\n  | Result.Ok x => x";
		"  | Result.Ok x => x\n  | Result.Err _ => 0\n  | _ => 1";
	];
	List.iter (fun stage ->
		assert (run_bytes ~failure:"Io.get_line_handle: End of file\n" ""
			(io_client stage "def main: Io.t<unit> = Io.bind Io.get_line Io.put_line") = "");
		assert (run_bytes "" (io_client stage {|
def invalid (err: Io.error): Io.t<unit> =
  match err.kind with
  | Io.InvalidArgument => Io.put_str err.operation
  | _ => Io.fail err
def main: Io.t<unit> =
  do Io
    let! _ = Io.catch (Io.write_handle Io.stdin "x") invalid
    return! Io.catch (Io.bind (Io.read_handle Io.stdin (-1)) Io.put_str) invalid
|}) = "Io.write_handleIo.read_handle");
		assert (run_bytes "" (io_client stage {|
def main: Io.t<unit> =
  Io.catch (Io.finally (Io.bind Io.get_line Io.put_str) (Io.close_handle Io.stdout)) (fun err => Io.put_str err.operation)|}) = "Io.get_line_handle");
		let file = Filename.temp_file ~temp_dir:"." "optimal-io" ".bin" in
		Fun.protect ~finally:(fun () -> if Sys.file_exists file then Sys.remove file) (fun () ->
			Sys.remove file;
			let program body = io_client stage (Printf.sprintf
				"def path: string = %S\n%s" file (io_main body)) in
			let create = program {|  return! Io.write_file path "a\0b"|} in
			assert (not (Sys.file_exists file));
			assert (run_bytes "" create = "" && read file = "a\000b");
			assert (run_bytes "" (program {|
  let! file = Io.open_file path Io.Write
  let! _ = Io.write_handle file "x"
  let! _ = Io.write_handle file "y"
  let! _ = Io.flush_handle file
  return! Io.close_handle file|}) = "" && read file = "xy");
			assert (run_bytes "" (program {|
  let! _ = Io.append_file path "z"
  let! bytes = Io.read_file path
  return! Io.put_line bytes|}) = "xyz\n");
			assert (run_bytes "" (program {|
  let! stale = Io.with_file path Io.Append Io.return
  return! Io.catch (Io.write_handle stale "bad") (fun err => Io.put_str err.operation)|}) = "Io.write_handle");
			assert (run_bytes "" (program {|
  let! stale = Io.open_file path Io.Append
  let! _ = Io.close_handle stale
  let! fresh = Io.open_file path Io.Append
  let! _ = Io.catch (Io.write_handle stale "bad") (fun err => Io.put_str err.operation)
  return! Io.close_handle fresh|}) = "Io.write_handle");
			assert (run_bytes "" (program {|
  return! Io.catch (Io.write_file (path ++ "\0suffix") "bad") (fun err => Io.put_str err.operation)|}) = "Io.open_file");
			assert (read file = "xyz"));
		assert (run_bytes "abc\ndef" (action stage {|
  let! line = Io.get_line
  let! _ = Io.put_line line
  let! rest = Io.read_handle Io.stdin 3
  return! Io.put_str rest|}) = "abc\ndef");
		assert (run_bytes "" (io_client stage {|
def handle (err: Io.error): Io.t<unit> =
  match err.kind with
  | Io.EndOfFile => Io.put_str err.operation
  | _ => Io.fail err
def main: Io.t<unit> = Io.catch (Io.finally (Io.bind Io.get_line Io.put_line) (Io.put_str "cleanup:")) handle|}) = "cleanup:Io.get_line_handle");
		assert (run_bytes "" (io_client stage {|
import Result
def main: Io.t<unit> =
  do Io
    match! Io.return (Result.Ok<int, string> 42) with
    | Result.Err _ => return! Io.put_str "bad"
    | _ => return! Io.put_str "ok"
|}) = "ok");
		assert (run_bytes "" (action stage {|
  let unused = Io.write "unused"
  let message = Io.write "hello"
  let! _ = message
  let! _ = message
  return ()|}) = "hellohello");
		assert (run_bytes "a\000b" (action stage {|
  let! bytes = Io.read
  let! count = Io.write bytes
  let! _ = Io.write (if count = 3 then "ok\n" else "bad")
  return ()|}) = "a\000bok\n");
		assert (run_bytes "" (action stage {|
  let! bytes = Io.read
  let! result = Io.return (bytes ++ "done")
  let! _ = Io.write result
  return ()|}) = "done")) [Fold.Off; Fold.Full];
	List.iter (fun text -> assert (rejects (fun () -> io_client Fold.Full text))) [
		"def main: Io.t<string> = Io.read";
		"def main: Io.world -> Io.world = fun token => token";
		"def main: Io.t<unit> = Io.Action<unit> (fun token => (token, ()))";
		"def main: int = Io.stdout";
		"def main: Io.handle = Io.Handle 1";
		"external raw : string -> int = \"OPEN\"\ndef main: int = 0";
	];
	assert (rejects (fun () -> build "io" [] {|external raw : string -> int = "WRITE"|}));
	let counter signature = build "counter" [] ~signature {|
type t =
  | Count: int -> t
def hidden (x:int): int = x + 1
def start: t = Count 41
def next (value:t): int =
  match value with
  | Count n => hidden n
|} in
	let public = counter {|
sig
  type t
  val start: t
  val next: t -> int
end
|} in
	let client body = link [public] ("import Counter\nopen Counter\ndef main: int = " ^ body) in
	assert (run_image (client "Counter.next start") = "42");
	List.iter (fun body -> assert (rejects (fun () -> client body)))
		["Counter.hidden 41"; "hidden 41"; "next (Counter.Count 41)"; "next (Count 41)"];
	List.iter (fun signature -> assert (rejects (fun () -> counter signature))) [
		"val missing: int";
		"type t\nval next: t -> bool";
		"type t =\n  | Count: bool -> t";
		"val start: int\nval start: int";
		"signature Missing";
	];
	assert (rejects (fun () -> link [counter ""] "import Counter\ndef main: int = Counter.hidden 41"));
	let constructors = {|
type example =
  | A : int -> bool -> example
  | B : int * bool -> example
  | C : (int -> int) -> example
def read (value: example): int =
  match value with
  | A number flag => if flag then number else 0
  | B (number, _) => number
  | C callback => callback 2
def use (make: int -> bool -> example): int = read (make 10 true)
|} in
	let check_both text =
		assert (native (surface text) = "42");
		assert (run_image (link ~stage:Fold.Off [] text) = "42") in
	let apply = "def apply<'a,'b> (f:'a -> 'b) (x:'a): 'b = f x\n" in
	let implicit = apply ^ "def main: int = apply (fun x => x + 1) 41" in
	let explicit = apply ^ "def main: int = apply<int,int> (fun (x:int) => x + 1) 41" in
	assert (surface implicit = surface explicit);
	check_both implicit;
	let add params = "def add: int -> int -> int = fun " ^ params ^ " => x - y\ndef main: int = add 45 3" in
	List.iter (fun (first, second) ->
		let grouped = add (first ^ " " ^ second) in
		assert (Lang.parse grouped = Lang.parse (add (first ^ " => fun " ^ second)));
		check_both grouped) ["x", "y"; "(x:int)", "(y:int)"; "(x:int)", "y"; "x", "(y:int)"];
	assert (run_image (link [] {|
signature Op = sig
  val step: int -> int
end
module Inc = struct
  def step (x:int): int = x + 1
end
module Double = struct
  def step (x:int): int = x + x
end
module Compose : functor (X: Op) (Y: Op) -> Op = functor (X: Op) (Y: Op) => struct
  def step (x:int): int = X.step (Y.step x)
end
module Run = Compose(Double)(Inc)
def main: int = Run.step 20
|}) = "42");
	check_both {|
def main: int =
  let zero = fun x => x = 0
  if zero 0 then 42 else 0
|};
	check_both (apply ^ {|
type person = { age:int }
def main: int = apply (fun p => p.age) { age = 42 }
|});
	check_both (apply ^ {|
def id<'a> (x:'a): 'a = x
def use<'a> (x:'a): 'a = apply id x
def main: int =
  let f: int -> int = fun x => x
  let (n, flag) = id (use 42, use true)
  if flag then apply f n else 0
|});
	let effects = build "effects" [] ~signature:{|
type option<'a> =
  | None : option<'a>
  | Some : 'a -> option<'a>
module Maybe : sig
  val return<'a>: 'a -> option<'a>
  val bind<'a,'b>: option<'a> -> ('a -> option<'b>) -> option<'b>
end
val get: option<int> -> int
|} {|
type option<'a> =
  | None : option<'a>
  | Some : 'a -> option<'a>
module Maybe = struct
  def return<'a> (value:'a): option<'a> = Some<'a> value
  def bind<'a,'b> (value:option<'a>) (next:'a -> option<'b>): option<'b> =
    match value with
    | None => None<'b>
    | Some x => next x
end
def get (value:option<int>): int =
  match value with
  | None => 0
  | Some n => n
|} in
	let computation = {|
import Effects
open Effects
def choose (flag: bool): option<int> =
  do Effects.Maybe // qualified module
    let! base = Maybe.return 20
    let! delta: int = Maybe.return 1
    let total = base + delta
    match! Maybe.return (if flag then Some<int> total else None<int>) with
    | None => return! Maybe.return 21
    | Some x =>
      let! y = Maybe.return x
      return y
def main: int = get (choose true) + get (choose false)
|} in
	List.iter (fun stage -> assert (run_image (link ~stage [effects] computation) = "42"))
		[Fold.Off; Fold.Full];
	let cases prefix = link ~stage:Fold.Off [effects] ("import Effects\nopen Effects\ndef main: int =\n  let result =\n    do Maybe\n" ^ prefix ^ {|
      | None => return 0
      | Some x => return x
  get result|}) in
	let short = cases "      match! Maybe.return (Some<int> 42) with" in
	let long = cases "      let! item = Maybe.return (Some<int> 42)\n      match item with" in
	assert (short = long);
	assert (run_image short = "42");
	assert (run_image (link [effects] {|
import Effects
open Effects
def main: int =
  let result =
    do Maybe
      let! x = None<int>
      return x + 1
  get result
|}) = "0");
	List.iter (fun text -> assert (rejects (fun () -> link [effects] text))) [
		apply ^ "def main: int = apply (fun x => x + 1) true";
		"def main: int =\n  let f = fun x => x x\n  0";
		"def id<'a> (x:'a): 'a = x\ndef main: int =\n  let unused = id\n  0";
		"def main: int =\n  do Missing\n    return! 42";
		"module Bad = struct\n  def bind: int = 0\n  def return (x:int): int = x\nend\ndef main: int =\n  do Bad\n    return! 42";
		"module Bad = struct\n  def return (x:int): int = x\nend\ndef main: int =\n  do Bad\n    return 42";
		"import Effects\nopen Effects\ndef main: option<int> =\n  do Maybe\n    let! x:bool = Maybe.return 42\n    return 1";
		"import Effects\nopen Effects\ndef main: option<int> =\n  do Maybe\n    return! 42";
	];
	let person = "type person =\n  { name: string; age: int }\n" in
	check_both (person ^ {|
type box<'a> = { value: 'a }
def loop: string = loop
def next (age:int): int = age + 1
def main: int =
  let p = { age = 41; name = loop }
  let b: box<person> = { value = p }
  next b.value.age
|});
	check_both {|
type left = {
  value: int;
  extra: int * bool;
}
type right = { value: int; extra: int * bool }
def read (r:right): int =
  let (n, _) = r.extra
  n + r.value
def main: int = read { extra = (2, true); value = 40 }
|};
	let people = build "people" [] ~signature:(person ^ "val ada: person\nval age: person -> int") (person ^ {|
def ada: person = { name = "Ada"; age = 41 }
def age
    (p:person)
    : int =
  p.age
|}) in
	assert (run_image (link [people] {|
import People
def main: int = People.age { name = People.ada.name; age = People.ada.age + 1 }
|}) = "42");
	let hidden = {|
signature Abstract = sig
  type person
  val ada: person
end
module People : Abstract = struct
  type person = { age: int }
  def ada: person = { age = 42 }
end
|} in
	List.iter (fun text -> assert (rejects (fun () -> link [] text))) [
		hidden ^ "def main: int = People.ada.age";
		hidden ^ "def main: People.person = { age = 42 }";
		"type bad = { age:int; age:int }\ndef main: int = 0";
		person ^ "def main: person = { age = 1; age = 2 }";
		person ^ "def main: person = { age = 42 }";
		person ^ "def main: person = { age = true; name = \"Ada\" }";
		person ^ "def main: person = { age = 42; name = \"Ada\"; id = 1 }";
		person ^ "def main (p:person): int = p.id";
		person ^ "type other = { name:string; age:int }\ndef main (p:person): other = p";
		person ^ "type other = { name:string; age:int }\ndef main: int = { name = \"Ada\"; age = 42 }.age";
		"signature S = sig\n  type t = { x:int }\nend\nmodule M : S = struct\n  type t = { y:int }\nend\ndef main: int = 0";
	];
	check_both (constructors ^ {|
def main: int =
  let number = 20
  let partial = A number
  let number = 9
  use A + read (partial true) + read (B (number, false)) + read (C (fun (value:int) => value + 1))
|});
	check_both {|
type option<'a> =
  | None : option<'a>
  | Some : 'a -> option<'a>
def loop: int = loop
def first<'a,'b> ((item,_): 'a * 'b): 'a = item
def main: int =
  let ((left, _), _, right) = ((10, loop), loop, 30)
  let add ((x, y): int * int) = x + y
  let apply = fun ((x, _): int * bool) => x + 1
  match Some<int * (int * bool)> (add (left, right), (1, true)) with
  | None => 0
  | Some (total, (extra, flag)) => first<int,int> (total, loop) + apply (extra, flag)
|};
	check_both {|
type list<'a> =
  | Nil : list<'a>
  | Cons : 'a -> list<'a> -> list<'a>
type option<'a> =
  | None : option<'a>
  | Some : 'a -> option<'a>
def uncons<'a> (xs:list<'a>): option<'a * list<'a>> =
  match xs with
  | Nil => None
  | Cons x rest => Some (x, rest)
def main: int =
  let prepend = Cons 42
  match uncons<int> (prepend Nil) with
  | None => 0
  | Some (x, _) => x
|};
	let option = "type option<'a> =\n  | None: option<'a>\n  | Some: 'a -> option<'a>\n" in
	List.iter (fun value -> assert (rejects (fun () -> link []
		(option ^ "def main: int =\n  let unused = " ^ value ^ "\n  42"))))
		["None"; "Some<bool> 42"; "Some<int,bool> 42"];
	let capture = {|
type pair<'a> =
  | Pair : 'a -> 'a -> pair<'a>
def bad<'a> (x:'a): 'a -> pair<'a> =
  let keep = Pair<'a> x
  if true then keep else keep
def main: pair<int> = bad<int> 1 2
|} in
	let checked = surface capture in
	assert (rejects (fun () -> Compile.executable checked));
	let producer = build "producer" [] ~signature:"val triple: int * bool * int" {|
type local =
  | Only : local
def triple: int * bool * int = (19, true, 23)
|} in
	let consumer = build "consumer" [] ~signature:"val read: int * bool * int -> int" {|
def read (value:int * bool * int): int =
  match value with
  | (left, flag, right) => if flag then left + right else 0
|} in
	assert (run_image (link [consumer; producer] {|
import Producer
import Consumer
def main: int = Consumer.read Producer.triple
|}) = "42");
	List.iter (fun text -> assert (rejects (fun () -> link [] text))) [
		"type wrong =\n  | Wrong : int\ndef main: int = 0";
		"type wrong<'a> =\n  | Wrong : wrong<int>\ndef main: int = 0";
		constructors ^ "def main: example = A (1, true)";
		constructors ^ "def main: example = B 1 true";
		constructors ^ "def main: example = A 1 true true";
		"def main: int * int * int = (1, (2, 3))";
		"def main: (int * int) * int = (1, 2, 3)";
		"def main: int =\n  let (x, y) = (1, 2, 3)\n  x";
		"def main: int =\n  let (x, (x, _)) = (1, (2, 3))\n  x";
		"def main: int =\n  let (_, _) = (1, 2)\n  _";
	];
		let strings = build "string" [] ~signature:(read "../stdlib/string.opti") (read "../stdlib/string.opt") in
		let data = build "data" [] ~signature:"val bytes: string" {|def bytes: string = "\xFF\0λ"|} in
		let string_client stage text = link ~stage [strings; data] ("import String\nimport Data\n" ^ text) in
		List.iter (fun stage ->
			let check text expected = assert (run_image (string_client stage text) = expected) in
			check {|def main: int = String.length "λ"|} "2";
			check {|def main: int = String.index_of_byte 255 Data.bytes|} "0";
			check {|def main: int = String.index_of_byte 0 "λ\0x"|} "2";
			check {|def main: int = String.index_of_byte 256 "\0"|} "-1";
			check {|def main: int = String.index_of_byte 97 "bbb"|} "-1";
			check {|def main: int = String.index_of_slice "aab" "aaaabaab"|} "2";
			check {|def main: int = String.index_of_slice "\0λ" Data.bytes|} "1";
			check {|def main: int = String.index_of_slice "" ""|} "0";
			check {|def main: int = String.index_of_slice "abc" "ab"|} "-1";
			check {|def main: int = String.get "λ" 1|} "187";
			check {|def main: int = String.get "x" (-1) + String.get "x" 1|} "0";
			check {|def main: int = String.get Data.bytes 0|} "255";
			check {|def main: int = String.compare "a\0b" "a\0c"|} "-1";
			check {|def main: int = String.compare (String.byte (-1)) "a"|} "1";
			check {|def main: string = String.slice 2 8 Data.bytes|} "\"λ\"";
			check {|def main: string = String.append "" (String.byte 321) ++ "\0b"|} "\"A\000b\"";
			check {|
def main: int =
  let s = String.byte 65 ++ "bc"
  let at = String.get s
  if String.starts_with "Ab" s then at 2 else 0
|} "99") [Fold.Off; Fold.Full];
		List.iter (fun text -> assert (rejects (fun () -> build "bad" [] text))) [
			{|external bad : int -> int = "LEN"|};
			{|external bad : string -> int = "GET"|};
			{|external bad : string -> int -> string = "GET"|};
			{|external bad : int -> int = "CALL"|};
			{|def bad: string = "x" ++ 1|};
			{|def bad: bool = "x" = "x"|};
		];
		List.iter (fun text -> assert (try ignore (Lang.parse ("def main: string = " ^ text)); false
			with Lang.Error _ -> true)) [{|"unfinished|}; {|"\q"|}; {|"\xF"|}; {|"\u{D800}"|}];
				let inferred = {|
type bit =
  | Off : bit
  | On : bit
def choose (flag: bit) (x: int): int =
  let value = match flag with
    | Off => 0
    | On => x
  value
and run (x: int): int = choose On x
def main: int = run 42
|} in
				let explicit = {|
type bit =
  | Off : bit
  | On : bit
def choose: bit -> int -> int = fun (flag: bit) => fun (x: int) =>
  let value: int = match flag: int with
    | Off => 0
    | On => x
  value
and run: int -> int = fun (x: int) => choose On x
def main: int = run 42
|} in
				assert (surface inferred = surface explicit);
				assert (run_image (link [] inferred) = "42");
				let local = {|
def main: int =
  let increment (x: int) = x + 1
  let add (x: int) (y: int): int =
    x + y
  add (increment 40) 1
|} in
				assert (Lang.parse local = Lang.parse {|
def main: int =
  let increment = fun (x: int) => x + 1
  let add: int -> int -> int = fun (x: int) => fun (y: int) => x + y
  add (increment 40) 1
|});
				assert (run_image (link [] local) = "42");
		let anonymous = {|
def answer (): int = 42
def main: int =
  let get () = answer ()
  get ()
|} in
		assert (surface anonymous = surface {|
def answer (u: unit): int = 42
def main: int =
  let get = fun (u: unit) => answer ()
  get ()
|});
		let units = build "units" [] ~signature:"val token: unit -> unit\nval get: int -> unit -> int"
			"def token (): unit = ()\ndef get (u:int) (): int = u" in
		assert (run_image (link [units] {|
import Units
def main: int =
  let u = 42
  let get () = Units.get u (Units.token ())
  get ()
|}) = "42");
		List.iter (fun text -> assert (rejects (fun () -> link [] text))) [
			"def main: base = ()";
			"def main: int = ()";
			"def main: unit = false";
			"def main: unit = () + ()";
			"def f (): int = 1\ndef main: int = f 0";
			"def main: unit = let f () = ()\n                 f";
		];
				assert (rejects (fun () -> link [] {|
type bit =
  | Off : bit
  | On : bit
def main: int =
  let unused = match Off with
    | Off => 0
    | On => true
  42
|}));
				ignore (link [] "type void =\ndef main (x:void): int = match[void] x with");
				let vectors = In_channel.with_open_text "../examples/vectors.opt" In_channel.input_all in
				let library = build "vectors" [] ~signature:(read "../examples/vectors.opti") vectors in
				let client text = link [library] ("import Vectors\nopen Vectors\n" ^ text) in
				assert (rejects (fun () -> client {|
def id<'a> (x:'a): 'a = x
def main: int =
  let f = id
  let g = fun (n:nat) => fun (xs:vec<int>(n)) => f xs
  42
|}));
				let demo = {|
def main : int =
  head<int>{Zero} (tail<int>{Succ Zero} (map<int,int>{Succ (Succ Zero)} (fun (x:int) => x + 1) (replicate<int> (Succ (Succ Zero)) 41)))
|} in
				assert (run_image (client demo) = "42");
				assert (run_image (client {|
def prepend : {m:nat} -> int -> vec<int>(m) -> vec<int>(Succ(m)) = Cons
def main: int =
  let partial: vec<int>(Zero) -> vec<int>(Succ(Zero)) = Cons 21
  head<int> (partial Nil) + head<int> (prepend{Zero} 21 Nil)
|}) = "42");
				assert (run_image (client {|
def main: int =
  let make = Cons<int>
  head<int> (make 42 Nil<int>)
|}) = "42");
				assert (run_image (Compile.executable (surface (vectors ^ demo))) = "42");
				List.iter (fun text -> assert (rejects (fun () -> client text))) [
					"def main : int = head<int>{Zero} Nil<int>";
					"def main : int = head<int>{Succ(Zero)} (Cons<int> 42 Nil<int>)";
					"def main : nat = (fun {n:nat} => n){Zero}";
					"def main : vec<int>(missing) = Nil<int>";
					"def main : vec<int>(Nil) = Nil<int>";
					"def main : vec<int>(Succ(Zero)) = Cons<int>{Succ(Zero)} 1 Nil<int>";
					"def main : {n:nat} -> vec<int>(n) = fun {n:nat} => Nil<int>";
					  "def main : {n:nat} -> vec<int>(n) -> int = fun {n:nat} => fun (xs:vec<int>(n)) =>\n  match xs : int with\n  | Nil => 0";
					  "def main : {n:nat} -> vec<int>(n) -> {m:nat} -> vec<int>(m) = fun {n:nat} => fun (xs:vec<int>(n)) => fun {n:nat} => xs";
					"def main : int = match Nil<int> : int with\n  | Cons x rest => x";
					"def main : int = match Nil<int> : int with\n  | Nil => 1\n  | Cons x rest => x";
				];
				let api ?signature body = build ?signature "api" [library] ("import Vectors\nopen Vectors\n" ^ body) in
				let nested =
					let open Core in
					let int = Int and nat = Data ("Vectors.nat", []) in
					  let cases arms = Match (Some "Vectors.nat", Name ("n", []), None, arms) in
					let succ body = (None, "Succ"), [], ["k"], body in
					let zero = (None, "Zero"), [], [], Literal (Int 0) in
					let body = cases [zero; succ (cases [succ (Literal (Int 42))])] in
					Checking.expression (Indices.create library.declarations) [] []
						(Lam ("n", nat, body)) (Arr (nat, int)) in
				assert (match nested with
					| Core.Lam (_, _, Match (_, _, _, [_; (_, _, _, Match (_, _, _, [(_, _, _, Impossible); _]))])) -> true
					| _ -> false);
				assert (rejects (fun () ->
					let open Core in
					let field index = Pi (Erased, "k", Data ("Vectors.nat", []),
						Indexed ("Vectors.vec", [Int], [Variable index])) in
					Indices.equal (Indices.create library.declarations) (field "?unknown") (field "k")));
				assert (rejects (fun () -> api "signature Bad = sig\n  val xs : vec<int>(missing)\nend"));
				assert (rejects (fun () -> api {|
signature Nonempty = sig
  val xs : vec<int>(Succ(Zero))
end
module Empty : Nonempty = struct
  def xs : vec<int>(Zero) = Nil<int>
end
|}));
				let sealed = api ~signature:"module Read : First" {|
signature First = sig
  val first<'t> : {size:nat} -> vec<'t>(Succ size) -> 't
end
module Read : First = struct
  def first<'a> : {n:nat} -> vec<'a>(Succ(n)) -> 'a = head<'a>
end
|} in
				assert (run_image (link [sealed; library] {|
import Api
import Vectors
open Vectors
def main : int = Api.Read.first<int> (Cons<int> 42 Nil<int>)
|}) = "42");
				let bytes image =
					let file = Filename.temp_file "optimal" ".pine" in
					Fun.protect ~finally:(fun () -> Sys.remove file) (fun () ->
						Pine.save file image; In_channel.with_open_bin file In_channel.input_all) in
				let vector = vectors ^ "\ndef main : vec<int>(Succ(Zero)) = map<int,int>{Succ(Zero)} (fun (x:int) => x + 1) (Cons<int> 41 Nil<int>)" in
				let list = {|
type list<'a> =
  | Nil : list<'a>
  | Cons : 'a -> list<'a> -> list<'a>
def map<'a, 'b> : ('a -> 'b) -> list<'a> -> list<'b> =
  fun (f:'a -> 'b) => fun (xs:list<'a>) =>
    match xs : list<'b> with
    | Nil => Nil<'b>
    | Cons x rest => Cons<'b> (f x) (map f rest)
def main : list<int> = map<int,int> (fun (x:int) => x + 1) (Cons<int> 41 Nil<int>)
|} in
				List.iter (fun stage -> assert (bytes (link ~stage [] vector) = bytes (link ~stage [] list)))
					[Fold.Off; Fold.Full];
				let small = build "small" [] ~signature:"val inc: int -> int" "def inc : int -> int = fun (x:int) => x + 1" in
	let calls = "import Small\ndef main : int = Small.inc (Small.inc 40)" in
	assert (Array.length (link ~stage:Fold.Local [small] calls) = 2);
	let inlined = link ~stage:Fold.Inline [small] calls in
	assert (Array.length inlined = 1);
	assert (inlined.(0).slots = [|Pine.Era; Pine.Num 42|]);
				let lists = build "lists" [] ~signature:{|
type list =
  | Nil : list
  | Cons : int -> list -> list
val inc: list -> list
|} {|
type list =
  | Nil : list
  | Cons : int -> list -> list
def inc : list -> list = fun (xs:list) =>
  match xs : list with
  | Nil => Nil
  | Cons x tail => Cons (x + 1) (inc tail)
|} in
				let totals = build "totals" [lists] ~signature:"val sum: int -> Lists.list -> int" {|
import Lists
open Lists
def sum : int -> list -> int = fun (acc:int) => fun (xs:list) =>
  match xs : int with
  | Nil => acc
  | Cons x tail => sum (acc + x) tail
|} in
				let pipeline body = "import Lists\nimport Totals\nopen Lists\ndef main : int =\n" ^ body in
				let fused = pipeline {|
  Totals.sum 3 (inc (inc (Cons 10 (Cons 20 Nil)))) + Totals.sum 5 (inc (inc Nil))
|} in
				let baseline = link ~stage:Fold.Unfold [lists; totals] fused in
				let optimized = link [lists; totals] fused in
				assert (Array.length optimized = 2);
				assert (Array.length baseline = 3);
				assert (run_image baseline = "42");
				assert (run_image optimized = "42");
				let generator = {|
      import Lists
      import Totals
      open Lists
      def range : int -> int -> list = fun (step:int) => fun (n:int) =>
        if n <= 0 then Nil else Cons n (range step (n - step))
      def pipeline : int -> int -> int = fun (k:int) => fun (n:int) => Totals.sum k (range 2 n)
      def main : int = pipeline 12 10
      |} in
				let uncombined = link ~stage:Fold.Unfold [lists; totals] generator in
				let combined = link [lists; totals] generator in
				assert (Array.length combined < Array.length uncombined);
				assert (run_image uncombined = "42");
				assert (run_image combined = "42");
				let shared = pipeline {|
  let ys : list = inc (Cons 20 Nil)
  Totals.sum 0 ys + Totals.sum 0 ys
|} in
				let unchanged = link [lists; totals] shared in
				assert (unchanged = link ~stage:Fold.Unfold [lists; totals] shared);
				assert (run_image unchanged = "42");
	let loops = build "loops" [] ~signature:{|
val repeat: (int -> int) -> int -> int
val both: (int -> int) -> int -> (int -> int) -> int
|} {|
def repeat : (int -> int) -> int -> int = fun (f:int -> int) => fun (n:int) =>
  if n = 0 then 1 else f (repeat f (n - 1))
def both : (int -> int) -> int -> (int -> int) -> int =
  fun (f:int -> int) => fun (n:int) => fun (g:int -> int) =>
    if n = 0 then 1 else f (g (both f (n - 1) g))
|} in
	let callbacks = {|
import Loops
def inc : int -> int = fun (x:int) => x + 1
def double : int -> int = fun (x:int) => x + x
|} in
	let variants = link ~stage:Fold.Off [loops] (callbacks ^ {|
def main : int = Loops.repeat inc 2 + Loops.repeat inc 3 + Loops.repeat double 4
|}) in
	assert (Array.length variants = 5);
	assert (run_image variants = "23");
	let mixed = link [loops] (callbacks ^ {|
def partial : int -> int = Loops.repeat inc
def captured : int -> int = fun (k:int) => Loops.repeat (fun (x:int) => x + k) 2
def main : int = Loops.both inc 2 double + partial 2 + captured 3
|}) in
	assert (run_image mixed = "17");
	let changing = link [loops] (callbacks ^ {|
def change : (int -> int) -> int -> int = fun (f:int -> int) => fun (n:int) =>
  if n = 0 then f 3 else change double (n - 1)
def main : int = change inc 1
|}) in
	assert (run_image changing = "6");
	let boxes = build "boxes" [] ~signature:{|
type box<'a> =
  | Box : 'a -> box<'a>
val unbox<'a>: box<'a> -> 'a
|} {|
type box<'a> =
  | Box : 'a -> box<'a>
def unbox<'a> : box<'a> -> 'a = fun (value:box<'a>) =>
  match value: 'a with
  | Box item => item
def unused : int = unused
|} in
	let math = build "math" [boxes] ~signature:"val twice: Boxes.box<int> -> int\nval even: int -> bool" {|
import Boxes
open Boxes
type flag =
  | Off : flag
  | On : flag
def twice : box<int> -> int = fun (value:box<int>) =>
  let item : int = unbox<int> value
  item + item
def even : int -> bool = fun (n:int) => if n = 0 then true else odd (n - 1)
and odd : int -> bool = fun (n:int) => if n = 0 then false else even (n - 1)
|} in
	let client = {|
import Boxes
import Math
open Boxes
type local =
  | Unit : local
def main : int =
  if unbox<bool> (Box<bool> (Math.even 4)) then Math.twice (Boxes.Box<int> 21) else 0
|} in
	let image = link [math; boxes] client in
	assert (Array.length (link ~stage:Fold.Off [math; boxes] client) = 5);
	assert (image = link [boxes; math] client);
	assert (run_image image = "42");
	assert (rejects (fun () -> link [math] client));
	let stale = build "boxes" [] "def changed : int = 0" in
	assert (rejects (fun () -> Imports.create [math; stale]));
	let conflicting = build "other" [] ~signature:"val unused: int" "def unused : int = 1" in
	assert (run_image (link [boxes; conflicting] "import Other\ndef main : int = Other.unused") = "1");
	assert (rejects (fun () -> link [boxes] "def main : int = Boxes.unused"));
	assert (rejects (fun () -> link [boxes] "import Boxes\ndef main : int = unused"));
	assert (run_image (link [boxes] {|
import Boxes
def get : Boxes.box<int> -> int = fun (x:Boxes.box<int>) =>
  match x : int with
  | Boxes.box.Box n => n
def main : int = get (Boxes.Box<int> 42)
|}) = "42");
	assert (rejects (fun () -> link [boxes; boxes] client));
	assert (rejects (fun () -> Artifact.load "demand.opt"));
	assert (try ignore (Lang.library "def main : int = 0"); false with Lang.Error _ -> true);
	assert (rejects (fun () -> link [boxes] "import Boxes\nopen Boxes\ndef main : bool = unbox<int> (Box<int> 4)"));
	assert (rejects (fun () -> build "wrong" [] "def bad<'a> : 'a -> int = fun (x:'a) => x"));
	let restricted = build "restricted" [] ~signature:"val hold<'a,'b>: 'a -> 'b -> 'a" {|
def hold<'a, 'b> : 'a -> 'b -> 'a = fun (x:'a) =>
  let keep : 'b -> 'a = fun (y:'b) => x
  if true then keep else keep
|} in
	assert (run_image (link [restricted] "import Restricted\ndef main : int = Restricted.hold<int, bool> 17 true") = "17");
	assert (rejects (fun () -> build "invalid" [restricted]
								"import Restricted\nopen Restricted\ndef bad<'a> : 'a -> 'a -> 'a = hold<'a, 'a>"));
				let ops = build "ops" [] ~signature:{|
signature Op
module Inc : Op
module Twice : functor (X : Op) -> sig
  val run: int -> int
end
|} {|
signature Op = sig
  val step : int -> int
end
module Twice = functor (X : Op) => struct
  def run : int -> int = fun (n:int) => X.step (X.step n)
end
module Inc : Op = struct
  def hidden : int = 1
  def step : int -> int = fun (n:int) => n + hidden
end
|} in
				let applied = build "applied" [ops] ~signature:{|
module AddTwo : sig
  val run: int -> int
end
module TimesFour : sig
  val run: int -> int
end
|} {|
import Ops
module Double : Ops.Op = struct
  def step : int -> int = fun (n:int) => n + n
end
module AddTwo = Ops.Twice(Ops.Inc)
module TimesFour = Ops.Twice(Double)
|} in
				let use = "import Applied\nopen Applied.AddTwo\ndef main : int = run (Applied.TimesFour.run 10)" in
				assert (run_image (link [applied; ops] use) = "42");
				assert (rejects (fun () -> link [ops] "import Ops\ndef main : int = Ops.Inc.hidden"));
				let sealed = build "sealed" [ops] ~signature:"module Result : Ops.Op" {|
      import Ops
      signature Transform = functor (X : Ops.Op) -> Ops.Op
      module Wrap : Transform = functor (X : Ops.Op) => struct
        def extra : int = 0
        def step : int -> int = X.step
      end
      module Result = Wrap(Ops.Inc)
      |} in
				assert (run_image (link [sealed; ops] "import Sealed\ndef main : int = Sealed.Result.step 41") = "42");
				assert (rejects (fun () -> link [sealed; ops] "import Sealed\ndef main : int = Sealed.Result.extra"));
				assert (rejects (fun () -> link [ops; applied] "import Applied\ndef main : int = Ops.Inc.step 0"));
				assert (rejects (fun () -> build "bad" [ops] {|
import Ops
module Bool = struct
  def step : bool -> bool = fun (x:bool) => x
end
module Bad = Ops.Twice(Bool)
|}));
				let generic = build "generic" [] ~signature:{|
module Read : functor (X : Box) -> sig
  val number: X.box<int> -> int
end
|} {|
signature Box = sig
  type box<'t>
  val unbox<'t> : box<'t> -> 't
end
module Read = functor (X : Box) => struct
  def number : X.box<int> -> int = X.unbox<int>
end
|} in
				assert (run_image (link [generic; boxes] {|
import Generic
import Boxes
module Reader = Generic.Read(Boxes)
def main : int = Reader.number (Boxes.box.Box<int> 42)
|}) = "42");
				let checker = build "checker" [] ~signature:{|
module Check : functor (X : Hold) -> sig
  val same<'a>: 'a -> 'a -> 'a
end
|} {|
signature Hold = sig
  val hold<'a, 'b> : 'a -> 'b -> 'a
end
module Check = functor (X : Hold) => struct
  def same<'a> : 'a -> 'a -> 'a = X.hold<'a, 'a>
end
|} in
				assert (rejects (fun () -> build "bad" [checker; restricted]
					"import Checker\nimport Restricted\nmodule Bad = Checker.Check(Restricted)"))

let expect_on core =
	Scanf.sscanf (native core) "(* (x%d x%d))%!" (fun first second -> assert (first = second))

let () =
	let core = surface (In_channel.with_open_text "demand.opt" In_channel.input_all) in
	assert (native core = "510128")

let () =
	let core = surface {|
def twice : (int -> int) -> int =
  fun (f : int -> int) => f 1 * 10 + f 2
def main : int =
  let convert : int -> int = fun (n : int) =>
    let k : int = n % 7
    if k = 1 then 1 else if k = 2 then 2 else 7
  twice convert
|} in
	assert (observe ~fuel:100 core.library core.main = Some (Leaf (Int 12)));
	let actual = native core in
	if actual <> "12" then failwith ("duplicated closure: expected 12, got " ^ actual)

let () =
	let eliminate = Optimal.Let_elimination.expression decls in
	let once = Bind (None, bit, on, Bind (None, bit, Var (0, None), Var (1, None))) in
	assert (eliminate once = on);
	let shared = Bind (None, bit, on, cons (Var (0, None)) (cons (Var (0, None)) nil)) in
	assert (eliminate shared = shared);
	let capture = Lam (None, bit, Bind (None, bit, Var (0, None),
		Lam (None, bits, CasesOnData (Var (0, None), bit, [off; Var (3, None)], 1)))) in
	assert (eliminate capture = Lam (None, bit, Lam (None, bits, CasesOnData (Var (0, None), bit, [off; Var (3, None)], 1))));
	let feed continuation = surface ({|
def feed<'a> : 'a -> ('a -> int) -> int =
  fun (x : 'a) =>
    let apply : ('a -> int) -> int = fun (f : 'a -> int) => f x
    |} ^ continuation ^ {|
def main : int = feed<int> 42 (fun (x : int) => x + 1)
|}) in
	let single = feed "apply" in
	assert (not (admits single.decls single.library single.main single.result));
	assert (native single = "43");
	let rejects program =
		try ignore (Optimal.Compile.executable (program ())); false with Error _ -> true
	in
	assert (rejects (fun () -> feed "if true then apply else apply"));
	assert (rejects (fun () -> surface "def main : int =\n  let unused : int = false\n  3"));
	assert (rejects (fun () -> surface "def main : bool =\n  let once : int = false\n  once"))

let () =
	let spec = In_channel.with_open_text "../lib/erased/spec.md" In_channel.input_all in
	let example = String.split_on_char '`' spec |> fun parts -> List.nth parts 3 in
	let core = surface example in
	assert (admits core.decls core.library core.main core.result);
	assert (observe ~fuel:100 core.library core.main = Some (Node (1, 1, [])));
	expect_on core

let () =
	let loop = group 0 bit (Recur 0) in
	let diverge = Ref (0, 0, []) in
	let program main result : Optimal.Desugar.program = { decls; library = [loop]; main; result } in
	List.iter (fun main -> expect_on (program main bit)) [
		App (Lam (None, bit, on), diverge);
		Bind (None, bit, diverge, on);
		CasesOnData (cons diverge nil, bit, [off; on], 1);
		CasesOnData (on, bit, [diverge; on], 0)
	];
	let repeated = Bind (None, bit, on, cons (Var (0, None)) (cons (Var (0, None)) nil)) in
	let output = Scanf.Scanning.from_string (native (program repeated bits)) in
	let same first second = assert (first = second) in
	let rec check_list = function
		| 0 -> Scanf.bscanf output "(x%d (* x%d))" same
		| count ->
			Scanf.bscanf output "(* (((* (x%d x%d)) (" same;
			check_list (count - 1);
			Scanf.bscanf output " x%d)) x%d))" same
	in
	check_list 2;
	Scanf.bscanf output "%!" ()

let () =
	let check text expected =
		let core = surface text in
		assert (observe ~fuel:100 core.library core.main = Some (Leaf expected));
		let output = match expected with
			 | Int value -> string_of_int value | Bool value -> string_of_int (Bool.to_int value)
			 | Float bits -> Printf.sprintf "%.16g" (Optimal.Primitive.float_value bits)
			| Unit -> "0" | String bytes -> "\"" ^ bytes ^ "\"" in
		assert (native core = output)
	in
	let integer text value = check ("def main: int = " ^ text) (Int value) in
	let boolean text value = check ("def main: bool = " ^ text) (Bool value) in
	check "def main: unit = ()" Unit;
	check {|def main: string = "λ" ++ "\u{1F600}\n\"\\\x00"|} (String "λ\u{1F600}\n\"\\\000");
	check {|external size: string -> int = "LEN"
def main: int = size ("a" ++ "λ")|} (Int 3);
	integer "1 + 6 * 4 - 9 / 2" 21;
	integer "-17 % 5" (-2);
	integer "42 / 0 + 17 % 0" 0;
	integer "576460752303423487 + 1" (-(1 lsl 59));
	integer "-576460752303423488 / -1" (-(1 lsl 59));
	boolean "true <> false" true;
	boolean "3 + 2 = 5" true;
	boolean "-1 < -2" false;
	boolean "4 <= 4" true;
	boolean "4 > 4" false;
	boolean "-1 >= -2" true;
	check {|
def compare : int -> int -> bool =
  fun (x : int) => fun (y : int) => if x < y then y > x else false
def main : bool = compare 2 3
|} (Bool true);
	check {|
def loop : int = loop
def fact : int -> int =
  fun (n : int) =>
    if n<2 then
      1
    else
      n * fact (n - 1)
def main : int = if false then loop else fact 5
|} (Int 120);
	check {|
type pair<'a, 'b> =
  | Pair : 'a -> 'b -> pair<'a, 'b>
def main : int =
  match Pair<int, bool> 42 true : int with
  | Pair number flag => if flag then number else 0
|} (Int 42);
	List.iter (fun text ->
				assert (try ignore (surface ("def main: int = " ^ text)); false with Error _ -> true))
		["true + 1"; "if 0 then 1 else 2"; "if true then 1 else false";
		 "if 1 = false then 1 else 0"; "if false < true then 1 else 0"];
	assert (try ignore (surface "def main: int = 576460752303423488"); false
	        with Error _ -> true)

let () =
	let core = surface {|
type pair<'a, 'b> =
  | Pair : 'a -> 'b -> pair<'a, 'b>
def first<'a, 'b> : pair<'a, 'b> -> 'a =
  fun (value : pair<'a, 'b>) =>
    match value : 'a with
      | Pair left right => left
and again : pair<'a, 'b> -> 'a = first
def middle : unit -> unit = fun (value : unit) => value
def main : pair<unit, unit> -> unit =
  fun (value : pair<unit, unit>) =>
    let value : unit =
      again<unit, unit> value
    middle value
|} in
	assert (admits core.decls core.library core.main core.result);
	(match core.library with
	 | [_; { members = [{ body = Lam (None, _, CasesOnData (Var (0, None), Param 0, [Var (1, None)], 0)); _ };
										  { body = Recur 0; _ }]; _ }] -> ()
	 | _ -> assert false);
	assert (core.main = Lam (None, Data (0, [Unit; Unit]),
		Bind (None, Unit, App (Ref (1, 1, [Unit; Unit]), Var (0, None)), App (Ref (0, 0, []), Var (0, None)))))

let () =
	let core = surface {|
type void =
type left =
  | Same : left
type right =
  | Same : right
def absurd : void -> unit = fun (empty : void) => match[void] empty : unit with
def main : right =
  let chosen : right = match[left] left.Same : right with
  | Same => right.Same
  match chosen : right with
  | right.Same => chosen
|} in
	assert (admits core.decls core.library core.main core.result);
	assert (observe ~fuel:10 core.library core.main = Some (Node (2, 0, [])));
	let bad_syntax text =
		assert (try ignore (Optimal.Lang.parse text); false with Optimal.Lang.Error _ -> true)
	in
	bad_syntax "def main : unit =\n  let value : unit = value\n value";
	bad_syntax "type bit =\n  | Off : bit\n   | On : bit\ndef main : bit = Off";
	bad_syntax "def main : unit =\nvalue";
	let bad_names text =
				assert (try ignore (surface text); false with Optimal.Desugar.Error _ | Error _ -> true)
	in
	bad_names "type left =\n  | Same : left\ntype right =\n  | Same : right\ndef main : left = Same";
	bad_names "def main : unit = let value : unit = value\n                  value";
	bad_names "def main : unit -> unit = fun (x : unit) => match x : unit with";
	bad_names "def loop<'a> : 'a = loop<'a>\ndef main : unit = loop<unit>";
	bad_names "type bit =\n  | Off : bit\n  | On : bit\ndef main : bit = match Off : bit with\n  | On => On\n  | Off => Off"
