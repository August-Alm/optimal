open Optimal
open Scalar

let binary = function
  | Primitive.Add -> "add" | Sub -> "sub" | Mul -> "mul" | Div -> "div" | Rem -> "rem"
  | Eq -> "eq" | Ne -> "ne" | Lt -> "lt" | Le -> "le" | Gt -> "gt" | Ge -> "ge"
  | Native name -> name

let emit_group channel functions ~lazy_inputs members =
  let base = fst (List.hd members) in
  let code = Buffer.create 512 in
  let emit fmt = Printf.bprintf code fmt in
  let slot index = Printf.sprintf "current.vars[%d]" index in
  let next = ref 0 and width = ref 0 and returns = ref 0 in
  let fresh () = let index = !next in incr next; slot index in
  let computed = ref [] in
  let rec value env = function
    | Variable index ->
        let var = List.nth env index in
        if lazy_inputs then emit "if (missing_input(%s)) return %s;\n" var var;
        var
    | Constant number -> Printf.sprintf "(%dLL)" number
    | expr ->
        match List.assoc_opt expr !computed with
        | Some dest -> dest
        | None ->
            let dest = fresh () in
            compile env (Some dest) expr;
            if lazy_inputs then computed := (expr, dest) :: !computed;
            dest
  and compile env dest expr =
    let finish result = match dest with
      | None -> emit "result = %s; goto done;\n" result
      | Some target -> emit "%s = %s;\n" target result in
    match expr with
    | Variable _ | Constant _ -> finish (value env expr)
    | Binary (op, left, right) ->
        let left = value env left in
        let right = value env right in
        finish (Printf.sprintf "scalar_%s(%s, %s)" (binary op) left right)
    | Let (init, body) ->
        let local = value env init in
        compile (local :: env) dest body
    | Branch (test, yes, no) ->
        emit "if (%s) {\n" (value env test);
        let saved = !computed in
        compile env dest yes;
        computed := saved;
        emit "} else {\n";
        compile env dest no;
        computed := saved;
        emit "}\n"
    | Call (target, args) ->
        let callee = List.assoc target functions in
        let argument = function
          | Variable index when lazy_inputs && target = base -> List.nth env index
          | expr -> value env expr in
        let args = List.map argument args |> String.concat ", " in
        if callee.group <> base then
          finish (Printf.sprintf "group%d(%d, (i64[]){%s})" callee.group target args)
        else begin
          Option.iter (fun _ ->
            incr returns;
            emit "if (depth == capacity) { capacity = capacity ? capacity * 2 : 16;\n";
            emit "if (capacity > SIZE_MAX / sizeof *stack) abort();\n";
            emit "stack = realloc(stack, capacity * sizeof *stack); if (!stack) abort(); }\n";
            emit "current.pc = %d; stack[depth++] = current;\n" !returns) dest;
          emit "{ i64 args[] = {%s}; memcpy(current.vars, args, sizeof args); }\n" args;
          emit "goto fn%d;\n" target;
          Option.iter (fun target -> emit "resume%d: %s = result;\n" !returns target) dest
        end in
  List.iter (fun (index, fn) ->
    next := fn.arity;
    emit "fn%d:\n" index;
    compile (List.init fn.arity slot |> List.rev) None fn.body;
    width := max !width !next) members;
  let out fmt = Printf.fprintf channel fmt in
  out "static i64 group%d(unsigned entry, const i64 *args) {\n" base;
  out "struct frame { i64 vars[%d]; unsigned pc; } current = {0};\n" !width;
  if !returns > 0 then out "struct frame *stack = NULL; size_t depth = 0, capacity = 0;\n";
  out "i64 result; switch (entry) {\n";
  List.iter (fun (index, fn) ->
    out "case %d: memcpy(current.vars, args, %d * sizeof(i64)); goto fn%d;\n" index fn.arity index) members;
  out "default: abort(); }\n";
  Buffer.output_buffer channel code;
  out "done:\n";
  if !returns > 0 then begin
    out "if (depth) { current = stack[--depth]; switch (current.pc) {\n";
    for index = 1 to !returns do out "case %d: goto resume%d;\n" index index done;
    out "default: abort(); }} free(stack);\n"
  end;
  out "return result; }\n"

let emit_wrapper channel (code, fn) =
  let emit fmt = Printf.fprintf channel fmt in
  emit "static port loop%d(port left, port right) {\ni64 args[%d];\n" code fn.arity;
  if fn.arity <= 2 then emit "args[0] = INT(left);\n"
  else emit "memcpy(args, BUFP(left)->d, %d * sizeof(i64)); drop(left);\n" (fn.arity - 1);
  if fn.arity > 1 then emit "args[%d] = INT(right);\n" (fn.arity - 1) else emit "(void)right;\n";
  emit "return NUMP(group%d(%d, args));\n}\n" fn.group code

let emit_reductions channel loops image =
  let emit fmt = Printf.fprintf channel fmt in
  emit "static const struct reduction reductions[%d] = {\n" (Array.length image);
  Array.iteri (fun key -> Option.iter (fun plan ->
    let mode = match plan.mapping with
      | Invariant -> "INVARIANT" | Indexed -> "INDEXED" | Indexed_pair -> "INDEXED_PAIR" in
    emit "[%d] = {loop%d, %s, %s, NUMP(%dLL), NUMP(%dLL)},\n"
      key plan.mapper (String.uppercase_ascii (binary plan.combine)) mode plan.limit plan.prefix))
    (reductions loops image);
  emit "};\n"

let operators = {|#include "runtime/operators.h"
#undef PINE_OPERATOR_LIST
#define PINE_OPERATOR_LIST "loops.def"
static inline port scalar_pack(port left, port right) {
  i64 first = INT(left), last = INT(right);
  u64 size = TAG(left) == BUF ? BUFP(left)->len : sizeof first;
  buf *result = bnew(size + sizeof last);
  if (TAG(left) == BUF) memcpy(result->d, BUFP(left)->d, size);
  else memcpy(result->d, &first, size);
  memcpy(result->d + size, &last, sizeof last);
  drop(left);
  return (port)result | BUF;
}
static inline i64 scalar_add(i64 left, i64 right) { return INT(NUMP(left + right)); }
static inline i64 scalar_sub(i64 left, i64 right) { return INT(NUMP(left - right)); }
static inline i64 scalar_mul(i64 left, i64 right) { return INT(NUMP((u64)left * (u64)right)); }
static inline i64 scalar_div(i64 left, i64 right) { return right ? INT(NUMP(left / right)) : 0; }
static inline i64 scalar_rem(i64 left, i64 right) { return right ? left % right : 0; }
static inline i64 scalar_eq(i64 left, i64 right) { return left == right; }
static inline i64 scalar_ne(i64 left, i64 right) { return left != right; }
static inline i64 scalar_lt(i64 left, i64 right) { return left < right; }
static inline i64 scalar_le(i64 left, i64 right) { return left <= right; }
static inline i64 scalar_gt(i64 left, i64 right) { return left > right; }
static inline i64 scalar_ge(i64 left, i64 right) { return left >= right; }
static inline int missing_input(i64 value) { return (u64)value - (u64)INT64_MIN < 64; }
static inline i64 scalar_LEN(i64 text, i64 ignored) { (void)ignored; return BUFP((port)text)->len; }
static inline i64 scalar_GET(i64 text, i64 idx) {
  buf *bytes = BUFP((port)text);
  return (u64)idx < bytes->len ? bytes->d[idx] : 0;
}
static inline i64 scalar_FADD(i64 left, i64 right) { return INT(fnum(flt(NUMP(left)) + flt(NUMP(right)))); }
static inline i64 scalar_FSUB(i64 left, i64 right) { return INT(fnum(flt(NUMP(left)) - flt(NUMP(right)))); }
static inline i64 scalar_FMUL(i64 left, i64 right) { return INT(fnum(flt(NUMP(left)) * flt(NUMP(right)))); }
static inline i64 scalar_FDIV(i64 left, i64 right) { return INT(fnum(flt(NUMP(left)) / flt(NUMP(right)))); }
static inline i64 scalar_FLT(i64 left, i64 right) { return flt(NUMP(left)) < flt(NUMP(right)); }
static inline i64 scalar_ITOF(i64 left, i64 ignored) { (void)ignored; return INT(fnum(left)); }
static inline i64 scalar_FTOI(i64 left, i64 ignored) { (void)ignored; return INT(float_to_int(NUMP(left))); }
#define BUILTIN(name, code, left, right, result)
#define CUSTOM(name, code, left, right, result, fn) \
  static inline i64 scalar_##name(i64 first, i64 second) { return INT(fn(NUMP(first), NUMP(second))); }
#include "runtime/operators.def"
#undef CUSTOM
#undef BUILTIN
|}

let driver = {|};
int main(int argc, char **argv) {
    pine_load(image);
  int timing = pine_options(argc - 1, argv + 1);
    struct timespec start, finish;
    clock_gettime(CLOCK_MONOTONIC, &start);
    port result = pine_run();
    clock_gettime(CLOCK_MONOTONIC, &finish);
    if (result != TOK) {
        pine_show(stdout, result);
        putchar('\n');
    }
    if (timing) {
        double elapsed = finish.tv_sec - start.tv_sec + (finish.tv_nsec - start.tv_nsec) / 1e9;
        fprintf(stderr, "%llu interactions, %.6f s\n", (unsigned long long)pine_itrs, elapsed);
    }
    return 0;
}
|}

let build source output loops image =
  Option.iter (Path_demand.report image) (Sys.getenv_opt "OPTIMAL_MODAL_PATHS");
  (match Sys.getenv_opt "OPTIMAL_MODAL" with
  | Some (("1" | "sites") as mode) -> Modal.report ~sites:(mode = "sites") image
  | _ -> ());
  if Sys.file_exists output then begin
    let input = Unix.stat source and target = Unix.stat output in
    if input.st_dev = target.st_dev && input.st_ino = target.st_ino then
      raise (Types.Error "native output would overwrite the source");
    if target.st_kind <> Unix.S_REG then raise (Types.Error "expected a regular output file")
  end;
  let dir = Filename.temp_dir "optimal-" "" in
  let path = Filename.concat dir in
  let write file = Out_channel.with_open_bin (path file) in
  let rec remove file =
    if Sys.is_directory file then begin
      Array.iter (fun child -> remove (Filename.concat file child)) (Sys.readdir file);
      Sys.rmdir file
    end else Sys.remove file in
  Fun.protect ~finally:(fun () -> remove dir) (fun () ->
    List.iter (fun folder -> Sys.mkdir (path folder) 0o700) ["PINE"; "runtime"];
    List.iter (fun (file, contents) -> write file (fun channel -> output_string channel contents))
      Embedded.sources;
    write "program.pine" (fun channel -> Pine.write ~opcode:(Scalar.opcode loops) channel image);
    let entries = Hashtbl.to_seq_values loops |> List.of_seq |> List.sort compare in
    let scan code = Hashtbl.mem loops (Printf.sprintf "$scan%d" code) in
    write "loops.h" (fun channel ->
      output_string channel operators;
      let rec groups = function
        | [] -> ()
        | (_, fn) :: _ as remaining ->
        let members, rest = List.partition (fun (_, other) -> other.group = fn.group) remaining in
        emit_group channel entries ~lazy_inputs:(scan fn.group) members;
        groups rest in
      groups entries;
      let scans, strict = List.partition (fun (code, _) -> scan code) entries in
      List.iter (emit_wrapper channel) strict;
      if scans <> [] then begin
        output_string channel "#define PINE_SCANS\nstatic const struct { unsigned count; i64 (*run)(unsigned, const i64 *); } scans[2048] = {\n";
        List.iter (fun (code, fn) ->
          Printf.fprintf channel "[%d] = {%d, group%d},\n" code fn.arity code) scans;
        output_string channel "};\n"
      end;
      emit_reductions channel loops image;
      output_string channel "#define PINE_NATIVE_REDUCTIONS\n");
    write "loops.def" (fun channel ->
      output_string channel "#include \"runtime/operators.def\"\n";
      if List.exists (fun (_, loop) -> loop.arity > 2) entries then
        Printf.fprintf channel "CUSTOM(PACK_ARGS, %d, Int, Int, String, scalar_pack)\n" first_code;
      List.iter (fun (code, loop) ->
        if scan code then Printf.fprintf channel "CUSTOM(LOOP%d, %d, Int, Ignored, Int, invalid_scan)\n" code code
        else Printf.fprintf channel "CUSTOM(LOOP%d, %d, %s, %s, Int, loop%d)\n"
          code code (if loop.arity > 2 then "String" else "Int")
          (if loop.arity > 1 then "Int" else "Ignored") code) entries);
    write "program.c" (fun channel ->
      if Sys.getenv_opt "OPTIMAL_MODAL_TRANSITIONS" = Some "1" then begin
        let rules = Path_demand.Transitions.compile image in
        output_string channel "#define PINE_TRANSITIONS 1\n";
        let emit_rules name rules =
          Printf.fprintf channel "static const unsigned char %s[%d][7] = {\n" name (Array.length rules);
          Array.iteri (fun key -> function
            | None -> ()
            | Some Path_demand.Transitions.{tags; fields} ->
              let arity = Array.length tags in
              Printf.fprintf channel "[%d]={%d" key arity;
              Array.iteri (fun position tag -> Printf.fprintf channel ",%d,%d" tag fields.(position)) tags;
              output_string channel "},\n") rules;
          output_string channel "};\n" in
          emit_rules "demand_rules" rules;
          emit_rules "demand_forward" (Path_demand.Transitions.forwarded image rules);
          Printf.fprintf channel "static const struct distribution { unsigned splitter, outer, inner, output; } distributions[%d] = {\n" (Array.length image);
          Array.iteri (fun key -> function
            | None -> ()
            | Some Path_demand.Transitions.{splitter; outer; inner; output} ->
              Printf.fprintf channel "[%d]={%d,%d,%d,%d},\n" key splitter outer inner output)
            (Path_demand.Transitions.distributions image);
          output_string channel "};\n";
        let transfers = Path_demand.Transitions.transfers image in
        Printf.fprintf channel "static const unsigned char demand_transfer[%d][2][8] = {\n" (Array.length transfers);
        Array.iteri (fun key parameters -> Array.iteri (fun formal branches ->
          Array.iteri (fun branch Path_demand.Transitions.{root; on_field} ->
            Printf.fprintf channel "[%d][%d]={%d,%d" key branch (formal + 1) root;
            Array.iter (Printf.fprintf channel ",%d") on_field;
            output_string channel "},\n") branches) parameters) transfers;
        output_string channel "};\n";
        let steps = Path_demand.Transitions.recursive image transfers in
        Printf.fprintf channel "static const struct demand_step { unsigned consume, tag, side, recurse; } demand_steps[%d][2][2] = {\n" (Array.length steps);
        Array.iteri (fun key branches -> Array.iteri (fun branch fields ->
          Array.iteri (fun side step ->
            let emit = Printf.fprintf channel "[%d][%d][%d]={%u,%u,%u,%u},\n" key branch side in
            match step with
            | Path_demand.Transitions.Stop -> ()
            | Consume target -> emit (target + 1) 0 0 0
            | Return (tag, field, recursive) ->
              emit 0 tag (if field = Path_demand.First then 0 else 1) (Bool.to_int recursive)) fields) branches) steps;
        output_string channel "};\n"
      end;
      output_string channel "#include <time.h>\n#define PINE_EXTENSIONS \"loops.h\"\n#include \"PINE/pine.c\"\nstatic const port image[] = {\n";
      In_channel.with_open_bin (path "program.pine") (fun input ->
        let bytes = Bytes.create 8 in
        for _ = 1 to in_channel_length input / 8 do
          really_input input bytes 0 8;
          Printf.fprintf channel "0x%LxULL,\n" (Bytes.get_int64_ne bytes 0)
        done);
      output_string channel driver);
    let staged = Filename.temp_file ~temp_dir:(Filename.dirname output) ".optimal-" ".exe" in
    Fun.protect ~finally:(fun () -> if Sys.file_exists staged then Sys.remove staged) (fun () ->
      let args = [|"cc"; "-O3"; "-std=gnu11"; "-pthread"; "-I"; dir; path "program.c"; "-o"; staged; "-lm"|] in
      let pid = Unix.create_process "cc" args Unix.stdin Unix.stdout Unix.stderr in
      match snd (Unix.waitpid [] pid) with
      | Unix.WEXITED 0 ->
          Sys.rename staged output;
          let regions = Hashtbl.fold (fun name _ count ->
            if String.starts_with ~prefix:"$region" name then count + 1 else count) loops 0 in
          Printf.eprintf "native: %d scalar function(s), %d region kernel(s)\n"
            (List.length entries - regions) regions
      | _ -> raise (Types.Error "native C compilation failed")))