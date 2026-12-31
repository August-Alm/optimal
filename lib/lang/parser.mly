%{
open Ast

let function_type parameters result =
  List.fold_right (fun (mode, (name, domain), _) codomain ->
    if mode = Erased || Indices.mentions name codomain then Pi (mode, name, domain, codomain)
    else Arr (domain, codomain)) parameters result

let lambdas parameters body =
  List.fold_right (fun (mode, (name, domain), wrap) body ->
    match mode with
    | Erased -> Ghost (name, domain, body)
    | Relevant -> Lam (name, domain, wrap body)) parameters body

let bind_call owner value name annotation body =
  let continuation = match annotation with
    | None -> Lambda (name, body)
    | Some domain -> Lam (name, domain, body) in
  App (App (Name (owner ^ ".bind", []), value), continuation)
%}
%token DO LET_BANG MATCH_BANG RETURN RETURN_BANG
%token TYPE TOTAL DEF AND MAIN FUN LET MATCH WITH
%token EXTERNAL CONCAT
%token <string> STRING
%token IMPORT OPEN MODULE SIGNATURE SIG STRUCT END FUNCTOR VAL FAT_ARROW
%token <string> PATH QNAME
%token IF THEN ELSE TRUE FALSE PLUS MINUS SLASH PERCENT LESS LE GE NE EQUAL_EQUAL
%token <int> NUMBER FLOAT
%token ARROW EQUAL COLON STAR COMMA LPAREN RPAREN LBRACKET RBRACKET LT GT BAR PIPE
%token INDENT DEDENT NEWLINE EOF
%token LBRACE RBRACE RECORD_OPEN DOT SEMI
%token <string> NAME PARAM TAG
%token <string * string> QUALIFIED
%nonassoc NO_FIELDS
%nonassoc LBRACE
%start <Ast.program> program
%start <Ast.library> library
%start <Ast.signature> interface_file
%%

interface_file:
  | specs=list(file_specification) EOF { Sig specs }
  | SIG specs=module_block(file_specification) END EOF { Sig specs }

file_specification:
  | spec=specification { spec }
  | SIGNATURE name=TAG { Export_signature name }
  | MODULE name=TAG EQUAL target=module_path { Export_module (name, target) }
  | alias=type_alias { Export_alias alias }

library:
  | items=list(item) EOF { items }

program:
  | DEF MAIN pair=function_body EOF { Source.remember "main" $startpos($2) $endpos($2);
      let result, main = pair in { items = []; result; main } }
  | first=item rest=program { { rest with items = first :: rest.items } }

item:
  | IMPORT name=TAG { Import name }
  | OPEN name=module_path { Open name }
  | decl=declaration { Declaration decl }
  | alias=type_alias { Alias alias }
  | value=group { Definition value }
  | EXTERNAL name=value_name COLON signature=ty EQUAL operator=STRING
    { if List.mem_assoc operator world_operators then World (name, signature, operator)
      else Definition (external_definition name signature operator) }
  | SIGNATURE name=TAG EQUAL spec=signature { Signature (name, spec) }
  | MODULE name=TAG constraint_=option(preceded(COLON, signature)) EQUAL value=module_expr
    { Module (name, match constraint_ with None -> value | Some spec -> Seal (value, spec)) }

module_path:
  | name=TAG | name=PATH { name }

module_expr:
  | value=module_app { value }
  | STRUCT items=module_block(item) END { Structure items }
  | FUNCTOR params=nonempty_list(module_parameter) FAT_ARROW body=module_expr
    { List.fold_right (fun (name, spec) rest -> Functor (name, spec, rest)) params body }
  | INDENT value=module_expr DEDENT { value }

module_parameter:
  | LPAREN name=TAG COLON spec=signature RPAREN { name, spec }

module_app:
  | name=module_path { Path name }
  | fn=module_app LPAREN arg=module_path RPAREN { Apply (fn, arg) }

module_block(entry):
  | { [] }
  | INDENT entries=nonempty_list(entry) DEDENT { entries }

signature:
  | name=module_path { Named name }
  | SIG specs=module_block(specification) END { Sig specs }
  | FUNCTOR params=nonempty_list(module_parameter) ARROW output=signature
    { List.fold_right (fun (name, input) rest -> Arrow (name, input, rest)) params output }

specification:
  | VAL name=value_name params=angles(PARAM) COLON value=ty
    { Value (Source.identifier name $startpos(name) $endpos(value), params, value) }
  | TYPE name=NAME params=angles(PARAM) indices=fields(binder) { Abstract (name, params, indices) }
  | decl=declaration { Manifest decl }
  | MODULE name=TAG COLON spec=signature { Submodule (name, spec) }

value_name:
  | name=NAME { name }
  | RETURN { "return" }

identifier:
  | name=value_name | name=QNAME { name }

definition_start:
  | DEF { false }
  | TOTAL DEF { true }

group:
  | total=definition_start name=value_name params=angles(PARAM) pair=function_body others=list(member)
    { let name = Source.identifier name $startpos(name) $endpos(name) in
      let signature, body = pair in { total; params; members = { name; signature; body } :: others } }

member:
  | AND name=value_name pair=function_body { let name = Source.identifier name $startpos(name) $endpos(name) in
      let signature, body = pair in { name; signature; body } }

function_body:
  | parameters=list(parameter) COLON result=ty EQUAL value=body
    { function_type parameters result, lambdas parameters value }

parameter:
  | LPAREN RPAREN { Relevant, ("$unit", Unit), Fun.id }
  | LPAREN pat=pattern COLON domain=ty RPAREN
    { let name, wrap = Pattern.single pat in Relevant, (name, domain), wrap }
  | LBRACE pair=binder RBRACE { Erased, pair, Fun.id }

lambda_parameter:
  | param=parameter { lambdas [param] }
  | name=local_name { fun body -> Lambda ((if name = "_" then "$unused" else name), body) }

local_name:
  | name=NAME { Source.identifier name $startpos $endpos }

pattern:
  | name=local_name { Pattern.variable name }
  | fields=tuple_pattern { Pattern.Tuple fields }

tuple_pattern:
  | LPAREN first=pattern COMMA rest=separated_nonempty_list(COMMA, pattern) RPAREN { first :: rest }

type_alias:
  | TYPE key=NAME parameters=angles(PARAM) binders=fields(binder) EQUAL
    target=alias_body { { key; parameters; binders; target } }

alias_body:
  | target=ty { target }
  | INDENT target=ty DEDENT { target }

declaration:
  | TYPE family=NAME params=angles(PARAM) indices=fields(binder) EQUAL rows=block(alternative)
    { { family; params; indices; labels = []; constructors = rows } }
  | TYPE family=NAME params=angles(PARAM) indices=fields(binder) EQUAL fields=record_body
    { if indices <> [] then raise (Types.Error "records cannot declare indices");
      record_decl family params fields }

record_body:
  | LBRACE fields=record_fields(binder) RBRACE { fields }
  | INDENT LBRACE fields=record_fields(binder) RBRACE DEDENT { fields }

record_fields(item):
  | fields=record_items(item) { fields }
  | INDENT fields=record_items(item) DEDENT { fields }

record_items(item):
  | field=item { [field] }
  | field=item SEMI { [field] }
  | field=item SEMI option(NEWLINE) rest=record_items(item) { field :: rest }

assignment:
  | label=NAME EQUAL value=expr { label, value }

binder:
  | name=NAME COLON ann=ty { name, ann }

alternative:
  | BAR tag=TAG COLON signature=ty { tag, signature }

block(item):
  | { [] }
  | INDENT items=separated_nonempty_list(NEWLINE, item) DEDENT { items }

angles(item):
  | { [] }
  | LT items=separated_nonempty_list(COMMA, item) GT { items }

ty:
  | LPAREN pair=binder RPAREN ARROW cod=ty { let name, dom = pair in Pi (Relevant, name, dom, cod) }
  | LBRACE fields=record_fields(binder) RBRACE ARROW cod=ty
    { match fields with
      | [name, dom] -> Pi (Erased, name, dom, cod)
      | _ -> raise (Types.Error "an erased function domain requires one binder") }
  | domain=product_ty { domain }
  | dom=product_ty ARROW cod=ty { Arr (dom, cod) }

product_ty:
  | fields=separated_nonempty_list(STAR, atomic_ty)
    { match fields with [field] -> field | _ -> Product fields }

atomic_ty:
  | param=PARAM { Param param }
  | name=identifier args=angles(ty) indices=fields(index_term)
    { let name = Source.identifier name $startpos(name) $endpos(name) in
      if indices = [] then Data (name, args) else Indexed (name, args, indices) }
  | LPAREN inner=ty RPAREN { inner }

index_term:
  | name=NAME { Variable name }
  | name=NAME args=nonempty_list(index_atom)
  | name=QNAME args=nonempty_list(index_atom) { Call (name, args) }
  | name=TAG args=list(index_atom) { Constructor (name, args) }
  | name=TAG LPAREN first=index_term COMMA rest=separated_nonempty_list(COMMA, index_term) RPAREN
    { Constructor (name, first :: rest) }

index_atom:
  | name=NAME { Variable name }
  | name=TAG { Constructor (name, []) }
  | LPAREN value=index_term RPAREN { value }

body:
  | value=expr { value }
  | INDENT value=expr DEDENT { value }

expr:
  | value=expression { Source.mark $startpos $endpos value }

expression:
  | IF condition=expr THEN yes=body ELSE no=body { If (condition, yes, no) }
  | value=lambda(body) { value }
  | LET pat=pattern parameters=list(parameter) ann=option(preceded(COLON, ty)) EQUAL value=body NEWLINE rest=expr
    { let name, wrap = Pattern.single pat in
      Bind (name, Option.map (function_type parameters) ann, lambdas parameters value, wrap rest) }
  | MATCH family=option(delimited(LBRACKET, identifier, RBRACKET)) scrutinee=expr
    result=option(preceded(COLON, ty)) WITH arms=block(arm) { Pattern.cases family scrutinee result arms }
  | value=pipeline { value }

pipeline:
  | value=relation { value }
  | arg=pipeline PIPE fn=pipe_target { Source.mark $startpos $endpos (App (fn, arg)) }

lambda(rhs):
  | FUN params=nonempty_list(lambda_parameter) FAT_ARROW value=rhs
    { List.fold_right (fun bind rest -> bind rest) params value }

pipe_target:
  | value=relation { value }
  | value=lambda(pipe_body) { Source.mark $startpos $endpos value }

pipe_body:
  | value=pipe_target { value }
  | INDENT value=expr DEDENT { value }

relation:
  | value=sum { value }
  | left=sum op=comparison right=sum { Source.mark $startpos $endpos (Binary (op, left, right)) }

comparison:
  | EQUAL | EQUAL_EQUAL { Primitive.Eq }
  | NE { Primitive.Ne }
  | LESS { Primitive.Lt }
  | GT { Primitive.Gt }
  | LE { Primitive.Le }
  | GE { Primitive.Ge }

sum:
  | value=product { value }
  | left=sum PLUS right=product { Source.mark $startpos $endpos (Binary (Add, left, right)) }
  | left=sum CONCAT right=product { Source.mark $startpos $endpos (Binary (Native "CAT", left, right)) }
  | left=sum MINUS right=product { Source.mark $startpos $endpos (Binary (Sub, left, right)) }

product:
  | value=unary { value }
  | left=product STAR right=unary { Source.mark $startpos $endpos (Binary (Mul, left, right)) }
  | left=product SLASH right=unary { Source.mark $startpos $endpos (Binary (Div, left, right)) }
  | left=product PERCENT right=unary { Source.mark $startpos $endpos (Binary (Rem, left, right)) }

unary:
  | value=application { value }
  | MINUS value=unary
    { match value with
      | Literal (Int number) -> Literal (Int (-number))
      | Literal (Float bits) -> Literal (Float (bits lxor (-1 lsl 59)))
      | _ -> Binary (Native "$neg", value, Literal (Int 0)) }

arm_pattern:
  | BAR name=NAME FAT_ARROW
    { if name <> "_" then raise (Types.Error "expected wildcard or constructor");
      fun value -> `Wildcard value }
  | BAR tag=tag indices=list(delimited(LBRACE, NAME, RBRACE)) fields=list(pattern) FAT_ARROW
    { fun value -> `Constructor (Pattern.arm tag indices fields value) }
  | BAR fields=tuple_pattern FAT_ARROW { fun value -> `Tuple (fields, value) }

arm:
  | build=arm_pattern value=body { build value }

do_arm:
  | build=arm_pattern value=do_body { fun owner -> build (value owner) }

do_body:
  | step=do_step { step }
  | INDENT step=do_step DEDENT { step }

do_step:
  | RETURN value=body { fun owner -> App (Name (owner ^ ".return", []), value) }
  | RETURN_BANG value=body { fun _ -> value }
  | LET_BANG pat=pattern ann=option(preceded(COLON, ty)) EQUAL value=body NEWLINE rest=do_step
    { let name, wrap = Pattern.single pat in
      fun owner -> bind_call owner value name ann (wrap (rest owner)) }
  | LET pat=pattern parameters=list(parameter) ann=option(preceded(COLON, ty)) EQUAL value=body NEWLINE rest=do_step
    { let name, wrap = Pattern.single pat in
      fun owner -> Bind (name, Option.map (function_type parameters) ann, lambdas parameters value, wrap (rest owner)) }
  | monadic=do_match family=option(delimited(LBRACKET, identifier, RBRACKET)) value=expr WITH arms=block(do_arm)
    { fun owner ->
        let cases = Pattern.cases family in
        let arms = List.map (fun arm -> arm owner) arms in
        let name = "$matched" in
        if monadic then bind_call owner value name None (cases (Name (name, [])) None arms)
        else cases value None arms }

do_match:
  | MATCH { false }
  | MATCH_BANG { true }

tag:
  | name=TAG { None, name }
  | name=PATH { None, name }
  | pair=QUALIFIED { let family, name = pair in Some family, name }

application:
  | value=atom { value }
  | fn=application arg=atom { Source.mark $startpos $endpos (App (fn, arg)) }
  | fn=application LBRACE arg=index_term RBRACE { Source.mark $startpos $endpos (Inst (fn, arg)) }

atom:
  | value=atomic { Source.mark $startpos $endpos value }

atomic:
  | DO owner=module_path INDENT body=do_step DEDENT { Do (owner, body owner) }
  | RECORD_OPEN fields=record_fields(assignment) RBRACE { Record (None, fields) }
  | value=atom DOT label=NAME { Project (None, value, label) }
  | bytes=STRING { Literal (String bytes) }
  | LPAREN RPAREN { Literal (Sys.opaque_identity Primitive.Unit) }
  | number=NUMBER { Literal (Int number) }
  | bits=FLOAT { Literal (Float bits) }
  | TRUE { Literal (Sys.opaque_identity (Primitive.Bool true)) }
  | FALSE { Literal (Sys.opaque_identity (Primitive.Bool false)) }
  | name=identifier args=angles(ty) { Name (Source.identifier name $startpos(name) $endpos(name), args) }
  | tag=tag args=angles(ty) indices=constructor_indices { Con (tag, args, indices, []) }
  | LPAREN value=expr RPAREN { value }
  | LPAREN first=expr COMMA rest=separated_nonempty_list(COMMA, expr) RPAREN
    { Tuple (None, first :: rest) }

constructor_indices:
  | %prec NO_FIELDS { [] }
  | LBRACE value=index_term RBRACE rest=constructor_indices { value :: rest }

fields(item):
  | { [] }
  | LPAREN items=separated_nonempty_list(COMMA, item) RPAREN { items }