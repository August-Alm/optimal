%{
open Ast

let function_type parameters result =
  List.fold_right (fun (mode, (name, domain)) codomain ->
    if mode = Erased || Indices.mentions name codomain then Pi (mode, name, domain, codomain)
    else Arr (domain, codomain)) parameters result

let lambdas parameters body =
  List.fold_right (fun (mode, (name, domain)) body ->
    match mode with
    | Erased -> Ghost (name, domain, body)
    | Relevant -> Lam (name, domain, body)) parameters body
%}
%token TYPE OF DEF AND MAIN FUN LET MATCH WITH
%token IMPORT OPEN MODULE SIGNATURE SIG STRUCT END FUNCTOR VAL FAT_ARROW
%token <string> PATH QNAME
%token IF THEN ELSE TRUE FALSE PLUS MINUS SLASH PERCENT LESS LE GE NE EQUAL_EQUAL
%token <int> NUMBER
%token ARROW EQUAL COLON STAR COMMA LPAREN RPAREN LBRACKET RBRACKET LT GT BAR
%token INDENT DEDENT NEWLINE EOF
%token LBRACE RBRACE
%token <string> NAME PARAM TAG
%token <string * string> QUALIFIED
%nonassoc NO_FIELDS
%nonassoc LBRACE
%nonassoc LPAREN
%start <Ast.program> program
%start <Ast.library> library
%%

library:
  | items=list(item) EOF { items }

program:
  | DEF MAIN pair=function_body EOF { let result, main = pair in { items = []; result; main } }
  | first=item rest=program { { rest with items = first :: rest.items } }

item:
  | IMPORT name=TAG { Import name }
  | OPEN name=module_path { Open name }
  | decl=declaration { Declaration decl }
  | value=group { Definition value }
  | SIGNATURE name=TAG EQUAL spec=signature { Signature (name, spec) }
  | MODULE name=TAG constraint_=option(preceded(COLON, signature)) EQUAL value=module_expr
    { Module (name, match constraint_ with None -> value | Some spec -> Seal (value, spec)) }

module_path:
  | name=TAG | name=PATH { name }

module_expr:
  | value=module_app { value }
  | STRUCT items=module_block(item) END { Structure items }
  | FUNCTOR LPAREN name=TAG COLON spec=signature RPAREN FAT_ARROW body=module_expr
    { Functor (name, spec, body) }
  | INDENT value=module_expr DEDENT { value }

module_app:
  | name=module_path { Path name }
  | fn=module_app LPAREN arg=module_path RPAREN { Apply (fn, arg) }

module_block(entry):
  | { [] }
  | INDENT entries=nonempty_list(entry) DEDENT { entries }

signature:
  | name=module_path { Named name }
  | SIG specs=module_block(specification) END { Sig specs }
  | FUNCTOR LPAREN name=TAG COLON input=signature RPAREN ARROW output=signature
    { Arrow (name, input, output) }

specification:
  | VAL name=NAME params=angles(PARAM) COLON value=ty { Value (name, params, value) }
  | TYPE name=NAME params=angles(PARAM) indices=fields(binder) { Abstract (name, params, indices) }
  | decl=declaration { Manifest decl }
  | MODULE name=TAG COLON spec=signature { Submodule (name, spec) }

identifier:
  | name=NAME | name=QNAME { name }

group:
  | DEF name=NAME params=angles(PARAM) pair=function_body others=list(member)
    { let signature, body = pair in { params; members = { name; signature; body } :: others } }

member:
  | AND name=NAME pair=function_body { let signature, body = pair in { name; signature; body } }

function_body:
  | parameters=list(parameter) COLON result=ty EQUAL value=body
    { function_type parameters result, lambdas parameters value }

parameter:
  | LPAREN RPAREN { Relevant, ("$unit", Unit) }
  | LPAREN pair=binder RPAREN { Relevant, pair }
  | LBRACE pair=binder RBRACE { Erased, pair }

declaration:
  | TYPE family=NAME params=angles(PARAM) indices=fields(binder) EQUAL rows=block(alternative)
    { let constructors = List.map (fun (tag, fields, _) -> tag, fields) rows in
      let rules = List.filter_map (fun (tag, _, rule) -> Option.map (fun value -> tag, value) rule) rows in
      { family; params; indices; constructors; rules } }

binder:
  | name=NAME COLON ann=ty { name, ann }

alternative:
  | BAR tag=TAG fields=option(preceded(OF, separated_nonempty_list(STAR, ty)))
    { tag, Option.value fields ~default:[], None }
  | BAR tag=TAG indices=fields(binder) COLON args=separated_nonempty_list(STAR, ty)
    { match List.rev args with
      | Arr (last, result) :: rest -> tag, List.rev (last :: rest), Some (indices, result)
      | [result] -> tag, [], Some (indices, result)
      | _ -> raise (Types.Error "expected constructor fields -> indexed result") }

block(item):
  | { [] }
  | INDENT items=separated_nonempty_list(NEWLINE, item) DEDENT { items }

angles(item):
  | { [] }
  | LT items=separated_nonempty_list(COMMA, item) GT { items }

ty:
  | LPAREN pair=binder RPAREN ARROW cod=ty { let name, dom = pair in Pi (Relevant, name, dom, cod) }
  | LBRACE pair=binder RBRACE ARROW cod=ty { let name, dom = pair in Pi (Erased, name, dom, cod) }
  | atom=atomic_ty { atom }
  | dom=atomic_ty ARROW cod=ty { Arr (dom, cod) }

atomic_ty:
  | param=PARAM { Param param }
  | name=identifier args=angles(ty) indices=fields(index_term)
    { if indices = [] then Data (name, args) else Indexed (name, args, indices) }
  | LPAREN inner=ty RPAREN { inner }

index_term:
  | name=NAME { Variable name }
  | name=TAG args=fields(index_term) { Constructor (name, args) }

body:
  | value=expr { value }
  | INDENT value=expr DEDENT { value }

expr:
  | IF condition=expr THEN yes=body ELSE no=body { If (condition, yes, no) }
  | FUN LPAREN name=NAME COLON dom=ty RPAREN FAT_ARROW value=body { Lam (name, dom, value) }
  | FUN LBRACE name=NAME COLON dom=ty RBRACE FAT_ARROW value=body { Ghost (name, dom, value) }
  | LET name=NAME parameters=list(parameter) ann=option(preceded(COLON, ty)) EQUAL value=body NEWLINE rest=expr
    { Bind (name, Option.map (function_type parameters) ann, lambdas parameters value, rest) }
  | MATCH family=option(delimited(LBRACKET, identifier, RBRACKET)) scrutinee=expr
    result=option(preceded(COLON, ty)) WITH arms=block(arm) { Match (family, scrutinee, result, arms) }
  | value=sum { value }
  | left=sum op=comparison right=sum { Binary (op, left, right) }

comparison:
  | EQUAL | EQUAL_EQUAL { Primitive.Eq }
  | NE { Primitive.Ne }
  | LESS { Primitive.Lt }
  | GT { Primitive.Gt }
  | LE { Primitive.Le }
  | GE { Primitive.Ge }

sum:
  | value=product { value }
  | left=sum PLUS right=product { Binary (Add, left, right) }
  | left=sum MINUS right=product { Binary (Sub, left, right) }

product:
  | value=unary { value }
  | left=product STAR right=unary { Binary (Mul, left, right) }
  | left=product SLASH right=unary { Binary (Div, left, right) }
  | left=product PERCENT right=unary { Binary (Rem, left, right) }

unary:
  | value=application { value }
  | MINUS value=unary
    { match value with
      | Literal (Int number) -> Literal (Int (-number))
      | _ -> Binary (Sub, Literal (Int 0), value) }

arm:
  | BAR tag=tag indices=list(delimited(LBRACE, NAME, RBRACE)) names=fields(NAME) ARROW value=body
    { tag, indices, names, value }

tag:
  | name=TAG { None, name }
  | name=PATH { None, name }
  | pair=QUALIFIED { let family, name = pair in Some family, name }

application:
  | value=atom { value }
  | fn=application arg=atom { App (fn, arg) }
  | fn=application LBRACE arg=index_term RBRACE { Inst (fn, arg) }

atom:
  | LPAREN RPAREN { Literal Unit }
  | number=NUMBER { Literal (Int number) }
  | TRUE { Literal (Bool true) }
  | FALSE { Literal (Bool false) }
  | name=identifier args=angles(ty) { Name (name, args) }
  | tag=tag args=angles(ty) indices=constructor_indices values=fields(expr) { Con (tag, args, indices, values) }
  | LPAREN value=expr RPAREN { value }

constructor_indices:
  | %prec NO_FIELDS { [] }
  | LBRACE value=index_term RBRACE rest=constructor_indices { value :: rest }

fields(item):
  | %prec NO_FIELDS { [] }
  | LPAREN items=separated_nonempty_list(COMMA, item) RPAREN { items }