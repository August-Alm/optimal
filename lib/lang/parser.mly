%{ open Ast %}
%token TYPE OF DEF AND MAIN BASE FUN LET MATCH WITH
%token IMPORT OPEN MODULE SIGNATURE SIG STRUCT END FUNCTOR VAL FAT_ARROW
%token <string> PATH QNAME
%token IF THEN ELSE TRUE FALSE PLUS MINUS SLASH PERCENT LESS LE GE NE EQUAL_EQUAL
%token <int> NUMBER
%token ARROW EQUAL COLON STAR COMMA LPAREN RPAREN LBRACKET RBRACKET LT GT BAR
%token INDENT DEDENT NEWLINE EOF
%token <string> NAME PARAM TAG
%token <string * string> QUALIFIED
%nonassoc NO_FIELDS
%nonassoc LPAREN
%start <Ast.program> program
%start <Ast.library> library
%%

library:
  | items=list(item) EOF { items }

program:
  | DEF MAIN COLON result=ty EQUAL main=body EOF { { items = []; result; main } }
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
  | TYPE name=NAME params=angles(PARAM) { Abstract (name, params) }
  | decl=declaration { Manifest decl }
  | MODULE name=TAG COLON spec=signature { Submodule (name, spec) }

identifier:
  | name=NAME | name=QNAME { name }

group:
  | DEF name=NAME params=angles(PARAM) COLON signature=ty EQUAL first=body others=list(member)
    { let members = { name; signature; body = first } :: others in { params; members } }

member:
  | AND name=NAME COLON signature=ty EQUAL body=body { { name; signature; body } }

declaration:
  | TYPE family=NAME params=angles(PARAM) EQUAL constructors=block(alternative)
    { { family; params; constructors } }

alternative:
  | BAR tag=TAG fields=option(preceded(OF, separated_nonempty_list(STAR, ty)))
    { tag, Option.value fields ~default:[] }

block(item):
  | { [] }
  | INDENT items=separated_nonempty_list(NEWLINE, item) DEDENT { items }

angles(item):
  | { [] }
  | LT items=separated_nonempty_list(COMMA, item) GT { items }

ty:
  | atom=atomic_ty { atom }
  | dom=atomic_ty ARROW cod=ty { Arr (dom, cod) }

atomic_ty:
  | BASE { Base }
  | param=PARAM { Param param }
  | name=identifier args=angles(ty) { Data (name, args) }
  | LPAREN inner=ty RPAREN { inner }

body:
  | value=expr { value }
  | INDENT value=expr DEDENT { value }

expr:
  | IF condition=expr THEN yes=body ELSE no=body { If (condition, yes, no) }
  | FUN LPAREN name=NAME COLON dom=ty RPAREN ARROW value=body { Lam (name, dom, value) }
  | LET name=NAME COLON ann=ty EQUAL value=body NEWLINE rest=expr { Bind (name, ann, value, rest) }
  | MATCH family=option(delimited(LBRACKET, identifier, RBRACKET)) scrutinee=expr
    COLON result=ty WITH arms=block(arm) { Match (family, scrutinee, result, arms) }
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
  | BAR tag=tag names=fields(NAME) ARROW value=body { tag, names, value }

tag:
  | name=TAG { None, name }
  | name=PATH { None, name }
  | pair=QUALIFIED { let family, name = pair in Some family, name }

application:
  | value=atom { value }
  | fn=application arg=atom { App (fn, arg) }

atom:
  | number=NUMBER { Literal (Int number) }
  | TRUE { Literal (Bool true) }
  | FALSE { Literal (Bool false) }
  | name=identifier args=angles(ty) { Name (name, args) }
  | tag=tag args=angles(ty) values=fields(expr) { Con (tag, args, values) }
  | LPAREN value=expr RPAREN { value }

fields(item):
  | %prec NO_FIELDS { [] }
  | LPAREN items=separated_nonempty_list(COMMA, item) RPAREN { items }