%{ open Ast %}
%token TYPE OF DEF AND MAIN BASE FUN LET MATCH WITH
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
  | declarations=list(declaration) definitions=list(group) EOF { { declarations; definitions } }

program:
  | decls=list(declaration) rest=definitions
    { let groups, result, main = rest in { decls; groups; result; main } }

definitions:
  | DEF MAIN COLON result=ty EQUAL main=body EOF { [], result, main }
  | first=group rest=definitions
    { let groups, result, main = rest in first :: groups, result, main }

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
  | name=NAME args=angles(ty) { Data (name, args) }
  | LPAREN inner=ty RPAREN { inner }

body:
  | value=expr { value }
  | INDENT value=expr DEDENT { value }

expr:
  | IF condition=expr THEN yes=body ELSE no=body { If (condition, yes, no) }
  | FUN LPAREN name=NAME COLON dom=ty RPAREN ARROW value=body { Lam (name, dom, value) }
  | LET name=NAME COLON ann=ty EQUAL value=body NEWLINE rest=expr { Bind (name, ann, value, rest) }
  | MATCH family=option(delimited(LBRACKET, NAME, RBRACKET)) scrutinee=expr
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
  | pair=QUALIFIED { let family, name = pair in Some family, name }

application:
  | value=atom { value }
  | fn=application arg=atom { App (fn, arg) }

atom:
  | number=NUMBER { Literal (Int number) }
  | TRUE { Literal (Bool true) }
  | FALSE { Literal (Bool false) }
  | name=NAME args=angles(ty) { Name (name, args) }
  | tag=tag args=angles(ty) values=fields(expr) { Con (tag, args, values) }
  | LPAREN value=expr RPAREN { value }

fields(item):
  | %prec NO_FIELDS { [] }
  | LPAREN items=separated_nonempty_list(COMMA, item) RPAREN { items }