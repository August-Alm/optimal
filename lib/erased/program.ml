type t = {
  decls : Types.data_decl list;
  library : Terms.group list;
  main : Terms.expr;
  result : Types.ty;
}