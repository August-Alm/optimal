open Core

let family arity = "$tuple" ^ string_of_int arity

let declaration arity =
  let params = List.init arity string_of_int in
  let fields = List.map (fun name -> Param name) params in
  let family = family arity in
  let signature = List.fold_right (fun field rest -> Arr (field, rest)) fields (Data (family, fields)) in
  { family; params; indices = []; labels = []; constructors = ["$tuple", signature] }

let merge declarations =
  let seen = Hashtbl.create 4 in
  List.filter (fun decl ->
    if not (String.starts_with ~prefix:"$tuple" decl.family) then true
    else begin
      let arity = List.length decl.params in
      if arity < 2 || decl <> declaration arity then raise (Types.Error "invalid tuple declaration");
      let fresh = not (Hashtbl.mem seen arity) in
      Hashtbl.replace seen arity ();
      fresh
    end) declarations

module Arities = Set.Make (Int)

let layouts ?main declarations parameters groups =
  let used = ref Arities.empty in
  let record fields = used := Arities.add (List.length fields) !used in
  let rec ty = function
    | Product fields -> record fields; List.iter ty fields
    | Data (_, args) | Indexed (_, args, _) -> List.iter ty args
    | Pi (_, _, domain, result) | Arr (domain, result) -> ty domain; ty result
    | Int | Float | Bool | Unit | String | Param _ -> () in
  let rec term = function
    | Impossible | Literal _ -> ()
    | Name (_, args) -> List.iter ty args
    | Tuple (_, fields) -> record fields; List.iter term fields
    | Record (_, fields) -> List.iter (fun (_, value) -> term value) fields
    | Project (_, value, _) -> term value
    | Con (_, args, _, fields) -> List.iter ty args; List.iter term fields
    | Lam (_, domain, body) | Ghost (_, domain, body) -> ty domain; term body
    | Inst (value, _) | Lambda (_, value) | Do (_, value) -> term value
    | App (left, right) | Binary (_, left, right) -> term left; term right
    | If (cond, yes, no) -> term cond; term yes; term no
    | Bind (_, ann, value, body) -> Option.iter ty ann; term value; term body
    | Unpack (names, value, ann, body) -> record names; Option.iter ty ann; term value; term body
    | Match (_, value, ann, arms) ->
        term value; Option.iter ty ann; List.iter (fun (_, _, _, body) -> term body) arms in
  List.iter (fun decl -> List.iter (fun (_, signature) -> ty signature) decl.constructors) declarations;
  List.iter ty parameters;
  List.iter (fun group -> List.iter (fun member -> ty member.signature; term member.body) group.members) groups;
  Option.iter (fun (result, body) -> ty result; term body) main;
  List.map declaration (Arities.elements !used)