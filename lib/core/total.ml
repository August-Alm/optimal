open Core
open Indices

let check env (group : checked_group) =
  if group.params <> [] then fail "@total functions must be monomorphic";
  let split member =
    let rec peel inputs signature body = match signature, body with
      | (Pi (Relevant, _, _, rest) | Arr (_, rest)), Lam (name, domain, body) ->
          sort env domain;
          peel ((name, domain) :: inputs) rest body
      | output, body ->
          if inputs = [] then fail "@total functions require an argument";
          sort env output;
          member.name, (List.rev inputs, output, body) in
    peel [] member.signature member.body in
  let members = List.map split group.members in
  let decreasing = ref None in
  let verify (name, (inputs, output, body)) = Source.definition name (fun () ->
    let locals = List.mapi (fun position (key, _) -> key, Some (position, false)) inputs |> List.rev in
    let origin locals = function
      | Name (key, []) -> List.assoc_opt key locals |> Option.join
      | _ -> None in
    let rec translate locals expr =
      let visit = translate locals in
      match expr with
      | Name (key, []) when List.mem_assoc key locals -> Local key
      | Con ((_, tag), [], [], fields) -> Build (tag, List.map visit fields)
      | Bind (key, _, value, body) ->
          Let (key, visit value, translate ((key, origin locals value) :: locals) body)
      | Match (_, value, _, arms) ->
          let child = Option.map (fun (position, _) -> position, true) (origin locals value) in
          let arm ((_, tag), ghosts, names, body) =
            if ghosts <> [] then fail "indexed matches are not supported in @total functions";
            let fields = List.map (fun key -> key, child) names in
            tag, (names, translate (fields @ locals) body) in
          Cases (visit value, List.map arm arms)
      | App _ ->
          let rec call args = function
            | App (fn, arg) -> call (arg :: args) fn
            | Name (callee, []) when not (List.mem_assoc callee locals) ->
                let domains = match List.assoc_opt callee members with
                  | None -> (total env callee).inputs
                  | Some (domains, _, _) ->
                      let smaller = List.mapi (fun position arg ->
                        if origin locals arg = Some (position, true) then Some position else None) args
                        |> List.filter_map Fun.id in
                      let common = match !decreasing with
                        | None -> smaller
                        | Some previous -> List.filter (fun pos -> List.mem pos previous) smaller in
                      if common = [] then
                        fail "@total group needs a common structurally decreasing argument in call to %s" (display_name callee);
                      decreasing := Some common;
                      domains in
                ignore (zip callee domains args);
                Invoke (callee, List.map visit args)
            | _ -> fail "@total functions require direct, fully applied calls" in
          call [] expr
      | _ -> fail "@total functions support only variables, constructors, lets, matches and total calls" in
    name, { inputs; output; equation = translate locals body }) in
  let verified = List.map verify members in
  List.iter (fun (name, fn) -> Hashtbl.replace env.totals name fn) verified