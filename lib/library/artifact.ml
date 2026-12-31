type member = {
  reduction : Core.total_function option;
  name : string;
  dependent : string list * Core.ty;
  signature : Types.ty;
  tuple_only : bool [@default false];
  implementation : Template.t;
}
[@@deriving yojson]

type group = { scheme : Scheme.t; members : member list } [@@deriving yojson]

type t = {
  name : string;
  interface : Interface.t;
  signature_text : string;
  requires : (string * string) list;
  declarations : Ast.data_decl list;
  families : string array;
  groups : group list;
} [@@deriving yojson]

let version = "optimal-library-v3"

let fingerprint library =
  to_yojson library |> Yojson.Safe.to_string |> Digest.string |> Digest.to_hex

let save path library =
  Yojson.Safe.to_file path (`List [`String version; to_yojson library; `String (fingerprint library)])

let load path =
  let fail message = raise (Types.Error (path ^ ": " ^ message)) in
  try match Yojson.Safe.from_file path with
    | `List [`String format; payload; `String checksum] when format = version ->
        (match of_yojson payload with
        | Error message -> fail message
        | Ok library ->
            if fingerprint library <> checksum then fail "library checksum mismatch";
            library)
    | `List (`String ("optimal-library-v1" | "optimal-library-v2") :: _) -> fail "recompile this library with the PINE compiler"
    | _ -> fail "unsupported library format"
  with Yojson.Json_error message -> fail message