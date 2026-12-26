type target = Local of int * int | Export of string [@@deriving yojson]

type t = {
  dependencies : target array;
  parameters : bool list;
  dispatch : int list;
  fans : int;
  graph : Sine.definition;
} [@@deriving yojson]