type target = Local of int * int | Export of string [@@deriving yojson]

type t = {
  dependencies : target array;
  parameters : bool list;
  fans : int;
  graph : Sine.definition;
} [@@deriving yojson]