type 'a chain = Nil | Cons of 'a * 'a chain
type day = Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday

let rec map transform = function
  | Nil -> Nil
  | Cons (head, tail) -> Cons (transform head, map transform tail)

let rec unfold finished emit next seed =
  if finished seed then Nil
  else Cons (emit seed, unfold finished emit next (next seed))

let day_of number =
  match number mod 7 with
  | 1 -> Monday | 2 -> Tuesday | 3 -> Wednesday | 4 -> Thursday
  | 5 -> Friday | 6 -> Saturday | _ -> Sunday

let mk_days count =
  if count <= 0 then Nil
  else unfold (fun number -> number > count) day_of succ 1

let rec last_or last = function
  | Nil -> last
  | Cons (head, tail) -> last_or head tail

let increase = function
  | Monday -> Tuesday | Tuesday -> Wednesday | Wednesday -> Thursday
  | Thursday -> Friday | Friday -> Saturday | Saturday -> Sunday | Sunday -> Monday

let to_int = function
  | Monday -> 1 | Tuesday -> 2 | Wednesday -> 3 | Thursday -> 4
  | Friday -> 5 | Saturday -> 6 | Sunday -> 7

let days count =
  let original = mk_days count in
  let increased = map increase original in
  let numbers = map to_int increased in
  last_or 0 numbers

let rec triangular number =
  if number <= 0 then 0 else number + triangular (number - 1)

let rec sweep transform number =
  if number <= 0 then 0 else transform number + sweep transform (number - 1)

let rec again count last =
  if count < 1 then last
  else again (count - 1) (sweep (fun number -> triangular 100 + number) 100)

let () =
  let count = int_of_string Sys.argv.(2) in
  let run = match Sys.argv.(1) with
    | "map" -> days
    | "sharing" -> (fun count -> again count 0)
    | _ -> invalid_arg "expected map or sharing"
  in
  let start = Unix.gettimeofday () in
  let result = run count in
  let elapsed = Unix.gettimeofday () -. start in
  Printf.printf "%d\n" result;
  Printf.eprintf "%.6f s\n" elapsed