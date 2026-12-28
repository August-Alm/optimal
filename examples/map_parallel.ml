type 'a list = Nil | Cons of 'a * 'a list

let rec range (count : int) : int list =
  if count <= 0 then Nil
  else Cons (count, range (count - 1))

let rec map (f : 'a -> 'b) (xs : 'a list) : 'b list =
  match xs with
  | Nil -> Nil
  | Cons (x, tail) -> Cons (f x, map f tail)

let rec iterate (count : int) (value : int) : int =
  if count <= 0 then value
  else iterate (count - 1) ((value * 3 + 1) mod 100003)

let transform (value : int) : int = iterate 500 value

let rec alternating_sum (xs : int list) : int =
  match xs with
  | Nil -> 0
  | Cons (x, tail) -> x - alternating_sum tail

let () =
  let start = Unix.gettimeofday () in
  let main = alternating_sum (map transform (range 4096)) in
  let elapsed = Unix.gettimeofday () -. start in
  Printf.printf "%d\n" main;
  Printf.eprintf "%.6f s\n" elapsed