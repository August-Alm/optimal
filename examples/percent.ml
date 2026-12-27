let byte code = String.make 1 (Char.chr code)

let hex digit = byte (if digit < 10 then 48 + digit else 55 + digit)

let unreserved code =
  if code < 48 then code = 45 || code = 46
  else if code <= 57 then true
  else if code < 65 then false
  else if code <= 90 then true
  else if code < 97 then code = 95
  else if code <= 122 then true
  else code = 126

let encode code =
  if unreserved code then byte code
  else ("%" ^ hex (code / 16)) ^ hex (code mod 16)

let rec range text start count =
  if count = 0 then ""
  else if count = 1 then encode (Char.code text.[start])
  else
    let half = count / 2 in
    range text start half ^ range text (start + half) (count - half)

let process file =
  let text = In_channel.with_open_bin "input.bin" In_channel.input_all in
  output_string file (range text 0 (String.length text))

let () = Out_channel.with_open_bin "output.txt" process