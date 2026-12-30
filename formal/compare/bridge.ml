let () =
 try while true do
  let input=read_line() |> String.split_on_char ' ' |> List.filter ((<>) "") |> List.map int_of_string in
  let out=Scan.signature input in
  out |> List.map (fun xs -> String.concat " " (List.map string_of_int xs)) |> String.concat "," |> print_endline
 done with End_of_file -> ()
