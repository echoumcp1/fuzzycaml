open Env

type t =
  { count : string -> string (* the number of steps, from code for any integer *)
  ; seen : concrete_value list (* values that the counter always takes *)
  }

(* The number of steps of a loop or a recursion: from 0 to [mask], or in a program without
   dead code from 2 to 2 + [mask] / 2, so that the code in it runs. The counter starts or ends
   at [from]. *)
let draw ~mask ~from =
  if Config.without_dead_code ()
  then
    { count = (fun number -> [%string "(2 + (%{number} land %{(mask lsr 1)#Int}))"])
    ; seen = List.map Branches.concrete_int [ from; from + 1 ]
    }
  else { count = (fun number -> [%string "(%{number} land %{mask#Int})"]); seen = [] }
;;
