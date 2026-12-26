open Env

type t =
  { count : string -> string (* the number of steps, from code for any integer *)
  ; seen : concrete_value list (* values that the counter always takes *)
  }

(* How often a loop or a recursion runs: at most [mask] times, and in a program without dead
   code at least twice. The counter starts or ends at [from]. *)
let draw ~mask ~from =
  if Config.without_dead_code ()
  then
    { count = (fun number -> [%string "(2 + (%{number} land %{(mask lsr 1)#Int}))"])
    ; seen = List.map Branches.concrete_int [ from; from + 1 ]
    }
  else { count = (fun number -> [%string "(%{number} land %{mask#Int})"]); seen = [] }
;;
