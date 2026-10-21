(* Read-only inventory: no compute/prover/rewrites, no goal mutation. *)
open Wp
let j s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (function
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"'; Buffer.contents b
let run () = match Sys.getenv_opt "WP_INVENTORY_OUT" with
| None -> ()
| Some file ->
  let out = open_out_gen [Open_wronly;Open_creat;Open_excl;Open_text] 0o644 file in
  Fun.protect ~finally:(fun () -> close_out out) (fun () ->
    Wpo.iter_on_goals (fun g ->
      let p = Wpo.get_property g in
      Printf.fprintf out "{\"goal\":%s,\"property\":%s,\"description\":%s,\"hints\":[%s],\"dependencies\":["
        (j (Wpo.get_gid g)) (j (Property.Names.get_prop_name_id p))
        (j (Format.asprintf "%a" Property.pretty p))
        (String.concat "," (List.map (fun s -> j (ProofStrategy.name s)) (ProofStrategy.hints g)));
      let first = ref true in
      Property.Set.iter (fun p ->
        if !first then first := false else output_char out ',';
        Printf.fprintf out "{\"property\":%s,\"description\":%s,\"selected_goal_ids\":[%s]}"
          (j (Property.Names.get_prop_name_id p)) (j (Format.asprintf "%a" Property.pretty p))
          (String.concat "," (List.map (fun g -> j (Wpo.get_gid g)) (Wpo.goals_of_property p))))
        g.Wpo.po_formula.Wpo.VC_Annot.deps;
      output_string out "]}\n"))
let () = Boot.Main.extend run
