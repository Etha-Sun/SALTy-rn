(* Read-only proof-tree diagnostic: no proof state updates. *)
open Wp
let run () =
  Wpo.iter_on_goals (fun main ->
    if Wpo.get_gid main = "typed_raw_fma_riscv_vsse32_v_u32m8_loop_invariant_2_preserved" then begin
      let tree = ProofEngine.proof ~main in
      let rec visit labels n =
        match ProofEngine.children n with
        | [] ->
          let g = ProofEngine.goal n in
          WpContext.on_context (Wpo.get_context g) (fun () ->
            let _,seq = Wpo.compute g in
            let out=open_out (Filename.concat (Sys.getenv "LEAF_OUT") (Wpo.get_gid g ^ ".txt")) in
            let fmt=Format.formatter_of_out_channel out in
            Format.fprintf fmt "Path: %s@.Goal: %s@.locally_proved=%b fully_proved=%b depth=%d@.%a@."
              (String.concat " / " labels) (Wpo.get_gid g) (ProofEngine.locally_proved n) (ProofEngine.fully_proved n) (ProofEngine.depth n) !Conditions.pretty seq;
            List.iter (fun (p,r) -> Format.fprintf fmt "Result: %s %a@." (Prover.ident p) VCS.pp_result r) (Wpo.get_prover_results g);
            Format.pp_print_flush fmt (); close_out out) ()
        | cs -> List.iter (fun (label,c) -> visit (labels@[label]) c) cs
      in visit [] (ProofEngine.root tree)
    end)
let () = Boot.Main.extend run
