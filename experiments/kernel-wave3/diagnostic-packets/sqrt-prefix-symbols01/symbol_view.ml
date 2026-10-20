(* Read-only diagnostic hook. No assumptions, tactics or term rewrites. *)
open Wp
module F = Lang.F
module L = Qed.Logic

let links = function
  | Qed.Engine.F_call s -> ["call",s]
  | Qed.Engine.F_subst (s,t) -> ["substitution_name",s; "template",t]
  | Qed.Engine.F_left s -> ["left",s]
  | Qed.Engine.F_right s -> ["right",s]
  | Qed.Engine.F_list (s,t) -> ["cons",s; "nil",t]
  | Qed.Engine.F_assoc s -> ["associative",s]
  | Qed.Engine.F_bool_prop (s,t) -> ["bool",s; "prop",t]

let print_symbol channel gid f arity =
  let kind, library, exported = match f with
    | Lang.FUN {m_source=Lang.Extern e;_} -> "external", e.ext_library, links e.ext_link
    | Lang.FUN {m_source=Lang.Generated (_,s);_} -> "generated", "", ["generated_name",s]
    | Lang.FUN {m_source=Lang.Wsymbol (p,t,n);_} -> "why3", String.concat "." (p@[t]), ["why3_path",String.concat "." n]
    | Lang.ACSL _ -> "acsl", "", []
    | Lang.CTOR _ -> "constructor", "", []
  in
  (* %S is OCaml escaping; a parser decodes it, not a JSON claim. *)
  Printf.fprintf channel "SYMBOL %S %S %d %S %S" gid (Lang.name_of_lfun f) arity kind library;
  List.iter (fun (k,v) -> Printf.fprintf channel " %S %S" k v) exported;
  output_char channel '\n'

let inspect channel goal =
  let gid = Wpo.get_gid goal in
  let target = Sys.getenv "WP_SYMBOL_GOAL" in
  if target = gid then WpContext.on_context (Wpo.get_context goal) (fun () ->
    let _, (hypotheses, conclusion) = Wpo.compute goal in
    let visited = ref F.Tset.empty in
    let rec term t =
      if not (F.Tset.mem t !visited) then begin
        visited := F.Tset.add t !visited;
        (match F.repr t with L.Fun (f,args) -> print_symbol channel gid f (List.length args) | _ -> ());
        F.QED.lc_iter term t
      end
    and pred p = term (F.e_prop p)
    and sequence s = Conditions.iter (fun step ->
      match step.Conditions.condition with
      | Conditions.Type p | Conditions.Have p | Conditions.When p
      | Conditions.Core p | Conditions.Init p -> pred p
      | Conditions.Branch (p,a,b) -> pred p; sequence a; sequence b
      | Conditions.Either ss -> List.iter sequence ss
      | Conditions.Probe (_,t) -> term t
      | Conditions.State _ -> ()) s
    in
    Printf.fprintf channel "GOAL %S\n" gid;
    sequence hypotheses; pred conclusion;
    Printf.fprintf channel "END %S %d\n" gid (F.Tset.cardinal !visited)
  ) ()

let run () =
  match Sys.getenv_opt "WP_SYMBOL_OUT", Sys.getenv_opt "WP_SYMBOL_GOAL" with
  | Some path, Some _ ->
    let channel = open_out_gen [Open_wronly;Open_creat;Open_excl;Open_text] 0o644 path in
    Fun.protect ~finally:(fun () -> close_out channel)
      (fun () -> Wpo.iter_on_goals (inspect channel))
  | _ -> ()

let () = Boot.Main.extend run
