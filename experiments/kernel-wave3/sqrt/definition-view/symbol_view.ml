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

let json_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (function
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"'; Buffer.contents b

let print_symbol channel gid f arity =
  let kind, library, exported = match f with
    | Lang.FUN {m_source=Lang.Extern e;_} -> "external", e.ext_library, links e.ext_link
    | Lang.FUN {m_source=Lang.Generated (_,s);_} -> "generated", "", ["generated_name",s]
    | Lang.FUN {m_source=Lang.Wsymbol (p,t,n);_} -> "why3", String.concat "." (p@[t]), ["why3_path",String.concat "." n]
    | Lang.ACSL _ -> "acsl", "", []
    | Lang.CTOR _ -> "constructor", "", []
  in
  Printf.fprintf channel "{\"record\":\"symbol\",\"goal\":%s,\"internal_name\":%s,\"arity\":%d,\"kind\":%s,\"library\":%s,\"link\":{"
    (json_string gid) (json_string (Lang.name_of_lfun f)) arity (json_string kind) (json_string library);
  List.iteri (fun i (k,v) ->
    Printf.fprintf channel "%s%s:%s" (if i=0 then "" else ",") (json_string k) (json_string v)) exported;
  output_string channel "}}\n"

let print_dependency channel gid origin property =
  let related = Wpo.goals_of_property property |> List.map Wpo.get_gid in
  Printf.fprintf channel "{\"record\":\"dependency\",\"goal\":%s,\"origin\":%s,\"property_name\":%s,\"description\":%s,\"generated_goal_ids\":[%s]}\n"
    (json_string gid) (json_string origin)
    (json_string (Property.Names.get_prop_name_id property))
    (json_string (Format.asprintf "%a" Property.pretty property))
    (String.concat "," (List.map json_string related))

let inspect channel goal =
  let gid = Wpo.get_gid goal in
  let target = Sys.getenv "WP_SYMBOL_GOAL" in
  if target = gid then WpContext.on_context (Wpo.get_context goal) (fun () ->
    let _, (hypotheses, conclusion) = Wpo.compute goal in
    let sequent_path = Filename.concat (Filename.dirname (Sys.getenv "WP_SYMBOL_OUT")) "sequent.txt" in
    let sequent_channel = open_out_gen [Open_wronly;Open_creat;Open_excl;Open_text] 0o644 sequent_path in
    Fun.protect ~finally:(fun () -> close_out sequent_channel) (fun () ->
      let fmt = Format.formatter_of_out_channel sequent_channel in
      Format.fprintf fmt "Exact generated goal: %s@.%a@." gid !Conditions.pretty (hypotheses,conclusion);
      Format.pp_print_flush fmt ());
    let visited = ref F.Tset.empty in
    let rec term t =
      if not (F.Tset.mem t !visited) then begin
        visited := F.Tset.add t !visited;
        (match F.repr t with
        | L.Fun (f,args) ->
          print_symbol channel gid f (List.length args);
          if String.starts_with ~prefix:"L_dag_" (Lang.name_of_lfun f) then
            (try
              let d = Definitions.find_symbol f in
              Printf.fprintf channel "{\"record\":\"definition\",\"goal\":%s,\"internal_name\":%s,\"body\":%s}\n"
                (json_string gid) (json_string (Lang.name_of_lfun f))
                (json_string (Format.asprintf "%a" Definitions.pp_dfun d));
              (match d.Definitions.d_definition with
                | Definitions.Function (_,Definitions.Def,u) -> term u
                | Definitions.Predicate (Definitions.Def,p) -> pred p
                | _ -> ())
             with Not_found -> ())
        | _ -> ());
        F.QED.lc_iter term t
      end
    and pred p = term (F.e_prop p)
    and sequence s = Conditions.iter (fun step ->
      List.iter (print_dependency channel gid "assumption_step") step.Conditions.deps;
      match step.Conditions.condition with
      | Conditions.Type p | Conditions.Have p | Conditions.When p
      | Conditions.Core p | Conditions.Init p -> pred p
      | Conditions.Branch (p,a,b) -> pred p; sequence a; sequence b
      | Conditions.Either ss -> List.iter sequence ss
      | Conditions.Probe (_,t) -> term t
      | Conditions.State _ -> ()) s
    in
    Printf.fprintf channel "{\"record\":\"goal\",\"goal\":%s}\n" (json_string gid);
    Property.Set.iter (print_dependency channel gid "goal_annotation") goal.Wpo.po_formula.Wpo.VC_Annot.deps;
    sequence hypotheses; pred conclusion;
    Printf.fprintf channel "{\"record\":\"end\",\"goal\":%s,\"term_count\":%d}\n" (json_string gid) (F.Tset.cardinal !visited)
  ) ()

let run () =
  match Sys.getenv_opt "WP_SYMBOL_OUT", Sys.getenv_opt "WP_SYMBOL_GOAL" with
  | Some path, Some _ ->
    let channel = open_out_gen [Open_wronly;Open_creat;Open_excl;Open_text] 0o644 path in
    Fun.protect ~finally:(fun () -> close_out channel)
      (fun () -> Wpo.iter_on_goals (inspect channel))
  | _ -> ()

let () = Boot.Main.extend run
