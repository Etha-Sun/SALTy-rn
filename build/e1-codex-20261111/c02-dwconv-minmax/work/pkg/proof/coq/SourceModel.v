(* C-018: dw_data(F) and dw_output(W,O) are separated in every C contract.
   Read-only aliasing within F remains allowed. No in-place calls are covered. *)
From Coq Require Import ZArith List Bool Lia.
From AUXLib Require Import ListLib.
From Dwconv Require Export Program MemoryInterface ArrayBorrow.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Definition dw_channels := channels.
Definition dw_width := width.
Definition dw_input := table.
Definition dw_weights := weights.
Definition dw_out := output.
Definition dw_input_stride := table_stride.
Definition dw_out_increment := output_increment.
Definition dw_offset := input_offset.
Definition dw_pixel_stride := input_pixel_stride.
Definition dw_zero_ptr := zero.
Definition dw_table (D:Geometry) (p:Z) := address_at (table D) (table_stride D) p.
Definition dw_offset_at (D:Geometry) (p:Z) := address_at (input_offset D) (input_pixel_stride D) p.
Definition dw_output_at (D:Geometry) (p:Z) := address_at (output D) (4*channels D+output_increment D) p.
Definition dw_input_row (P:DwPtrMap) (D:Geometry) (p t:Z) := input_row (dw_ptr_get P) D p t.
Definition dw_bitmem (F:DwROMap) : ReadMemory := fun p=>bits_of_fp32(dw_get F p).
Definition dw_padding (c:Z) := 4*((c+3)/4).
Definition dw_valid (F:DwROMap) (P:DwPtrMap) (W:list Z) (D:Geometry) : Prop :=
 0<channels D /\ 0<width D /\
 dw_window F (weights D) (4*dw_padding(channels D)) /\
 (forall p,0<=p<width D ->
    dw_ptr_window P (dw_table D p) 3 /\
    (forall t,0<=t<3 -> dw_ptr_get P (dw_table D p+8*t)<>0 /\
      dw_window F (dw_input_row P D p t) (dw_padding(channels D))) /\
    dw_write_window W (dw_output_at D p) (channels D)).
Definition dw_a_value (F:DwROMap) (P:DwPtrMap) (D:Geometry) (p c:Z) (lo hi:fp32) :=
 fp32_of_bits (a_value (dw_bitmem F) (dw_ptr_get P) D p c (bits_of_fp32 lo) (bits_of_fp32 hi)).
Definition dw_b_value (F:DwROMap) (P:DwPtrMap) (D:Geometry) (base vl p lane:Z) (lo hi:fp32) :=
 fp32_of_bits (b_value (dw_bitmem F) (dw_ptr_get P) D base vl p lane (bits_of_fp32 lo) (bits_of_fp32 hi)).
Definition dw_A_channels (F:DwROMap) (P:DwPtrMap) (D:Geometry) (p count:Z) (lo hi:fp32) (O:DwOutput) :=
 fold_left (fun s c=>dw_output_put s (dw_output_at D p+4*Z.of_nat c)
   (dw_a_value F P D p (Z.of_nat c) lo hi)) (seq 0(Z.to_nat count)) O.
Definition dw_A_pixels (F:DwROMap) (P:DwPtrMap) (D:Geometry) (count:Z) (lo hi:fp32) (O:DwOutput) :=
 fold_left (fun s p=>dw_A_channels F P D (Z.of_nat p) (channels D) lo hi s)
 (seq 0(Z.to_nat count)) O.
Definition dw_A_progress (F:DwROMap) (P:DwPtrMap) (D:Geometry) (p c:Z) (lo hi:fp32) (O:DwOutput) :=
 dw_A_channels F P D p c lo hi (dw_A_pixels F P D p lo hi O).
Definition dw_A_result (F:DwROMap) (P:DwPtrMap) (D:Geometry) (lo hi:fp32) (O:DwOutput) :=
 dw_A_pixels F P D (width D) lo hi O.
Definition dw_B_pixel (F:DwROMap) (P:DwPtrMap) (D:Geometry) (base vl p:Z) (lo hi:fp32) (O:DwOutput) :=
 fold_left (fun s lane=>dw_output_put s (dw_output_at D p+4*(base+Z.of_nat lane))
 (dw_b_value F P D base vl p (Z.of_nat lane) lo hi)) (seq 0(Z.to_nat vl)) O.
Definition dw_B_pixels (F:DwROMap) (P:DwPtrMap) (D:Geometry) (base vl count:Z) (lo hi:fp32) (O:DwOutput) :=
 fold_left (fun s p=>dw_B_pixel F P D base vl (Z.of_nat p) lo hi s)
 (seq 0(Z.to_nat count)) O.
Fixpoint dw_B_chunks (fuel:nat) (vf:Z->Z) (F:DwROMap) (P:DwPtrMap) (D:Geometry)
 (base remaining:Z) (lo hi:fp32) (O:DwOutput) : DwOutput :=
 match fuel with
 | Datatypes.O=>O
 | S k=>if remaining<=?0 then O else
   let vl:=vf remaining in dw_B_chunks k vf F P D (base+vl) (remaining-vl) lo hi
    (dw_B_pixels F P D base vl (width D) lo hi O)
 end.
Definition dw_B_result (vf:Z->Z) (F:DwROMap) (P:DwPtrMap) (D:Geometry) (lo hi:fp32) (O:DwOutput) :=
 dw_B_chunks (Z.to_nat(channels D)) vf F P D 0 (channels D) lo hi O.
Definition dw_observe (a b:fp32) : Prop := fp32_eq a b \/ (fp32_isNaN a /\ fp32_isNaN b).
Definition dw_cell_related (a b:option fp32) : Prop :=
 match a,b with None,None=>True | Some x,Some y=>dw_observe x y | _,_=>False end.
Definition dw_written (D:Geometry) (p:Z) : Prop :=
 exists pixel c, 0<=pixel<width D /\ 0<=c<channels D /\ p=dw_output_at D pixel+4*c.
Definition dw_result_related (W:list Z) (D:Geometry) (initial expected actual:DwOutput) : Prop :=
 (forall p,In p W -> dw_cell_related (actual p) (expected p)) /\
 (forall p,In p W -> ~dw_written D p -> actual p=initial p).

(* The prefix model stops at the current reachable strip-mining cursor. *)
Inductive dw_B_cursor (vf:Z->Z) (total:Z) : Z->Prop :=
| cursor_zero : dw_B_cursor vf total 0
| cursor_step : forall base, dw_B_cursor vf total base -> base<total ->
 dw_B_cursor vf total (base+vf(total-base)).
Fixpoint dw_B_prefix_run (fuel:nat) (vf:Z->Z) (F:DwROMap) (P:DwPtrMap)
 (D:Geometry) (limit base remaining:Z) (lo hi:fp32) (O:DwOutput) : DwOutput :=
 match fuel with
 | Datatypes.O=>O
 | S k=>if (base<?limit) && (0<?remaining) then
    let vl:=vf remaining in dw_B_prefix_run k vf F P D limit (base+vl) (remaining-vl) lo hi
      (dw_B_pixels F P D base vl (width D) lo hi O)
   else O
 end.
Definition dw_B_progress (vf:Z->Z) (F:DwROMap) (P:DwPtrMap) (D:Geometry)
 (base:Z) (lo hi:fp32) (O:DwOutput) :=
 dw_B_prefix_run (Z.to_nat(channels D)) vf F P D base 0 (channels D) lo hi O.
Definition dw_B_inner_progress (vf:Z->Z) (F:DwROMap) (P:DwPtrMap) (D:Geometry)
 (base vl pixel:Z) (lo hi:fp32) (O:DwOutput) :=
 dw_B_pixels F P D base vl pixel lo hi (dw_B_progress vf F P D base lo hi O).
Definition dw_vload (F:DwROMap) (p n:Z) : list Z :=
 VektoRvv.RvvModel.rv_vle_f32_list n (sublist 0 n (dw_span F p n)).
