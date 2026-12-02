(* ===== MM block: lane lemmas for max/min (W09, W07, W21) ===== *)
Lemma mm_bof : forall z, 0 <= z < 4294967296 -> bits_of_fp32 (fp32_of_bits z) = z.
Proof. intros z H. exact (X86Lib.X86Base.bits32_of32 z H). Qed.

(* W09: Bcompare-based selection, bit patterns <-> floats *)
Lemma mm_sel_gt : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  bits_of_fp32 (match Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b) with Some Gt => fp32_of_bits a | _ => fp32_of_bits b end)
  = match Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b) with Some Gt => a | _ => b end.
Proof. intros a b Ha Hb. destruct (Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b)) as [[]|]; apply mm_bof; assumption. Qed.

(* W07: the wrapping conversions of the package are the identity on [0,2^32) *)
Lemma mm_wrap_id : forall a, 0 <= a < 4294967296 -> ((a + 2147483648) mod 4294967296 - 2147483648) mod 4294967296 = a.
Proof. intros a H. zlia. Qed.

Lemma mm_w07_max : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  ((bits_of_fp32 (match fp32_compare (fp32_of_bits (((a + 2147483648) mod 4294967296 - 2147483648) mod 4294967296))
                                     (fp32_of_bits (((b + 2147483648) mod 4294967296 - 2147483648) mod 4294967296)) with
                   | Some Gt => fp32_of_bits (((a + 2147483648) mod 4294967296 - 2147483648) mod 4294967296)
                   | _ => fp32_of_bits (((b + 2147483648) mod 4294967296 - 2147483648) mod 4294967296) end)
    + 2147483648) mod 4294967296 - 2147483648) mod 4294967296
  = match Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b) with Some Gt => a | _ => b end.
Proof.
  intros a b Ha Hb. unfold fp32_compare. rewrite (mm_wrap_id a Ha), (mm_wrap_id b Hb).
  destruct (Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b)) as [[]|]; rewrite mm_bof by assumption; apply mm_wrap_id; assumption.
Qed.

Lemma mm_w07_min : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 ->
  ((bits_of_fp32 (match fp32_compare (fp32_of_bits (((a + 2147483648) mod 4294967296 - 2147483648) mod 4294967296))
                                     (fp32_of_bits (((b + 2147483648) mod 4294967296 - 2147483648) mod 4294967296)) with
                   | Some Lt => fp32_of_bits (((a + 2147483648) mod 4294967296 - 2147483648) mod 4294967296)
                   | _ => fp32_of_bits (((b + 2147483648) mod 4294967296 - 2147483648) mod 4294967296) end)
    + 2147483648) mod 4294967296 - 2147483648) mod 4294967296
  = match Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b) with Some Lt => a | _ => b end.
Proof.
  intros a b Ha Hb. unfold fp32_compare. rewrite (mm_wrap_id a Ha), (mm_wrap_id b Hb).
  destruct (Binary.Bcompare 24 128 (fp32_of_bits a) (fp32_of_bits b)) as [[]|]; rewrite mm_bof by assumption; apply mm_wrap_id; assumption.
Qed.

Lemma xc_W07_mm256_min_ps : forall (X0 : list Z) (X1 : list Z), Zlength X0 = 8 -> X86Lib.Xtac.lanes_ok X0 -> Zlength X1 = 8 -> X86Lib.Xtac.lanes_ok X1 -> X86Contracts.X86Lists.x86_min_ps_list X0 X1 = X86Lib.X86Lib.x86_mm256_min_ps X0 X1.
Proof. intros; xdestr; cbv beta delta [X86Contracts.X86Lists.x86_min_ps_list X86Contracts.X86Lists.amap2 X86Contracts.X86Lanes.x86_min_ps X86Contracts.X86Lists.agen X86Contracts.X86Lists.xs X86Contracts.X86Lists.xu X86Contracts.X86Lanes.x86_f_of_lane X86Contracts.X86Lanes.x86_lane_of_f PreluSpec.PreluCore.x86_min PreluSpec.PreluCore.wrap32 X86Lib.X86Lib.x86_mm256_min_ps X86Lib.X86Base.l_min_ps X86Lib.X86Base.lw2 X86Lib.X86Base.of32 X86Lib.X86Base.agen]; xcomp;
  repeat (apply cons_eq_intro; [ apply mm_w07_min; assumption | ]); reflexivity.
Qed.
