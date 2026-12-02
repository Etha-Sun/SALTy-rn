#!/usr/bin/env python3
"""Generate checked candidate scripts against actual QCP fields, never admits.
A candidate failing Coq stays failed. Full VC_Correct cannot be assembled until
all interface fields pass and their Print Assumptions are accepted.
"""
import pathlib,re,json
P=pathlib.Path(__file__).resolve().parents[1]
for isa,ns,fn in [('neon','DwconvNeon','test_neon'),('rvv128','DwconvRvv128','test_rvv'),('rvv256','DwconvRvv256','test_rvv'),('rvv512','DwconvRvv512','test_rvv')]:
 run=P.parent/'runs'/('c018-final-qcp-'+isa)/'generated';goal=(run/'kernel_goal.v').read_text();auto=(run/'kernel_proof_auto.v').read_text();head=auto[:auto.index('Lemma ')]+'From Dwconv Require Import SourceWindowTactics SourceAddresses KernelTactics NeonKernelTactics NeonTailTactics KernelAddresses RvvStoreBridge RvvKernelTactics RvvFinishTactics RvvMemoryTactics.\n'
 dest=P/'proof/profiles'/isa/'vcs';dest.mkdir(exist_ok=True)
 names=re.findall(r'^Axiom proof_of_(\w+) :',goal,re.M)
 data=[]
 reg=('try unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t in *; ' if isa=='neon' else 'try unfold UndefStructPredvfloat32m4_t in *; ')
 common='source_prepare; '+reg+'source_prepare; rewrite ?FloatArray.undef_full_empty in *; '+'first [solve [source_return;source_borrow;source_frame_fast] | solve [source_borrow;source_frame_fast] | solve [source_return;source_frame_fast] | solve [source_frame_fast] | entailer!]; try (unfold INT_MAX,INT_MIN;lia); try lia'
 for i,name in enumerate(names):
  if name=='test_neon_entail_wit_1':
   tactic='left; source_prepare; Exists O; rewrite dw_table_zero,dw_offset_zero,dw_output_zero,dw_A_progress_initial; pose proof (dw_valid_first_pointer F P W D 0 PreH16 ltac:(lia)) as H0; pose proof (dw_valid_first_pointer F P W D 1 PreH16 ltac:(lia)) as H1; pose proof (dw_valid_first_pointer F P W D 2 PreH16 ltac:(lia)) as H2; cbn in H0,H1,H2; rewrite ?Z.add_0_r in H0; pose proof (dw_result_related_refl W D O); source_frame'
  elif name.startswith('test_neon_entail_wit_2_'):
   tactic='right;source_prepare;rewrite ?dw_unsigned64 in *;rewrite dw_table_next by lia;repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;repeat first[assumption|split|reflexivity];rewrite ?Z.mul_0_r,?Z.add_0_r;first[solve[lia]|solve[apply dw_input_row_offset0;try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[apply(dw_input_row_offset P D (dw_width D-output_width) 1);try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[apply(dw_input_row_offset P D (dw_width D-output_width) 2);try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[symmetry;pose proof(dw_input_row_zero P D (dw_width D-output_width) 0) as Hz;rewrite Z.mul_0_r,Z.add_0_r in Hz;apply Hz;try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[symmetry;apply(dw_input_row_zero P D (dw_width D-output_width) 1);try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]|solve[symmetry;apply(dw_input_row_zero P D (dw_width D-output_width) 2);try change(8*1)with 8 in *;try change(8*2)with 16 in *;try change(2*8)with 16 in *;congruence]]|entailer!]'
  elif name=='test_neon_entail_wit_4':
   tactic='right;source_prepare;replace(dw_channels D-(c-4))with((dw_channels D-c)+4)in * by lia;neon_block_fact R R_2 R_3 R_4;assert(Hrem:Z.rem((dw_channels D-c)+4)4=0)by(apply dw_rem4_succ;assumption);repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;kernel_pure F P W D|entailer!]'
  elif name.startswith('test_neon_entail_wit_11_'):
   n=int(name.rsplit('_',1)[1]);count={1:3,2:1,3:2,4:0}[n]
   tactic='right;source_prepare;'
   if count:
    tactic+='neon_addresses D (dw_channels D-'+str(count)+');assert(Hmod:(dw_channels D-'+str(count)+') mod 4=0)by(apply dw_rem4_to_mod;assumption);'
    tactic+=('rewrite nb_tail_store3;' if count==3 else 'rewrite nb_tail_store'+str(count)+';')
   tactic+='repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;'
   tactic+=('neon_tail_pure R R_2 R_3 R_4 '+str(count)+' D (dw_width D-output_width)' if count else 'neon_tail_pure (@nil Z) (@nil Z) (@nil Z) (@nil Z) 0 D (dw_width D-output_width)')
   tactic+='|entailer!]'
  elif name=='test_neon_entail_wit_5':
   tactic='source_prepare;assert(Hmod:(dw_channels D-c) mod 4=0)by(apply dw_rem4_to_mod;assumption);assert(Hpad:dw_padding(dw_channels D)=dw_channels D-c+4)by(apply dw_padding_tail;[lia|assumption]);assert(Hcases:c=1 \\/ c=2 \\/ c=3)by lia;destruct Hcases as[Hcase|[Hcase|Hcase]];subst c;[Left;Left;Exists ST_2|Left;Right;Exists ST_2|Right;Exists ST_2];kernel_frame F P W D'
  elif name=='test_neon_entail_wit_10':
   tactic='right;source_prepare;assert(Hv:dw_valid F P W D)by assumption;pose proof(dw_valid_pointer F P W D (dw_width D-output_width) 0 Hv ltac:(lia) ltac:(lia))as[Hp0 Hn0];pose proof(dw_valid_pointer F P W D (dw_width D-output_width) 1 Hv ltac:(lia) ltac:(lia))as[Hp1 Hn1];pose proof(dw_valid_pointer F P W D (dw_width D-output_width) 2 Hv ltac:(lia) ltac:(lia))as[Hp2 Hn2];rewrite Z.mul_0_r,Z.add_0_r in Hp0,Hn0;repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;repeat split;assumption|entailer!]'
  elif name in ['test_neon_partial_solve_wit_94','test_neon_partial_solve_wit_97','test_neon_partial_solve_wit_98']:
   tactic='intros _; unfold '+name+'_aux; source_prepare; source_borrow; source_frame_fast'
  elif name in ['test_neon_partial_solve_wit_95','test_neon_partial_solve_wit_96']:
   tactic='source_prepare; rewrite FloatArray.undef_full_empty; source_return; source_frame_fast'
  elif name in ['test_rvv_partial_solve_wit_'+str(n)for n in [23,25,26,28,29,33,45]]:
   tactic='intros _;unfold '+name+'_aux;source_prepare;try unfold UndefStructPredvfloat32m4_t in *;source_prepare;rvv_memory_frame F P W D'
  elif name=='test_rvv_entail_wit_9':
   tactic='right;source_prepare;rvv_weight_addresses D (dw_channels D-c_rem) (vsl_app vf c_rem);replace((dw_channels D-c_rem)*4)with(4*(dw_channels D-c_rem))in * by ring;repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;rvv_chunk_pure F P W D|entailer!]'
  elif name=='test_rvv_entail_wit_8_1':
   tactic='right;source_prepare;Exists T6_2 T5_2 T4_2 T3_2 T2_2 T1_2 T0_2;entailer!'
  elif name=='test_rvv_entail_wit_8_2':
   tactic='right;source_prepare;Exists T_3 T_2 T T3_2 T2_2 T1_2 T0_2;unfold dw_vload in *;rewrite dw_B_inner_initial;entailer!'
  elif name.startswith('test_rvv_entail_wit_3_'):
   tactic='left;source_prepare;pose proof(dw_padding_bounds(dw_channels D));try source_return;rvv_bounds W;Exists ST_2 T_4 T_3 T_2 T;change(dw_input D)with(dw_table D 0)in *;change(dw_offset D)with(dw_offset_at D 0)in *;change(dw_out D)with(dw_output_at D 0)in *;rvv_rewrite_rows P D 0;rewrite ?dw_word64_add_l,?dw_word64_add_r;replace((dw_channels D-c_rem)*4)with(4*(dw_channels D-c_rem))in * by ring;rewrite (dw_output_chunk_address F P W D 0 (dw_channels D-c_rem)) by (try assumption;lia);kernel_weights D (dw_channels D-c_rem) (vsl_app vf c_rem);unfold dw_vload in *;repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;kernel_pure F P W D|try source_return;rvv_normal_frame]'
  elif name.startswith('test_rvv_entail_wit_6_'):
   tactic='right;source_prepare;pose proof(dw_padding_bounds(dw_channels D));Exists T6_2 T5_2 T4_2 T3_2 T2_2 T1_2 T0_2;rvv_rewrite_rows P D (ow+1);repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;kernel_pure F P W D|entailer!]'
  elif name=='test_rvv_entail_wit_7':
   tactic='left;source_prepare;rvv_bounds W;Exists (dw_write_span ST_2 (dw_output_at D ow+4*(dw_channels D-c_rem)) (rv_vse_f32_list (vsl_app vf c_rem) (rb_loaded F P D (dw_channels D-c_rem) (vsl_app vf c_rem) ow (dw_get F &((params_pre) # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) (dw_get F &((params_pre) # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) T0_2 T1_2 T2_2 T3_2 T4_2 T5_2 T6_2 T T_3 T_5 T_7 T_8))) T_6 T_4 T_2 T3_2 T2_2 T1_2 T0_2;rewrite ?dw_unsigned64;replace(dw_channels D*4)with(4*dw_channels D)in * by ring;rewrite (dw_output_chunk_next F P W D ow (dw_channels D-c_rem)) by (try assumption;lia);unfold dw_vload in *;rvv_weight_addresses D (dw_channels D-c_rem) (vsl_app vf c_rem);repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;rvv_loop_pure F P W D|unfold rb_loaded,rb_vector,dw_vload;rvv_weight_addresses D (dw_channels D-c_rem) (vsl_app vf c_rem);replace((dw_channels D-c_rem)*4)with(4*(dw_channels D-c_rem))in * by ring;rvv_normal_frame]'
  elif name=='test_rvv_entail_wit_5':
   tactic='right;source_prepare;Exists T6_2 T5_2 T4_2 T3_2 T2_2 T1_2 T0_2;rewrite ?dw_unsigned64 in *;rewrite dw_table_next by lia;rewrite dw_offset_next by lia;kernel_pointer_facts F P W D (ow+1);repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[unfold derivable1,andp,coq_prop,truep;intros;kernel_pure F P W D|entailer!]'
  elif name=='test_rvv_entail_wit_4':
   tactic='right;source_prepare;Exists T_3 T_2 T T3_2 T2_2 T1_2 T0_2;unfold dw_vload in *;rewrite dw_B_inner_initial;entailer!'
  elif name=='test_rvv_entail_wit_1':
   tactic='right; source_prepare; rewrite dw_B_progress_initial; assert(Hv:dw_valid F P W D) by assumption; pose proof (dw_valid_first_pointer F P W D 0 Hv ltac:(lia)) as H0; pose proof (dw_valid_first_pointer F P W D 1 Hv ltac:(lia)) as H1; pose proof (dw_valid_first_pointer F P W D 2 Hv ltac:(lia)) as H2; cbn in H0,H1,H2; rewrite ?Z.add_0_r in H0; pose proof (dw_result_related_refl W D O); assert(Hcursor:dw_B_cursor vf (dw_channels D) 0) by constructor; entailer!'
  elif name=='test_rvv_entail_wit_2':
   tactic='right; source_prepare; pose proof(dw_padding_bounds(dw_channels D)); entailer!; source_window F P W D'
  elif name=='test_neon_entail_wit_3':
   tactic='right; source_prepare; pose proof(dw_padding_bounds(dw_channels D)); entailer!; source_window F P W D'
  elif name.startswith('test_rvv_partial_solve_wit_10') and not name.endswith('_pure'):
   tactic='source_prepare; source_return; source_borrow; source_frame'
  elif name.startswith('test_neon_return'):
   tactic='right; intros; subst; rewrite Z.sub_0_r in *; unfold dw_A_progress, dw_A_channels in *; cbn [Z.to_nat seq fold_left] in *; unfold dw_A_result; entailer!'
  elif name.startswith('test_rvv_return'):
   tactic='right; intros; assert (c_rem=0) by lia; subst; rewrite ?Z.sub_0_r in *; rewrite dw_B_progress_complete in *; entailer!'
  elif re.search(r'^Definition '+re.escape(name)+r'_aux\b',goal,re.M):
   tactic='intros _; unfold '+name+'_aux; '+common
  else:
   tactic='first [ solve [ left; '+common+' ] | solve [ right; '+common+' ] | solve [ '+common+' ] ]'
  text=head+'Lemma proof_of_'+name+' : '+name+'.\nProof. timeout 90 (unfold '+name+'; '+tactic+'). Qed.\nPrint Assumptions proof_of_'+name+'.\n'
  file='V'+str(i).zfill(3)+'.v';(dest/file).write_text(text);data.append(dict(name=name,file=file))
 (dest/'fields.json').write_text(json.dumps(data,indent=2)+'\n')
 print(isa,len(names))
