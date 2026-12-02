"""Checked stronger numerical lemma, followed by the unchanged original VC.
The extracted quantifiers and premises are preserved; no spatial premise is assumed.
"""
import re
from register_vc import register_normalizations

def numerical_proof(goal,name,prop):
    aux=prop+'_aux'
    definition=aux if 'Definition '+aux+' :=' in goal else prop
    m=re.search(r'Definition '+definition+r' :=(.*?)(?=\nDefinition |\nModule Type)',goal,re.S)
    if not m:return None
    chunk=m[1].split(') \\/')[0]
    if '|--' not in chunk:return None
    post=chunk[chunk.index('|--'):]
    eqs=[s for s in re.findall('“(.*?)”',post,re.S) if 'reference_bits' in s and ' = ' in s]
    if not eqs:return None
    assert len(eqs)==1
    start=chunk.index('forall ');quant=chunk[start:chunk.index('\n  ',start)]
    binders=re.findall(r'\(([A-Za-z_][A-Za-z_0-9]*)\s*:',quant)
    assert len(set(binders))==len(binders)
    code='Definition NumericStrong := '+quant+'\n'+eqs[0]+'.\n'
    code+='Lemma numeric_strong : NumericStrong.\nProof.\n unfold NumericStrong;intros;subst;capacity_pre_facts;\n unfold domain,capacity,tile_progress_ok,pointer_state_ok in *.\n try(body_layout_facts K N nc S d).\n try assert(d=rounded_depth K) by lia;try subst d.\n word_normalize.\n lazymatch goal with |- app ?P ?T=app ?Q ?T => apply(f_equal(fun L:list Z=>app L T)) end.\n unfold rv_vfmin_vf_list,vmap1.\n apply(proj2(list_eq_ext _ _ 0));split.\n - unfold reference_bits,rv_vle_f32_list.\n   rewrite !Zlength_vgen by lia. reflexivity.\n - intros j Hj. rewrite Zlength_vgen in Hj by lia.\n   rewrite Znth_vgen by lia.\n   rewrite reference_bits_lane by lia.\n   rewrite lane_value_bits.\n   unfold rv_vmerge_vvm_list,rv_vmfne_vv_list,rv_vfmv_v_f_list,\n    rv_vfmax_vf_list,rv_vfmin_vf_list,rv_vfmacc_vv_list,rv_vfmul_vf_list,\n    rv_vfcvt_f_x_list,rv_vsra_vx_i32_list,rv_vle_f32_list,\n    vacc_model,vmap1,vmap2,vmap3.\n   repeat first [rewrite Znth_app_vgen by lia |rewrite Znth_vgen by lia |rewrite Znth_sublist0 by lia].\n   unfold rvv_pipeline.\n   symmetry;apply c017b_clamp;try assumption;unfold domain in *;lia.\nQed.\n'
    unfold=prop+(', '+aux if definition==aux else '')
    intro='intro Hpartial;clear Hpartial; ' if definition==aux else ''
    code+='Lemma %s : %s.\nProof. unfold %s; %stry left;intros.\n'%(name,prop,unfold,intro)
    code+='pose proof(numeric_strong '+' '.join(binders)+') as NumericEquality.\n'
    code+='subst;repeat progress rewrite NumericEquality;abstract_array_values;'+register_normalizations(goal,prop)+'entailer_with ltac:(first [reflexivity|assumption|lia]);try lia. Qed.\n'
    return code
