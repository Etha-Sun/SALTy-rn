#!/usr/bin/env python3
"""Replay every generated original-RVV body VC with bounded, checked Coq proofs.
Any missing/failed VC returns 3. This runner alone does not establish NEON closure.
"""
import argparse,concurrent.futures,hashlib,json,pathlib,re,shutil,subprocess,sys,time
P=pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0,str(P/'proof/lib'));from numeric_vc import numerical_proof
from register_vc import register_normalizations
from deterministic_vc import choose_tactic,check_recipe,old_prop
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True);ap.add_argument('--model-dir',type=pathlib.Path,required=True);ap.add_argument('--array-dir',type=pathlib.Path,required=True);ap.add_argument('--generation-dir',type=pathlib.Path,required=True);ap.add_argument('--vlen',type=int,choices=[128,256,512]);ap.add_argument('--prepared-goals',type=pathlib.Path);ap.add_argument('--select-regex');ap.add_argument('--field-timeout',type=int,default=1800);a=ap.parse_args();assert a.jobs==32 and 0<a.field_timeout<=1800
 rd=a.run_dir.resolve();rd.mkdir(parents=True);md=a.model_dir.resolve();ar=a.array_dir.resolve();gen=a.generation_dir.resolve();assert json.loads((md/'status.json').read_text())['passed'];assert json.loads((ar/'status.json').read_text())['passed'];gs=json.loads((gen/'status.json').read_text());assert gs['passed']
 for f,h in gs.get('pins',{}).items():assert hashlib.sha256((P/f).read_bytes()).hexdigest()==h,f
 for f in (P/'proof/coq').glob('*.v'):
  if (md/f.name).exists():assert f.read_bytes()==(md/f.name).read_bytes(),f
 root=pathlib.Path(json.loads((P/'ledger.json').read_text())['tools']['repo_root']);flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 base=['prlimit','--as=34359738368','--',str(root/'.local/qcp/env-exec.sh')]+flags+['-Q',str(md),'','-Q',str(ar),'Qd8ArrayMatch']
 allowed={x.split('#')[0].strip() for x in (root/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()};aliases={x.split('.')[-1]:x for x in allowed if x.startswith('CNotation.')};aliases['eval_addr']='SeparationLogic.Snaive_C_Rules64.eval_addr'
 automation=(P/'proof/lib/rvv_tactics.v').read_text();(rd/'automation.snapshot.v').write_text(automation)
 st=dict(pins={'runner':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'automation':hashlib.sha256(automation.encode()).hexdigest(),'register_factory':hashlib.sha256((P/'proof/lib/register_vc.py').read_bytes()).hexdigest(),'numeric_factory':hashlib.sha256((P/'proof/lib/numeric_vc.py').read_bytes()).hexdigest(),'models':hashlib.sha256((md/'status.json').read_bytes()).hexdigest(),'arrays':hashlib.sha256((ar/'status.json').read_bytes()).hexdigest(),'generation':hashlib.sha256((gen/'status.json').read_bytes()).hexdigest(),'branch_manifest':hashlib.sha256((P/'proof/branches.json').read_bytes()).hexdigest(),'branch_factory':hashlib.sha256((P/'proof/lib/deterministic_vc.py').read_bytes()).hexdigest()},argv=[sys.executable]+sys.argv,jobs=32,scope='original RVV C-body VCs only; NEON/caller/final gate still separate',passed=False,commands=[],vlen={})
 def run(cmd,cwd,tag,limit):
  start=time.monotonic()
  try:r=subprocess.run(cmd,cwd=cwd,capture_output=True,timeout=limit);rc=r.returncode;out=r.stdout+r.stderr
  except subprocess.TimeoutExpired as e:rc=124;out=(e.stdout or b'')+(e.stderr or b'')+b'\nTIMEOUT\n'
  (cwd/(tag+'.log')).write_bytes(out);return dict(argv=cmd,cwd=str(cwd),rc=rc,elapsed=time.monotonic()-start)
 try:
  tasks=[]
  for v in ([a.vlen] if a.vlen else [128,256,512]):
   d=rd/str(v);shutil.copytree(gen/str(v)/'out',d);cmd=base+['-Q',str(d),'Qd8Rvv%d'%v]
   if a.prepared_goals:
    old=a.prepared_goals.resolve()/str(v)
    for f in ['Model.v','unit_goal.v']:assert (old/f).read_bytes()==(d/f).read_bytes(),f
    shutil.copy2(old/'Model.vo',d/'Model.vo')
    op=json.loads((a.prepared_goals.resolve()/'status.json').read_text()).get('pins',{})
    if op.get('arrays')==st['pins']['arrays'] and op.get('models')==st['pins']['models']:
     shutil.copy2(old/'unit_goal.vo',d/'unit_goal.vo')
    else:
     row=run(cmd+['unit_goal.v'],d,'compile-unit_goal.v',a.field_timeout);st['commands'].append(row);assert row['rc']==0,(v,'unit_goal.v')
    st.setdefault('prepared_goals',{})[str(v)]=dict(path=str(old),goal_sha256=hashlib.sha256((d/'unit_goal.v').read_bytes()).hexdigest())
   else:
    for f in ['Model.v','unit_goal.v']:
     row=run(cmd+[f],d,'compile-'+f,a.field_timeout);st['commands'].append(row);assert row['rc']==0,(v,f)
   goal=(d/'unit_goal.v').read_text();fields=re.findall(r'^Axiom (proof_of_\w+) : (\w+)\.',goal,re.M);assert len(fields)>0
   auto=(d/'unit_proof_auto.v').read_text();head=auto[:auto.index('Lemma ')]+'\nRequire Import KernelVectors KernelMemory KernelInput KernelInit KernelUpdate KernelControl ClampBridge PipelineBridge NoNanTrace ClampExamples.\n'+automation+'\nLtac word_normalize ::= word_normalize_linear.\n'
   st['vlen'][str(v)]=dict(required=len(fields),closed=[],pending=[n for n,_ in fields])
   for name,prop in fields:
    if a.select_regex and not re.search(a.select_regex,name):continue
    unfold=prop+(', '+prop+'_aux' if 'Definition '+prop+'_aux :=' in goal else '')
    undefs=','.join(sorted(set(re.findall(r'\bUndefStructPred\w+\b',goal))))
    structs='' # Only changing register atoms are unfolded by register_vc.
    common_intro='intro Hpartial;clear Hpartial;' if 'Definition '+prop+'_aux :=' in goal else ''
    common=common_intro+'pre_process_default;subst;capacity_pre_facts;unfold domain,capacity,tile_progress_ok,pointer_state_ok in *;'+structs+'repeat rewrite Z.rem_mod_nonneg in * by lia;try(tile_count_facts N nc);try(tile_layout_facts N nc S);try(output_address_facts N nc S cb);try(depth_layout_facts K d);word_normalize;try(depth_layout_facts K d);try assert(d=rounded_depth K) by lia;try subst d;try(prop_apply(CharArray.full_Zlength ab (a_extent K) A);Intros);word_normalize;abstract_array_values;normalize_register_addresses;entailer_with ltac:(first [reflexivity|assumption|lia|nia]);try lia;try tauto;try solve [apply min_vf_ok;lia];try normalize_rvv_numeric;try apply UIntArray.full_to_undef_full;try apply UCharArray.full_to_undef_full;try apply UShortArray.full_to_undef_full;try apply FloatArray.full_to_undef_full'
    fast_intro='intro Hpartial;clear Hpartial;intros;' if 'Definition '+prop+'_aux :=' in goal else 'try left;intros;'
    fast=fast_intro+structs+'abstract_array_values;normalize_register_addresses;entailer_with ltac:(first [reflexivity|assumption|lia]);try apply UIntArray.full_to_undef_full;try apply UCharArray.full_to_undef_full;try apply UShortArray.full_to_undef_full;try apply FloatArray.full_to_undef_full;try lia;try solve [apply min_vf_ok;lia]'
    recipe_prop=old_prop(prop)
    tac='@deterministic_branch@'
    if re.fullmatch(r'test_rvv_partial_solve_wit_(24|25|117)(_pure)?',recipe_prop):
     tac=('intro Hpartial;clear Hpartial;' if 'Definition '+prop+'_aux :=' in goal else '')+'try right;intros;subst;capacity_pre_facts;unfold domain,capacity in *;repeat rewrite sizeof_uchar in *;repeat rewrite sizeof_char in *;repeat rewrite Z.rem_mod_nonneg in * by lia;assert(HDelta:unsigned_last_nbits (d+2) 64=d+2) by (apply u64_small;lia);rewrite HDelta in *;pose proof(rounded_depth_positive K ltac:(lia)) as HDepth;pose proof(prefetch_read_bound (rounded_depth K) d HDepth ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HRead;pose proof(cursor_within_weights (rounded_depth K) d HDepth ltac:(lia)) as HCursor;'+structs+'abstract_array_values;normalize_register_addresses;entailer_with ltac:(first [reflexivity|assumption|lia]);try apply UCharArray.full_to_undef_full;try apply UIntArray.full_to_undef_full'
    if re.fullmatch(r'test_rvv_partial_solve_wit_(92|94|95|97)(_pure)?',recipe_prop):
     tac=('intro Hpartial;clear Hpartial;' if 'Definition '+prop+'_aux :=' in goal else '')+'try right;intros;'+structs+'abstract_array_values;normalize_register_addresses;subst;capacity_pre_facts;unfold domain,capacity,tile_progress_ok,pointer_state_ok in *;repeat rewrite sizeof_uchar in *;repeat rewrite sizeof_float in *;repeat rewrite Z.rem_mod_nonneg in * by lia;try(tile_count_facts N nc);try(tile_layout_facts N nc S);try(output_address_facts N nc S cb);fold (cell_stride S) in *;repeat match goal with H:tile_done ?NN ?NC*?SS=4*(tile_done ?NN ?NC*cell_stride ?SS) |- _=>progress rewrite H in * end;rewrite (Z.min_l 16 nc ltac:(lia)) in *;repeat match goal with H:unsigned_last_nbits (unsigned_last_nbits _ 64+?SS) 64=_ |- _=>progress rewrite H end;'+structs+'abstract_array_values;normalize_register_addresses;entailer_with ltac:(first [reflexivity|assumption|lia]);try apply FloatArray.full_to_undef_full;try apply UIntArray.full_to_undef_full'
    if re.fullmatch(r'test_rvv_partial_solve_wit_(98|99|152|154)',recipe_prop):
     tac=common_intro+'intros;abstract_array_values;normalize_register_addresses;subst;capacity_pre_facts;unfold domain,capacity,tile_progress_ok,pointer_state_ok in *;repeat rewrite sizeof_uchar in *;repeat rewrite sizeof_float in *;repeat rewrite Z.rem_mod_nonneg in * by lia;try(tile_count_facts N nc);try(tile_layout_facts N nc S);try(output_address_facts N nc S cb);word_normalize;fold (cell_stride S) in *;repeat match goal with H:tile_done ?NN ?NC*?SS=4*(tile_done ?NN ?NC*cell_stride ?SS) |- _=>progress rewrite H in * end;abstract_array_values;normalize_register_addresses;entailer_with ltac:(first[reflexivity|assumption|lia]);try apply FloatArray.full_to_undef_full;try apply UIntArray.full_to_undef_full'
    if re.fullmatch(r'test_rvv_partial_solve_wit_(92|94|95|97)_pure',recipe_prop):
     tac='right;intros;subst;capacity_pre_facts;unfold domain,capacity,tile_progress_ok,pointer_state_ok in *;repeat rewrite Z.rem_mod_nonneg in * by lia;tile_count_facts N nc;tile_layout_facts N nc S;output_address_facts N nc S cb;fold (cell_stride S) in *;try match goal with H:tile_done ?NN ?NC*?SS=4*(tile_done ?NN ?NC*cell_stride ?SS) |- _=>rewrite H in * end;rewrite (Z.min_l 16 nc ltac:(lia)) in *;try match goal with H:unsigned_last_nbits (unsigned_last_nbits _ 64+?SS) 64=_ |- _=>rewrite H end;entailer_with ltac:(first [reflexivity|assumption|lia])'
    if recipe_prop=='test_rvv_entail_wit_1':
     tac='left;intros;subst.\n prop_apply(store_uint64_range (&("cn_stride")) cn_stride_pre);Intros.\n try match goal with HB:0<=cn_stride_pre<=_ |- _ =>change (0<=cn_stride_pre<=18446744073709551615) in HB end.\n capacity_pre_facts;word_normalize.\n Exists 0.\n replace (tile_done nc_pre nc_pre) with 0 by (unfold tile_done;rewrite Z.sub_diag;reflexivity).\n unfold tile_progress_ok,pointer_state_ok.\n sep_apply(output_ref_start c_pre (output_extent nc_pre cn_stride_pre) nc_pre cn_stride_pre (reference_values kc_pre nc_pre zp A Ps inv lo hi) O0).\n unfold panel_bytes in *;word_normalize.\n entailer_with ltac:(first [reflexivity|assumption|lia]);try lia;try tauto;\n try(right;rewrite Z.sub_diag;reflexivity);try(rewrite Z.sub_diag;reflexivity)'
    if recipe_prop=='test_rvv_entail_wit_2':
     tac='right;intros;subst;capacity_pre_facts;unfold domain,capacity,tile_progress_ok,pointer_state_ok in *;word_normalize;repeat match goal with |-context[sublist ?ix ?nn ?L]=>let E:=fresh in assert(E:ix=0) by ring;progress rewrite E end;Exists T_6 T_4 T_5 T_2;repeat match goal with |-context[rv_vmul_vx_i32_list ?vl (app (rv_vle_s32_list ?vl (sublist 0 16 (sums ?p))) ?Tail) ?zp] => rewrite(initial_acc_slice vl p zp A Tail ltac:(lia)) end;repeat rewrite initial_weights by lia;repeat rewrite cursor_entry by lia;entailer!;try lia;try tauto;try(rewrite cursor_entry by (apply rounded_depth_positive;lia);ring)'
    if recipe_prop in ['test_rvv_entail_wit_6_1','test_rvv_entail_wit_6_2']:
     tac='right;intros;subst;capacity_pre_facts;unfold domain,capacity,tile_progress_ok,pointer_state_ok in *;word_normalize;unfold min_vf in *;pose proof(Z.le_min_l 16 nc);pose proof(Z.le_min_r 16 nc);assert(0<=Z.min 16 nc) by (apply Z.min_glb;lia);repeat match goal with |-context[sublist ?ix ?nn ?L]=>let E:=fresh in assert(E:ix=0) by ring;progress rewrite E end;Exists T_3 T_2;repeat match goal with |-context[rv_vmul_vx_i32_list ?vl (app (rv_vle_s32_list ?vl (sublist 0 16 (sums ?p))) ?Tail) ?zp]=>rewrite(initial_acc_slice vl p zp A Tail ltac:(lia)) end;repeat rewrite initial_weights by lia;entailer!;try lia;try tauto;try(rewrite cursor_entry by (apply rounded_depth_positive;lia);ring)'
    if recipe_prop in ['test_rvv_entail_wit_3_1','test_rvv_entail_wit_3_2','test_rvv_entail_wit_7_1','test_rvv_entail_wit_7_2']:
     ws={'test_rvv_entail_wit_3_1':'T_6 T_14 T_5 T_13','test_rvv_entail_wit_3_2':'TW1_2 T_12 TW0_2 T_11','test_rvv_entail_wit_7_1':'T_3 T_7','test_rvv_entail_wit_7_2':'TW0_2 T_6'}[recipe_prop]
     tac='right;intros;subst;capacity_pre_facts;unfold domain,capacity,tile_progress_ok,pointer_state_ok in *;word_normalize;assert(StepBound:d+2<=rounded_depth K) by (pose proof(Z.div_mod d 2 ltac:(lia));pose proof(Z.div_mod (rounded_depth K) 2 ltac:(lia));lia);unfold min_vf in *;pose proof(Z.le_min_l 16 nc);pose proof(Z.le_min_r 16 nc);assert(0<=Z.min 16 nc) by (apply Z.min_glb;lia);pose proof(prefetch_step (rounded_depth K) d ltac:(apply rounded_depth_positive;lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [LP [PN PL]];Exists '+ws+';repeat rewrite acc_pair_vectors by lia;repeat match goal with |-context[sublist ?ix ?nn ?L]=>let E:=fresh in assert(E:ix=weight_cursor (rounded_depth K) d) by ring;progress rewrite E end;repeat rewrite prefetched_weights by lia;repeat rewrite retained_weights by lia;try(destruct(PN ltac:(lia)) as [? ?]);try(destruct(PL ltac:(lia)) as [? ?]);entailer!;try lia;try tauto;word_normalize;try lia;try(rewrite Z.add_mod by lia;replace (d mod 2) with 0 by lia;reflexivity)'
    if recipe_prop=='test_rvv_entail_wit_4':
     tac='right;intros;subst;capacity_pre_facts.\n unfold domain,capacity,tile_progress_ok in *.\n repeat rewrite sizeof_uchar in *.\n repeat rewrite Z.rem_mod_nonneg in * by lia.\n assert(HE16:(N-nc) mod 16=0) by (intuition lia).\n destruct(active_tile_bounds N nc ltac:(lia) HE16) as [HT HD].\n pose proof(shifted_progress N nc 2 HE16) as HEnew.\n assert(HE32:(N-(nc-32)) mod 32=0).\n { replace (N-(nc-32)) with (N-nc+1*32) by ring;rewrite Z.mod_add by lia;assumption. }\n replace (nc-32) with (nc-16*2) by ring.\n rewrite tile_done_step.\n destruct(Z.eq_dec (nc-32) 0) as [Hz|Hz].\n - unfold pointer_state_ok;entailer_with ltac:(first [reflexivity|assumption|lia]);try lia;try tauto;try ring.\n - assert(HL:output_layout N S) by tauto.\n   destruct(active_tile_bounds N (nc-32) ltac:(lia) HEnew) as [HNtile HNgeom].\n   replace (nc-32) with (nc-16*2) in HNtile by ring;rewrite tile_done_step in HNtile.\n   pose proof(output_pointer_advance N S cb (tile_done N nc+1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HL ltac:(lia) ltac:(lia)) as Haddr.\n   pose proof(large_layout_stride N S ltac:(lia) HL) as HS.\n   unfold pointer_state_ok;entailer_with ltac:(first [reflexivity|assumption|lia]);try lia;try tauto;try nia'
    if recipe_prop=='test_rvv_entail_wit_8':
     tac='right;intros;subst;capacity_pre_facts.\n unfold domain,capacity,tile_progress_ok,min_vf in *.\n repeat rewrite sizeof_uchar in *.\n repeat rewrite Z.rem_mod_nonneg in * by lia.\n assert(HE16:(N-nc) mod 16=0) by (intuition lia).\n destruct(active_tile_bounds N nc ltac:(lia) HE16) as [HT HD].\n rewrite (cleanup_next_tile N nc ltac:(lia) HE16).\n destruct(Z_le_gt_dec nc 16) as [Hsmall|Hlarge].\n - rewrite Z.min_r in * by lia.\n   unfold pointer_state_ok;entailer_with ltac:(first [reflexivity|assumption|lia]);try lia;try tauto;try ring.\n - rewrite Z.min_l in * by lia.\n   assert(HL:output_layout N S) by tauto.\n   pose proof(shifted_progress N nc 1 HE16) as HEnew.\n   destruct(active_tile_bounds N (nc-16) ltac:(lia) HEnew) as [HNtile HNgeom].\n   replace (nc-16) with (nc-16*1) in HNtile by ring;rewrite tile_done_step in HNtile.\n   pose proof(output_pointer_advance N S cb (tile_done N nc) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HL ltac:(lia) ltac:(lia)) as Haddr.\n   pose proof(large_layout_stride N S ltac:(lia) HL) as HS.\n   unfold pointer_state_ok;entailer_with ltac:(first [reflexivity|assumption|lia]);try lia;try tauto;try nia'
    if '_return_' in recipe_prop:
     tac='try left;pre_process_default;subst;try assert(nc=0) by lia;try subst nc;repeat rewrite tile_done_finished in *;unfold written_prefix,reference_output in *;entailer!;try lia'
    if '_which_implies_' in recipe_prop:
     i=int(recipe_prop.rsplit('_',1)[1]);tac='left;intros;'
     if i==1:tac+='assert (H:vsl_ok %d (min_vf %d)) by (apply min_vf_ok;lia);entailer!'%(v//8,v//8)
     elif i in [2,13]:tac+='replace (t+0) with t by lia;rewrite (open_two K Wbase Ps t) by lia;entailer!'
     elif i in [14,21]:tac+='replace (t+0) with t by lia;rewrite (open_panel K Wbase Ps t) by lia;entailer!'
     elif i in [3,4,11,12,15,20]:tac+='unfold block;entailer!'
     elif i in [5,16]:tac+='subst;rewrite sizeof_char in *;repeat rewrite Z.mul_0_l in *;repeat rewrite Z.mul_1_l in *;repeat rewrite Z.add_0_r in *;sep_apply(open_input_pair ab (a_extent K) d A);try lia;csimpl;entailer!'
     elif i in [6,17]:tac+='subst;rewrite sizeof_char in *;repeat rewrite Z.mul_0_l in *;repeat rewrite Z.mul_1_l in *;repeat rewrite Z.add_0_r in *;sep_apply(close_input_pair ab (a_extent K) d A);try lia;csimpl;entailer!'
     elif i in [7,9,18]:
      tile='(t+1)' if i==9 else 't'
      tac+='subst;unfold cell_stride in *;unfold output_ref;Intros Old;Exists Old;sep_apply(open_output_window cb (output_extent N S) ('+tile+'*(S/4)) vl Old);try lia;entailer!'
     elif i in [8,10,19]:
      tile='(t+1)' if i==10 else 't';old={8:'Oldvout0',10:'Oldvout1',19:'Oldvout'}[i];tail={8:'Tail0',10:'Tail1',19:'TailC'}[i]
      tac+='subst;unfold cell_stride in *;sep_apply(close_reference_window cb N S '+tile+' vl K zp A Ps inv lo hi O0 '+old+' '+tail+');try assumption;try lia;replace (t+1+1) with (t+2) by lia;entailer!'
     else:tac+='pre_process_default;subst;entailer!;try lia'
    if recipe_prop=='test_rvv_partial_solve_wit_100':tac='intro Hpartial;clear Hpartial;intros;set_String_name.\n unfold domain,capacity,tile_progress_ok in *;tile_count_facts N nc;abstract_frame_all.\n apply split_pure_and_spatial_goals.\n - (let L:=constr:((packed_frame2 K Wbase Ps t)::(block K (Wbase+(t+0)*panel_bytes K) (panel_at Ps t))::(block K (Wbase+(t+1)*panel_bytes K) (panel_at Ps (t+1)))::nil) in sep_lift_L L).\n   (sepcon_assoc_change;unfold derivable1;intros;assumption).\n - (unfold derivable1,andp,coq_prop;intros;repeat split;first[assumption|tauto|lia])'
    numeric=numerical_proof(goal,name,prop)
    if tac=='@deterministic_branch@' and not numeric:tac=choose_tactic('rvv'+str(v),name,dict(fast=fast,right_common='right;'+common,left_common='left;'+common,common=common))
    tac=tac.replace('normalize_register_addresses;',register_normalizations(goal,prop))
    body=head+(numeric if numeric else 'Lemma %s : %s.\nProof. unfold %s;%s. Qed.\n'%(name,prop,unfold,tac))+'Print Assumptions %s.\n'%name
    check_recipe('rvv'+str(v),name,goal,body)
    filename='Vc_'+prop+'.v';(d/filename).write_text(body);tasks.append((v,d,cmd,filename,name))
  def one(task):
   v,d,cmd,f,name=task;row=run(cmd+[f],d,f,a.field_timeout);ok=row['rc']==0
   if ok:
    report=(d/(f+'.log')).read_text();axs=set(re.findall(r"^([A-Za-z_][A-Za-z_0-9.']*)\s*:",report,re.M))-{'Axioms'};axs={aliases.get(x,x) for x in axs}
    ok=(report.count('Axioms:')+report.count('Closed under the global context')==1 and axs<=allowed and 'addr_of_arrow_field_inv' not in report);row['assumptions']=sorted(axs)
   return v,name,ok,row
  with concurrent.futures.ThreadPoolExecutor(max_workers=32) as ex:
   for v,name,ok,row in ex.map(one,tasks):
    st['commands'].append(row)
    if ok:st['vlen'][str(v)]['closed'].append(name);st['vlen'][str(v)]['pending'].remove(name)
    (rd/'status.tmp').write_text(json.dumps(st,indent=2)+'\n');(rd/'status.tmp').replace(rd/'status.json')
  if all(not x['pending'] for x in st['vlen'].values()):
   for v,info in st['vlen'].items():
    d=rd/v;goal=(d/'unit_goal.v').read_text();fields=re.findall(r'^Axiom (proof_of_\w+) : (\w+)\.',goal,re.M)
    imports='From Qd8Rvv%s Require Import unit_goal.\nFrom Qd8ArrayMatch Require Import repair_array_strategy_proof.\n'%v
    for _,prop in fields:imports+='From Qd8Rvv%s Require Import Vc_%s.\n'%(v,prop)
    imports+='Module Checked : VC_Correct.\n Include repair_array_strategy_proof.\n'
    for name,prop in fields:imports+=' Definition %s := Vc_%s.%s.\n'%(name,prop,name)
    imports+='End Checked.\n';(d/'BodyChecked.v').write_text(imports)
    row=run(base+['-Q',str(d),'Qd8Rvv'+v,'BodyChecked.v'],d,'BodyChecked',a.field_timeout);st['commands'].append(row);info['module_checked']=row['rc']==0
  st['passed']=not a.vlen and all(not x['pending'] and x.get('module_checked',False) for x in st['vlen'].values())
  print({v:dict(required=x['required'],closed=len(x['closed']),pending=len(x['pending'])) for v,x in st['vlen'].items()})
 finally:
  (rd/'status.tmp').write_text(json.dumps(st,indent=2)+'\n');(rd/'status.tmp').replace(rd/'status.json')
 return 0 if st['passed'] else 3
if __name__=='__main__':sys.exit(main())
