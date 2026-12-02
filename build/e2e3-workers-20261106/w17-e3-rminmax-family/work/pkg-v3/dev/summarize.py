import json, sys
W = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w17-e3-rminmax-family/work/pkg-v3'
for key in ['s8-rmin', 's8-rminmax', 'u8-rmin', 'u8-rmax', 'u8-rminmax']:
    run = '%s/scratch/run/%s-%s' % (W, key, sys.argv[1])
    try:
        s = json.load(open(run + '/status.json'))
    except Exception as e:
        print(key, 'no status', e)
        continue
    wall = max(r['seconds'] for r in s['records'])
    cex = s.get('original_counterexample', {}).get('per_vlen', {})
    cx = {v: (e['orig ta_all_1s=true']['A_vs_B_differences'], e['orig ta_all_1s=false']['A_vs_B_differences'],
              e['tu ta_all_1s=true']['A_vs_B_differences'], e['tu ta_all_1s=false']['A_vs_B_differences']) for v, e in cex.items()}
    a = s.get('assumptions', {})
    print(key, 'passed=%s' % s['passed'], 'gates=%d' % sum(s['gates'].values()), 'modules=%s' % s.get('freshly_compiled_local_modules'),
          'obligations=%s' % a.get('obligations'), 'longest-step=%.0fs' % wall, 'cex(orig_ta1, orig_ta0, tu_ta1, tu_ta0)=%s' % cx)
    print('   axioms:', sorted(a.get('axioms_used', {})), 'witness:', s.get('witness_axioms'))
    print('   run:', run)
