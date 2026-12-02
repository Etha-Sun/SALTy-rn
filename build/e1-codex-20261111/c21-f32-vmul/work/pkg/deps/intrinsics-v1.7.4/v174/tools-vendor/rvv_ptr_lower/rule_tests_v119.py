# R52 tuple projections. Loaded by rule_tests.py; no contracts are defined here.
R52_CFG = ["--config", str(HERE / "config-neon-xc.json")]
R52_HEAD = '''typedef struct { unsigned int s[2]; } uint32x2_t;
typedef struct { uint32x2_t val[2]; } uint32x2x2_t;
uint32x2x2_t vzip_u32(uint32x2_t, uint32x2_t);
uint32x2_t vdup_n_u32(unsigned int);
uint32x2_t vld1_lane_u32(const unsigned int*, uint32x2_t, int);
uint32x2x2_t vld2_lane_u32(const unsigned int*, uint32x2x2_t, int);
void vst1_u32(unsigned int*, uint32x2_t);
void escape(void*);
'''
R52_POS = R52_HEAD + '''void test(unsigned int *p) {
 uint32x2_t a = vdup_n_u32(17);
 uint32x2_t b = vdup_n_u32(99);
 const uint32x2x2_t z = vzip_u32(a, b);
 vst1_u32(p, z.val[1]);
 uint32x2_t x = z.val[0];
 uint32x2x2_t t;
 t.val[0] = x;
 t.val[1] = vdup_n_u32(37);
 t.val[0] = vld1_lane_u32(p, t.val[0], 1);
 t = vld2_lane_u32(p, t, 0);
 vst1_u32(p, t.val[0]);
 vst1_u32(p + 2, t.val[1]);
 { const uint32x2x2_t z = vzip_u32(b, a); vst1_u32(p + 4, z.val[0]); }
}
'''

def r52_pos_check(t, rw, js, outdir):
    return (len(ev(rw, 'R52')) == 9 and '.val[' not in t and
            js['xc']['tuple_providers'] == ['get', 'set'] and
            t.count('qcpo_tuple_get_uint32x2x2_t(') == 6 and
            t.count('qcpo_tuple_set_uint32x2x2_t(') == 3 and
            t.count('where(partial)') == 3 and
            'qcp_copy_uint32x2x2_t(&t,' in t and
            'qcpo_vld2_lane_u32(' in t and
            'qcpo_tuple_get_uint32x2x2_t' in (outdir/'qcp_neon_ptr_ops.proto.h').read_text())

case('R52 positive preprocessed read write same component and whole lane update', R52_POS,
     'ok', r52_pos_check, isa='neon', extra=R52_CFG)

R52_NATIVE = '''#include <stdio.h>
static void kernel(const uint32_t *p, uint32_t *out, int c) {
 uint32x2_t a = vld1_u32(p);
 uint32x2_t b = vld1_u32(p + 2);
 const uint32x2x2_t z = vzip_u32(a, b);
 vst1_u32(out, z.val[1]);
 uint32x2_t x = z.val[0];
 uint32x2x2_t t;
 t.val[0] = x;
 t.val[1] = vdup_n_u32(0);
 if (c) { t.val[0] = vld1_lane_u32(p + 3, t.val[0], 1); }
 t = vld2_lane_u32(p, t, 0);
 vst1_u32(out + 2, t.val[0]);
 vst1_u32(out + 4, t.val[1]);
}
int main(void) {
 uint32_t p[8], out[8];
 for (unsigned int n = 0; n < 97; n++) {
  for (int j = 0; j < 8; j++) { p[j] = (n + 19u) * (j + 713u); out[j] = 0xa5a5a5a5; }
  kernel(p, out, n & 1);
  for (int j = 0; j < 8; j++) printf("%08x ", out[j]);
  printf("\\n");
 }
 return 0;
}
'''

def r52_native_check(t, rw, js, outdir):
    if not ev(rw, 'R52') or '.val[' in t:
        return False
    outputs = []
    for opt in ('-O0', '-O2'):
        for label, src in [('orig', R52_NATIVE), ('new', '#include "qcp_neon_ptr_ops.h"\n' + t)]:
            c = outdir / (label + opt + '.c'); c.write_text(src)
            binary = c.with_suffix('.elf')
            cmd = [str(_V.ZIG), 'cc', '-target', 'aarch64-linux-musl', opt, '-static', '-ffp-contract=off',
                   '-DQCP_XC_ALIASCHECK', '-include', 'arm_neon.h', '-I', str(outdir), str(c), '-o', str(binary)]
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=120, env=L.clang_env())
            (outdir/(label+opt+'.compile.log')).write_text(p.stdout+p.stderr)
            if p.returncode: return False
            p = subprocess.run([str(_QEMU_A64), str(binary)], capture_output=True, text=True, timeout=60)
            if p.returncode or len(p.stdout.splitlines()) != 97: return False
            outputs.append(p.stdout)
    return len(set(outputs)) == 1

case('R52 positive native macros and QEMU O0 O2', R52_NATIVE, 'ok', r52_native_check,
     isa='neon', pre=False, extra=R52_CFG)

R52_NEG = [
 ('dynamic index', 'vst1_u32(p, t.val[k]);'),
 ('negative index', 'vst1_u32(p, t.val[-1]);'),
 ('large index', 'vst1_u32(p, t.val[2]);'),
 ('address of tuple', 'escape(&t); vst1_u32(p,t.val[0]);'),
 ('address of component', 'escape(&t.val[0]);'),
 ('whole argument', 'whole(t); vst1_u32(p,t.val[0]);'),
 ('whole copy', 'uint32x2x2_t u = t; vst1_u32(p,t.val[0]);'),
 ('whole reassignment', 't = vzip_u32(a,b); vst1_u32(p,t.val[0]);'),
 ('conditional evaluation', 'uint32x2_t x = k ? t.val[0] : a;'),
 ('sizeof', 'int n = sizeof(t.val[0]);'),
 ('unbraced branch', 'if(k) vst1_u32(p,t.val[0]);'),
 ('nested component assignment', 'vst1_u32(p,(t.val[0] = a));'),
 ('macro body', '#define READ t.val[0]\n vst1_u32(p,READ);'),
 ('array decay', 'escape(t.val); vst1_u32(p,t.val[0]);'),
]
for i,(name,body) in enumerate(R52_NEG):
    case('R52 rejected %02d %s'%(i,name), (R52_HEAD + 'void whole(uint32x2x2_t);\n') + '''void test(unsigned int *p,int k) {
 uint32x2_t a = vdup_n_u32(1); uint32x2_t b = vdup_n_u32(2);
 uint32x2x2_t t = vzip_u32(a,b);
 ''' + body + '\n}\n', 'reject:R52', isa='neon', extra=R52_CFG)
for label,decl in [('volatile','volatile uint32x2x2_t t;'),('static','static uint32x2x2_t t;'),
                   ('several declarators','uint32x2x2_t t, u;'),('initializer','uint32x2x2_t t = {0};')]:
    case('R52 rejected declaration '+label, R52_HEAD+'void test(unsigned int *p) { '+decl+
         't.val[0] = vdup_n_u32(0); t.val[1] = vdup_n_u32(1); vst1_u32(p,t.val[0]); }',
         'reject:R52', isa='neon', extra=R52_CFG)

_c52=json.loads((HERE/'config-neon-xc.json').read_text());_c52['isa']['neon']['enable_r52']=False
R52_OFF=_xc_dir/'neon-r52-off.json';R52_OFF.write_text(json.dumps(_c52))
case('R52 control disabled keeps R31 rejection',R52_POS,'reject:R31',isa='neon',extra=['--config',str(R52_OFF)])
case('R52 default NEON configuration leaves tuple untouched',R52_HEAD+'''void test(unsigned int *p) {
 uint32x2_t a = vdup_n_u32(1); uint32x2_t b = vdup_n_u32(2);
 const uint32x2x2_t t = vzip_u32(a,b); vst1_u32(p,t.val[0]); }
''','ok',lambda t,rw:not ev(rw,'R52') and 't.val[0]' in t,isa='neon')
