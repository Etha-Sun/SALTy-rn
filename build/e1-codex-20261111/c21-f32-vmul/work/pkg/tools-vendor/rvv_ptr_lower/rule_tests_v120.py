# R53 fixtures. Only standard-library declarations qualify; no local contracts.
R53_POS = r'''#include <math.h>
#include <stdio.h>
#include <stdint.h>
static int calls;
static int bump(int x) { calls++; return x; }
static long long f(long long x, unsigned long u, int n) {
  long long a = floor(x);
  long long b = (long long) (floor((x)));
  int c = floor((n + 251) / 252);
  unsigned d = (unsigned)floor((unsigned short)u);
  int e = floor(bump(n));
  short k = (short)floor((signed char)n);
  _Bool z = floor(n);
  enum Kind { K = 7 }; enum Kind ek = floor(K);
  return a + b + c + d + e + k + z + ek;
}
int main(void) {
  const long long xs[] = {-9007199254740991LL,-2147483648LL,-252,-1,0,1,252,2147483647LL,9007199254740991LL};
  for (int i=0;i<9;i++) for (int n=-5;n<=5;n++)
    printf("%lld %d\n", f(xs[i],(unsigned long)(n+11),n),calls);
  return calls != 99;
}
'''


def r53_exec(orig, new, host):
    with tempfile.TemporaryDirectory(prefix='r53exec_') as tmp:
        d=Path(tmp);(d/'qcp_floor_i64_host.h').write_text(host)
        results=[]
        for opt in ('-O0','-O2'):
            outputs=[]
            for name,src in [('orig',orig),('new','#include "qcp_floor_i64_host.h"\n'+new)]:
                c=d/(name+'.c');c.write_text(src);b=d/name
                p=subprocess.run(['gcc',opt,'-ffp-contract=off',str(c),'-lm','-o',str(b)],capture_output=True,text=True,timeout=120)
                if p.returncode:return False
                q=subprocess.run([str(b)],capture_output=True,text=True,timeout=60)
                if q.returncode:return False
                outputs.append(q.stdout)
            if outputs[0]!=outputs[1] or len(outputs[0].splitlines())!=99:return False
        return True


def r53_check(t,rw,js,d):
    if not (d/'qcp_floor_i64_host.h').exists() or not (d/'qcp_floor_i64.proto.h').exists():return False
    host=(d/'qcp_floor_i64_host.h').read_text()
    if not (d/'qcp_floor_u64_host.h').exists():return False
    host += (d/'qcp_floor_u64_host.h').read_text()
    proto=(d/'qcp_floor_i64.proto.h').read_text()
    return (len(ev(rw,'R53'))==8 and
            'long long (qcp_floor_i64)(long long x);' in proto and 'Require' not in proto and
            'int c = qcp_floor_i64((long long)((n + 251) / 252));' in t and
            'long long b = (long long) (qcp_floor_i64((long long)((x))));' in t and
            'int e = qcp_floor_i64((long long)(bump(n)));' in t and
            'unsigned d = (unsigned)qcp_floor_u64((unsigned long long)((unsigned short)u));' in t and
            [e['argument_signedness'] for e in ev(rw,'R53')] == ['signed','signed','signed','unsigned','signed','signed','signed','signed'] and
            '#define qcp_floor_i64(x) ((long long)floor((double)(x)))' in host and
            r53_exec(R53_POS,t,host))

for _isa in ('neon','rvv','x86'):
    case('R53 positive '+_isa+': implicit and explicit destinations, negative values, exact-range edges, one evaluation',
         R53_POS,'ok',r53_check,isa=_isa,pre=False)

R53_NEG=[
 ('user definition','double floor(double x) { return x+1; }\nint f(int n){return floor(n);}',True),
 ('user prototype','double floor(double);\nint f(int n){return floor(n);}',True),
 ('redeclaration after math.h','#include <math.h>\ndouble floor(double);\nint f(int n){return floor(n);}',False),
 ('user definition after math.h','#include <math.h>\ndouble floor(double x){return x+1;}\nint f(int n){return floor(n);}',False),
 ('float parameter','#include <math.h>\nint f(double n){return floor(n);}',False),
 ('explicit double parameter','#include <math.h>\nint f(int n){return floor((double)n);}',False),
 ('floating arithmetic argument','#include <math.h>\nint f(int n){return floor(n/2.0);}',False),
 ('double result','#include <math.h>\ndouble f(int n){return floor(n);}',False),
 ('discarded result','#include <math.h>\nvoid f(int n){floor(n);}',False),
 ('arithmetic before integer conversion','#include <math.h>\nint f(int n){return (int)(floor(n)+0.0);}',False),
 ('double cast before integer conversion','#include <math.h>\nint f(int n){return (int)(double)floor(n);}',False),
 ('macro identity','#include <math.h>\n#define floor(x) (x)\nint f(int n){return floor(n);}',False),
 ('macro library call','#include <math.h>\n#define floor(x) (floor)(x)\nint f(int n){return floor(n);}',False),
 ('macro alias','#include <math.h>\n#define floor other\ndouble other(double);\nint f(int n){return floor(n);}',False),
 ('other macro wraps floor','#include <math.h>\n#define FL(x) floor(x)\nint f(int n){return FL(n);}',False),
 ('provider collision','#include <math.h>\nlong long qcp_floor_i64(long long);\nint f(int n){return floor(n);}',False),
 ('untrusted preprocessed declaration','double floor(double);\nint f(unsigned n){return (int)floor(n);}',True),
 ('definition after call','#include <math.h>\nint f(int n){return floor(n); }\ndouble floor(double x){return x+1;}',False),
 ('function pointer with same name','int f(int n, double (*floor)(double)){return floor(n);}',True),
]
for _i,(_n,_src,_pre) in enumerate(R53_NEG):
    case('R53 rejected %02d: '%_i+_n,_src,'reject:R53',isa='neon',pre=_pre)

_c53=json.loads((HERE/'config.json').read_text());_c53['isa']['neon']['enable_r53']=False
R53_OFF=_xc_dir/'r53-off.json';R53_OFF.write_text(json.dumps(_c53))
case('R53 control: disabled', '#include <math.h>\nint f(int n){return floor(n);}', 'ok',
     lambda t,rw:not ev(rw,'R53') and 'return floor(n)' in t,isa='neon',pre=False,extra=['--config',str(R53_OFF)])
case('R53 not applied: floorf and unrelated names','#include <math.h>\nfloat myfloor(int x){return floorf(x);}',
     'ok',lambda t,rw:not ev(rw,'R53') and 'floorf(x)' in t,isa='neon',pre=False)
