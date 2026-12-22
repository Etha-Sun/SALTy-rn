# Signedness regressions: wide unsigned inputs must never use the signed provider.
R53_TYPED = r'''#include <math.h>
#include <stdio.h>
#include <stdint.h>
enum EU { EU_ONE = 1 };
enum ES { ES_MINUS = -1 };
static unsigned long long uf(unsigned long long x) { return floor(x); }
static long long sf(long long x) { return floor(x); }
static long long types(unsigned char uc, unsigned short us, unsigned int ui,
  unsigned long ul, unsigned long long ull, signed char sc, short ss, int si,
  long sl, long long sll, _Bool b, char c, enum EU eu, enum ES es) {
  int a0 = floor(uc); int a1 = floor(us); int a2 = floor(ui);
  int a3 = floor(ul); int a4 = floor(ull); int a5 = floor(sc);
  int a6 = floor(ss); int a7 = floor(si); int a8 = floor(sl);
  int a9 = floor(sll); int a10 = floor(b); int a11 = floor(c);
  int a12 = floor(eu); int a13 = floor(es);
  return a0+a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13;
}
int main(void) {
  const unsigned long long xs[] = {0,1,252,66578,16777216,2147483648ULL,4294967296ULL,9007199254740990ULL,9007199254740991ULL};
  for(int i=0;i<9;i++) for(int n=-5;n<=5;n++)
    printf("%llu %lld %lld %lld\n", uf(xs[i]), sf((long long)xs[i]), sf(-(long long)xs[i]),
      types(n+11,n+11,n+11,n+11,n+11,n,n,n,n,n,n!=0,n+11,EU_ONE,ES_MINUS));
  return 0;
}
'''

def r53_typed_check(t,rw,js,d):
    events=ev(rw,'R53')
    if len(events)!=16:return False
    names=['u64','i64','u64','u64','u64','u64','u64','i64','i64','i64','i64','i64','u64',None,'u64','i64']
    for e,expected in zip(events,names):
        kind=e.get('provider','').removeprefix('qcp_floor_')
        if expected is not None and kind!=expected:return False
        ty='unsigned long long' if kind=='u64' else 'long long'
        if not e['rewritten'].startswith(f'qcp_floor_{kind}(({ty})('):return False
    if 'return qcp_floor_u64((unsigned long long)(x));' not in t:return False
    paths=[d/f'qcp_floor_{k}_host.h' for k in ('i64','u64')]
    if not all(p.exists() for p in paths):return False
    return r53_exec(R53_TYPED,t,''.join(p.read_text() for p in paths))

for _isa in ('neon','rvv','x86'):
    case('R53 signedness '+_isa+': unsigned widths, signed widths, bool, char, unsigned and signed enum',
         R53_TYPED,'ok',r53_typed_check,isa=_isa,pre=False)

for _flag,_kind in [('-fsigned-char','i64'),('-funsigned-char','u64')]:
    _cfg=json.loads((HERE/'config.json').read_text())
    _cfg['isa']['neon']['target_flags'].append(_flag)
    _path=_xc_dir/('r53-'+_kind+'-char.json');_path.write_text(json.dumps(_cfg))
    def _char_check(kind):
        def check(t,rw):
            es=ev(rw,'R53');ty='unsigned long long' if kind=='u64' else 'long long'
            return len(es)==1 and es[0]['provider']=='qcp_floor_'+kind and f'return qcp_floor_{kind}(({ty})(c));' in t
        return check
    case('R53 char signedness '+_flag,'#include <math.h>\nint f(char c){return floor(c);}\n',
         'ok',_char_check(_kind),isa='neon',pre=False,extra=['--config',str(_path)])

case('R53 unsigned collision: reserved u64 name','#include <math.h>\nunsigned long long qcp_floor_u64(unsigned long long);\nint f(unsigned long n){return floor(n);}',
     'reject:R53',isa='neon',pre=False)
