import sys
B='/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/'
for a in sys.argv[1:]:
    p,l,n=a.split(':')
    L=open(B+p,errors='replace').read().split('\n')
    print('==',p,l)
    print('\n'.join(L[int(l)-1:int(l)-1+int(n)]))
