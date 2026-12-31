from query_kernel import *
def build(q,mode):
    rows=[]
    for s,a,w0,w1,w2,w3,w4 in product(range(q),range(4),range(3),range(3),range(3),range(3),range(3)):
        if mode==0: # move right to right edge then left to left edge
            if s==0:dest=1 if a==3 else 0;im=2
            else:dest=q+(w0==2) if a==0 else 1;im=0
            ac=((w0+a)%3,1,2,1,2)+(im,)+(1,2,0,2,1)
        elif mode==1: # immediate terminal NO, clamps left
            dest=q+1;ac=(1,2,1,2,1)+(0,)+(0,1,2,0,2)
        else: # permanently live and clamp right
            dest=0;ac=(0,1,2,1,2)+(2,)+(2,0,2,0,2)
        rows.append(N.Row(dest,ac))
    return N.serialize(rows,q,5)
tests=sim=terms=live=maxhost=0
for mode,q in ((0,2),(1,1),(2,1)):
    E=build(q,mode);C=QueryCompiler(E)
    print('query-source mode',mode,'compiled states/rows',C.q,len(C.table),flush=True)
    for meta in ((),(1,0,1,1)):
        for Q in ((),(0,),(1,0,1)):
            F=(1,1,0,1,0)
            m,p=compare(C,Q,F,meta,12 if mode==0 else 5)
            terms+=m.s>=m.q;live+=m.s<m.q
            tests+=1;sim+=m.t;maxhost=max(maxhost,p.t)
    if mode==1:
        # Fully materialized historical code grammar; independent
        # native parser and row lookup for actual query run.
        w=C.wire();z=N.parse(w,2);assert z is not None and z[0]==C.q
        m,p=compare(C,(1,0),(),(1,0,1),4,lambda s,a,v:z[1][N.scan_index(s,a,v)])
        assert p.s==C.q+1
        print('actual independently parsed query-simulator native marked code bits',len(w),flush=True)
print('actual query data/metadata physical comparisons',tests,'source steps',sim,'completed cleanup',terms,'live prefixes',live,'max target elapsed',maxhost,flush=True)
