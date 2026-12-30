"""Independent actual G2220 table ANF transform and sparse identity replay."""
from pathlib import Path
e={'__file__':str(Path(__file__).resolve().parent/'check.py')}
exec(Path(e['__file__']).read_text().split("for kind,ns in [('cycle'")[0],e)
family,data,selector,certificate=(e[k] for k in ('family','data','selector','certificate'))
qcount=tcount=0
for kind,ns in [('cycle',(3,4,8,16,32,64)),('simplex',(1,2,4,8,12))]:
    for n in ns:
        m,E,h,fs,sts=family(kind,n)
        D,P,eq,ctr=data(m,2,E)
        actual=[]
        for j,(L,c,o,k,table) in enumerate(ctr[1:]):
            assert c==0 and k==1 and o==m+j
            # Actual gauge control form must be a single root variable.
            assert all(a and a&(a-1)==0 and 1<=a.bit_length()-1<=h for a in L)
            coeff=list(table)
            # Binary Möbius transform on actual source table, not on our
            # proposed XOR-of-products formula.
            for i in range(len(L)):
                for mask in range(len(coeff)):
                    if mask>>i&1:coeff[mask]^=coeff[mask^(1<<i)]
            F=set()
            for mask,b in enumerate(coeff):
                if not b:continue
                key=0
                for i,a in enumerate(L):
                    if mask>>i&1:key|=a>>1
                if key in F:F.remove(key)
                else:F.add(key)
            actual.append(F);tcount+=len(table);qcount+=1
        assert actual==fs
        assert certificate(h,actual,1 if kind=='cycle' else 2,1 if kind=='cycle' else 2)==certificate(h,fs,1 if kind=='cycle' else 2,1 if kind=='cycle' else 2)
print('independent actual nonlinear table ANF guards',qcount,'table entries',tcount)
