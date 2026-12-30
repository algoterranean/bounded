"""ST split reduction with explicit everywhere-false assignment and
invertible binary pencil. Reuses exact historical source grammar/compiler."""
from pathlib import Path
import contextlib,io
base=Path(__file__).resolve().parents[2]
prior=base/'C3137_C3144/ROOT3143/controls.py'
with contextlib.redirect_stdout(io.StringIO()):
 env={'__file__':str(prior)}
 exec(compile(prior.read_text().split('checks=positives=')[0],str(prior),'exec'),env)
ST=env['ST'];N=env['N'];Raw=env['Raw'];DAG=env['DAG'];mul4=env['mul4'];mul2=env['mul2'];pack4=env['pack4'];valid4=env['valid4']
def build(raw):
    F=Raw.parse_raw(tuple(raw)+(1,));n=max((abs(l)for c in F for l in c),default=0)
    D=DAG(n);t=D.t
    h=D.gate('add',D.gate('add',D.gate('mul',t,t),t),D.one)
    for c in F:
        p=D.one
        for l in sorted(c):
            x=abs(l)-1
            lit=D.gate('add',D.one,x) if l>0 else x
            p=D.gate('mul',p,lit)
        y=D.gate('mul',h,p)
        z=D.gate('mul',y,D.one)
        # Constraint, not a second gate assignment.
        D.eqs.append(('const',z,0,None))
    return F,D
def evaluate(D,w,t,mul):
    s=D.evaluate(w,t,mul)
    return s,all(ST.eval_eq(q,s,mul)for q in D.eqs)
def anti(D):
    s={i:0 for i in range(D.n)};s[D.t]=0
    for op,w,u,v in D.gates:
        a=u if op=='const' else s[u]^s[v] if op=='add' else s[u]&s[v]
        s[w]=1^a
    assert all(not ST.eval_eq(q,s,mul2)for q in D.eqs)
    return s
def slice_mask(D,R):
    anti_assignment=anti(D)
    s={v:1^anti_assignment[x]for x,v in R.central.items()}
    s.update({v:anti_assignment[x]for v,x in R.copies.items()})
    assert all(not ST.eval_eq(q,s,mul2)for q in R.normalized)
    for v,source in R.auxiliaries:s[v]=s[source]
    hs=[i for i in range(len(R.matrices))if s[i]]+[R.dim[2]-1]
    return hs,s
def mat(T,d,hs):
    a,b,c=d;return [sum(T[i*c+h]for h in hs)%2 for i in range(a*b)]
def rank(mat,a,b):
    piv={}
    for i in range(a):
        v=sum(x<<j for j,x in enumerate(mat[i*b:(i+1)*b]))
        while v:
            p=v.bit_length()-1
            if p in piv:v^=piv[p]
            else:piv[p]=v;break
    return len(piv)
def checked(D,R):
    hs,s=slice_mask(D,R);a,b,c=R.dim
    # actual selected binary slices. Compare every entry to explicit block
    # matrices under anti-assignment: aux copies cancel off-block.
    A=mat(R.T,R.dim,hs)
    blocks=[]
    for B in R.blocks:
        X=[[s[v[1]]if isinstance(v,tuple)else v for v in row]for row in B]
        assert rank(sum(X,[]),3,3)==3
        blocks.append(X)
    assert all(v==(blocks[i//3][i%3][j%3]if i//3==j//3 else 0)for p,v in enumerate(A)for i,j in [divmod(p,b)])
    assert rank(A,a,b)==a==b
    return hs
