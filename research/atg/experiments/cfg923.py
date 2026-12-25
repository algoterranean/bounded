"""Finite checks of L923's literal doubling CFG and actual CYK graph.

Not a test of the infinite compactness argument or a Lean formalization.
"""
from itertools import product

def serialize(J):
    q = J + 1
    b = max(1, (q-1).bit_length())
    def field(x):
        return format(x, f'0{b}b')
    # A_i has label i+1; S is 0. Tag 0 binary, 1 terminal;
    # the trailing bit is the terminal symbol, zero for a binary rule.
    def binary(a,u,v):
        return '0'+field(a)+field(u)+field(v)+'0'
    def terminal(a,bit):
        return '1'+field(a)+field(0)+field(0)+str(bit)
    rules = [terminal(1,0)]
    rules += [binary(i+1,i,i) for i in range(1,J)]
    rules += [terminal(0,0)]
    rules += [binary(0,i,i) for i in range(1,J+1)]
    return '1'*q+'0'+'0'+''.join(rules)+'1' # final length marker

def decode(marked):
    assert marked[-1]=='1'
    s=marked[:-1]; q=s.index('0'); assert q>=1
    b=max(1,(q-1).bit_length())
    eps=int(s[q+1]); data=s[q+2:]
    w=2+3*b
    assert len(data)%w==0
    tr=[]; br=[]
    for off in range(0,len(data),w):
        r=data[off:off+w]
        a,u,v=[int(r[1+i*b:1+(i+1)*b],2) for i in range(3)]
        bit=int(r[-1])
        assert max(a,u,v)<q
        if r[0]=='0':
            assert not bit
            br.append((a,u,v))
        else:
            assert u==v==0
            tr.append((a,bit))
    assert not eps or all(u and v for _,u,v in br)
    return q,eps,tr,br

def make_cyk(g,F):
    q,eps,tr,br=g
    n=len(F); C={}
    for i,x in enumerate(F):
        for a in range(q):
            C[a,i,i+1]=bool((a,int(x)) in tr)
    for size in range(2,n+1):
        for i in range(n-size+1):
            j=i+size
            for a in range(q):
                C[a,i,j] = any(C[u,i,k] and C[v,k,j]
                    for t,u,v in br if t==a for k in range(i+1,j))
    return C, bool(eps) if n==0 else C[0,0,n]

def check_graph(g,F,C):
    q,eps,tr,br=g
    n=len(F)
    assert len(C)==q*n*(n+1)//2
    for a,i,j in C:
        assert 0<=a<q and 0<=i<j<=n
        if j==i+1:
            want = (a,int(F[i])) in tr
        else:
            want = False
            for rule in br:
                t,u,v=rule
                if t!=a: continue
                for k in range(i+1,j):
                    want |= C[u,i,k] and C[v,k,j]
        assert C[a,i,j]==want

def extract_parse(g,F,C):
    q,eps,tr,br=g
    if not F:
        assert eps
        return [(0,0,0,None,None)]
    nodes=[]
    def visit(a,i,j):
        assert C[a,i,j]
        loc=len(nodes); nodes.append(None)
        if j==i+1:
            assert (a,int(F[i])) in tr
            nodes[loc]=(a,i,j,None,None)
        else:
            _,u,v,k=next((a,u,v,k) for t,u,v in br if t==a
                for k in range(i+1,j) if C[u,i,k] and C[v,k,j])
            l=visit(u,i,k); r=visit(v,k,j)
            nodes[loc]=(a,i,j,l,r)
        return loc
    visit(0,0,len(F))
    return nodes

def check_parse(g,F,N):
    q,eps,tr,br=g; n=len(F)
    if n==0:
        assert eps and len(N)==1
        return
    assert len(N)==2*n-1
    assert N[0][:3]==(0,0,n)
    parents=[0]*len(N)
    for z,(a,i,j,l,r) in enumerate(N):
        assert 0<=a<q and 0<=i<j<=n
        if l is None:
            assert r is None and j==i+1 and (a,int(F[i])) in tr
        else:
            assert z<l<len(N) and z<r<len(N)
            u,i2,k=N[l][:3]; v,k2,j2=N[r][:3]
            assert i==i2 and k==k2 and j==j2 and (a,u,v) in br
            parents[l]+=1;parents[r]+=1
    assert parents[0]==0 and all(x==1 for x in parents[1:])

tests=rows=nodes=0
for J in range(1,6):
    g=decode(serialize(J))
    q,eps,tr,br=g
    assert q==J+1 and len(tr)+len(br)==2*J+1
    # Exhaustive small raw strings and every unary length to first disagreement
    inputs={''.join(F) for n in range(7) for F in product('01',repeat=n)}
    inputs.update('0'*n for n in range(2**(J+1)+1))
    inputs.update('0'*(n-1)+'1' for n in range(1,2**J+1))
    for F in inputs:
        n=len(F)
        C,res=make_cyk(g,F);check_graph(g,F,C)
        target=n>0 and n&(n-1)==0 and '1' not in F
        expected=target and n<=2**J
        assert res==expected
        if n<2**(J+1): assert res==target
        if res:
            N=extract_parse(g,F,C);check_parse(g,F,N);nodes+=len(N)
        tests+=1;rows+=len(C)
print(f"PASS: {tests} literal-grammar/input cases, {rows} checked CYK bits, {nodes} actual positive parse nodes")
