"""Edition six controls. Run python3 -B experiments/trace28.py from atg."""
from pathlib import Path
from itertools import product
import json, sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
import checks as v

def trie(W):
    h=(W-1).bit_length()
    k=h*h
    q=W*W
    start=1+((2<<h)-1)*(h+1)
    assert start+(k+1)*W<=q
    # All nonempty satisfiable formulas need at least 15 bits.
    assert h<15
    def step(i,x):
        return (x*(2+i%3)+i*i+1)%W
    def rule(s,c,a,b):
        halt=q+1
        move=1
        if s==0:
            halt,move=1,2
        elif s<(2<<h):
            if c==3 and s==1:
                halt=q
            if c in (1,2):
                if s<(1<<h):
                    halt,move=2*s+c-1,2
                else:
                    halt=start
        elif start<=s<start+k*W:
            i,x=divmod(s-start,W)
            halt=start+(i+1)*W+step(i,x)
        return halt,0,0,move,1,1,0
    code=v.table(q,rule)
    width,table=v.read_table(code)
    assert width==q
    path=[0]
    for i in range(k):
        path.append(step(i,path[-1]))
    for n in range(h+2):
        for bits in product('01',repeat=n):
            tape=[0]+[int(c)+1 for c in bits]+[3]
            s=p=0
            for t in range(1,(n+2)**2+1):
                s,a,b,di,dj,dk,out=table[36*s+9*tape[p]]
                assert (a,b,dj,dk,out)==(0,0,1,1,0)
                p=min(n+1,p+di-1)
                if n>h and h+2<=t<=h+2+k:
                    j=t-(h+2)
                    assert s==start+j*W+path[j]
                if s>=q:
                    break
            assert s==(q if n==0 else q+1)
            assert t==(n+2 if n<=h else h+3+k)
    assert v.run(code,'')==(True,'',2)
    assert v.run(code,v.cnf([[1]]))==(False,'',h+3+k)
    return dict(W=W,h=h,k=k,states=q,used=start+(k+1)*W,words=(4<<h)-1,end=path[-1]+1)

C=[v.cnf([[1,-1]]),v.cnf([[-1,1]])]
def encoding():
    assert [s[5] for s in C]==['0','1'] and all(len(s)==24 for s in C)
    def field(s): return '1'*len(s)+'0'+s
    def parse(s):
        i=s.index('0')
        return s[i+1:2*i+1],s[2*i+1:]
    words=[''.join(t) for i in range(5) for t in product('01',repeat=i)]
    for a,b in product(words,repeat=2):
        bits=field(a)+field(b)+'0'*5
        F=''.join(C[int(c)] for c in bits)
        assert v.V(F,'1')
        x,s=parse(F[5::24])
        y,s=parse(s)
        assert (x,y,s)==(a,b,'0'*5)
    return len(words)**2

def packing():
    # Tiny transversal triangle inequality, with two radius-1 predecessors.
    seen=0
    for x,y in product(range(16),repeat=2):
        for z in range(256):
            if min((z^p).bit_count() for p in (0,x,y,x^y))<=4:
                continue
            for i,j in product([0,1,2,4,8,16,32,64,128],repeat=2):
                assert (z^x^i^y^j).bit_count()>2
                seen+=1
    assert seen
    return seen

if __name__=='__main__':
    print(json.dumps(dict(maps=[trie(57),trie(64)],fields=encoding(),sums=packing()),indent=2))
