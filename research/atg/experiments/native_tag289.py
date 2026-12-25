"""Real v1 table MaxCut tag-cost obstruction. Finite checks, no producer calls."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf, table, read_table, run, V

SEED=cnf([[-1],[2]])

def tag_word(route,n):
    D=n-len(SEED)-24-9*len(route)
    assert D>=48 and D%3==0
    i=next(i for i in range(3) if (D-24*i)%9==0)
    tag=cnf([[1,-1]+[(-1 if a=="1" else 1) for a in route]+
             [1]*((D-24*i)//9)])
    F=SEED+tag+cnf([[1,-1]]*i)
    assert len(F)==n and V(F,"01")
    return F

def compile_table(bits):
    """All work fields blank/stay; only emit-row values differ with bits."""
    b=max(1,(len(bits)-1).bit_length())
    # transition keys (state name, native input symbol), target/move/output.
    trans={}
    states=[]
    def state(name):
        if name not in states: states.append(name)
        return name
    def edge(s,i,t,move=2,emit=0):
        state(s)
        if t not in ("ACCEPT","REJECT"): state(t)
        assert (s,i) not in trans
        trans[s,i]=(t,move,emit)
    # Consume sentinel, seed, opening, and first two tag literals exactly.
    prefix=SEED+"000"+"010100101"+"011100101"
    raw="L"+prefix
    for j,c in enumerate(raw):
        target=("decode","") if j+1==len(raw) else ("skip",j+1)
        edge(("skip",j),0 if c=="L" else int(c)+1,target)
    # Read a 9-bit sign literal. For last route bit stop on its final 1.
    def literal(start,targets):
        for sign in (0,1):
            word=("010" if sign==0 else "011")+"100101"
            for j,c in enumerate(word):
                s=start if j==0 else (start,j,sign if j>=3 else -1)
                if j==8:
                    t,move=targets[sign]
                else:
                    t=(start,j+1,sign if j+1>=3 else -1);move=2
                i=int(c)+1
                if (s,i) in trans:
                    assert trans[(s,i)]==(t,move,0)
                else:
                    edge(s,i,t,move)
    for depth in range(b):
        for pre in map("".join,product("01",repeat=depth)):
            targets={}
            for a in (0,1):
                v=pre+str(a)
                if len(v)<b: targets[a]=(("decode",v),2)
                elif int(v,2)<len(bits): targets[a]=(("emit",int(v,2)),1)
                else: targets[a]=("REJECT",1)
            literal(("decode",pre),targets)
    for v,bit in enumerate(bits):
        edge(("emit",v),2,"marker",2,1+bit)  # final literal bit 1
    literal("marker",{0:("ACCEPT",1),1:(("decode",""),2)})
    assert states[0]==("skip",0)
    idx={s:j for j,s in enumerate(states)};q=len(states)
    idx.update(ACCEPT=q,REJECT=q+1)
    def row(s,i,a,c):
        t,move,emit=trans.get((states[s],i),("REJECT",1,0)) if a==c==0 else ("REJECT",1,0)
        return idx[t],0,0,move,1,1,emit
    e=table(q,row)
    assert read_table(e)
    return e,b,q

def cover(edges,r):
    if r<0:return None
    if not edges:return set()
    a,b=next(iter(edges))
    for v in (a,b):
        sub=cover({edge for edge in edges if v not in edge},r-1)
        if sub is not None:return sub|{v}
    return None

def cube_threshold(cubes,k):
    live=[(i,c) for i,c in enumerate(cubes) if c is not None]
    empty=len(cubes)-len(live)
    edges={(i,j) for i,c in live for j,d in live if i<j
           and any(c[f]!=d[f] for f in c.keys()&d.keys())}
    removed=cover(edges,k-1-empty)
    if removed is None:return None
    a={}
    for i,c in live:
        if i not in removed:
            for f,b in c.items():
                assert f not in a or a[f]==b
                a[f]=b
    return a

def main():
    count=0
    for nvert,E in [(3,[(0,1),(1,2),(0,2)]),(4,[(0,1),(1,2),(2,3),(3,0),(0,2)])]:
        cuts=[];misses=[]; base=None
        for bits in product((0,1),repeat=nvert):
            e,b,q=compile_table(bits)
            parsed=read_table(e)[1]
            if base is None:base=parsed
            else:
                for x,y in zip(base,parsed):
                    assert x[:-1]==y[:-1]
            n=3*((len(SEED)+72+9*(2*b+2)+2)//3)
            Fs=[]
            miss=0
            for u,v in E:
                for a,c in ((u,v),(v,u)):
                    route=f"{a:0{b}b}1{c:0{b}b}0"
                    F=tag_word(route,n)
                    Fs.append(F)
                    ok,out,steps=run(e,F)
                    assert ok and out==str(bits[a])+str(bits[c]) and steps<=(n+2)**2
                    miss+=not V(F,out);count+=1
            assert len(set(Fs))==2*len(E)
            cut=sum(bits[u]!=bits[v] for u,v in E)
            assert miss==2*len(E)-cut
            cuts.append(cut);misses.append(miss)
        assert min(misses)==2*len(E)-max(cuts)
        cubes=[{u:0,v:1} for a,b in E for u,v in ((a,b),(b,a))]
        for k in range(1,len(cubes)+1):
            a=cube_threshold(cubes,k)
            assert (a is not None)==(min(misses)<k)
            if a is not None:
                bits=tuple(a.get(v,0) for v in range(nvert))
                m=sum(not all(bits[v]==b for v,b in c.items()) for c in cubes)
                assert m<k
    print(f"G289 actual serialized native checks passed: {count} routed edge runs; conflict-cover threshold exact")
if __name__=="__main__": main()
