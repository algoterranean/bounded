#!/usr/bin/env python3
"""E804 exact 36-row advised-transducer compiler and signed CNF family controls."""
from pathlib import Path
from itertools import product, combinations
import sys, math
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table, read_table, run, cnf, V

S=5; FOOT=2
def step(phase, adv, reg, aux, i,a,b):
    # next phase/terminal label, new register, auxiliary write/move, advice move,
    # and native (two writes, three moves, append). Controller has a four-step
    # successful empty branch and an advice-directed one-bit output branch.
    if phase==0:return 1,1,2,2,2,(2,1,2,2,1,0)
    if phase==1:
        nxt=3 if i==3 else 2
        x=0 if i==3 or adv not in (1,2) else adv
        return nxt,0,1,0,2,(a,2,2,0,2,x)
    if phase==2 or phase==3:
        nxt=4 if aux==2 and reg==0 and a==2 else 'reject'
        return nxt,1,1,2,0,(a,b,1,1,0,0)
    nxt='accept' if aux==1 and reg==1 else 'reject'
    return nxt,reg,aux,1,1,(a,b,1,1,1,0)

def clamp_move(pos,x,lo,hi):return min(hi,max(lo,pos+x-1))
def start():return (0,0,0,(0,)*FOOT,0)
def update(t,chars,i,a,b):
    phase,ap,reg,mem,ah=t
    nxt,nreg,wr,am,rm,real=step(phase,chars[ap],reg,mem[ah],i,a,b)
    if isinstance(nxt,str):return nxt,real
    if ah+am-1>=FOOT:return 'reject',real
    mm=list(mem); mm[ah]=wr
    nt=(nxt,clamp_move(ap,rm,0,len(chars)-1),nreg,tuple(mm),max(0,ah+am-1))
    return nt,real

def compile_native(advice):
    chars=[0]+[int(x)+1 for x in advice]+[3]
    ts=list(product(range(S),range(len(chars)),range(2),product(range(3),repeat=FOOT),range(FOOT)))
    assert ts[0]==start()
    lookup={t:j for j,t in enumerate(ts)};q=len(ts)
    def tr(s,i,a,b):
        nt,real=update(ts[s],chars,i,a,b)
        dest=(q+(nt=='reject')) if isinstance(nt,str) else lookup[nt]
        return (dest,*real)
    E=table(q,tr)
    expected=q+1+36*q*((q+1).bit_length()+12)
    assert len(E)==expected
    parsed=read_table(E);assert parsed is not None and parsed[0]==q
    return E,parsed,ts,chars

def ref_trace(F,chars):
    tape=[0]+[int(x)+1 for x in F]+[3]
    T=start();A={};B={};i=j=k=0;out='';H=[]
    for tm in range(1,(len(F)+2)**2+1):
        nt,real=update(T,chars,tape[i],A.get(j,0),B.get(k,0))
        aw,bw,di,dj,dk,x=real
        A[j]=aw;B[k]=bw;i=clamp_move(i,di,0,len(tape)-1)
        j=max(0,j+dj-1);k=max(0,k+dk-1)
        if x:out+=str(x-1)
        H.append((nt,i,j,k,tuple(sorted(A.items())),tuple(sorted(B.items())),out))
        if isinstance(nt,str):return H
        T=nt
    return H

def physical_trace(F,parsed,ts):
    q,rows=parsed;tape=[0]+[int(x)+1 for x in F]+[3]
    s=i=j=k=0;A={};B={};out='';H=[]
    for _ in range((len(F)+2)**2):
        idx=((s*4+tape[i])*3+A.get(j,0))*3+B.get(k,0)
        ns,aw,bw,di,dj,dk,x=rows[idx]
        A[j]=aw;B[k]=bw;i=clamp_move(i,di,0,len(tape)-1)
        j=max(0,j+dj-1);k=max(0,k+dk-1)
        if x:out+=str(x-1)
        nt=ts[ns] if ns<q else ('accept' if ns==q else 'reject')
        H.append((nt,i,j,k,tuple(sorted(A.items())),tuple(sorted(B.items())),out))
        if ns>=q:return H
        s=ns
    return H

ntrace=0
for adv in ('0','1','01','10'):
    E,parsed,ts,chars=compile_native(adv)
    for F in ('',cnf([[1]]),cnf([[-1]]),'01','1'*31):
        a=ref_trace(F,chars);b=physical_trace(F,parsed,ts)
        assert a==b
        assert run(E,F)==(a[-1][0]=='accept',a[-1][-1],len(a))
        assert len(a)<= (len(F)+2)**2
        if F=='':assert len(a)==4 and a[-1][-1]=='' and a[-1][0]=='accept'
        if F==cnf([[1 if adv[0]=='1' else -1]]):assert V(F,a[-1][-1])
        ntrace+=1
    print('E804 native exact ROM',repr(adv),'states',parsed[0],'codebits',len(E),'PASS')

def prefix(bits,k):
    return cnf([[(i+2 if b==0 else -(i+2)) for i,b in enumerate(z)] +
                ([1] if bits[j] else [-1])
                for j,z in enumerate(product((0,1),repeat=k))])
def suffix(z):
    return cnf([[(i+2 if b else -(i+2))] for i,b in enumerate(z)])
nform=ndist=0
for k in range(1,4):
    zall=list(product((0,1),repeat=k))
    funcs=[f for f in product((0,1),repeat=2**k) if len(set(f))==2]
    L=2**k*(6+sum(3*j+6 for j in range(1,k+2)))
    Suf=sum(3*j+12 for j in range(2,k+2))
    pref={f:prefix(f,k) for f in funcs}
    assert len(set(pref.values()))==len(funcs)
    for f in funcs:
        assert len(pref[f])==L
        for j,z in enumerate(zall):
            F=pref[f]+suffix(z);target=''.join(map(str,(f[j],)+z))
            assert len(F)==L+Suf
            winners=[''.join(map(str,a)) for a in product((0,1),repeat=k+1) if V(F,''.join(map(str,a)))]
            assert winners==[target];nform+=1
    for f,g in combinations(funcs,2):
        j=next(i for i,(u,v) in enumerate(zip(f,g)) if u!=v)
        assert (f[j],)+zall[j]!=(g[j],)+zall[j];ndist+=1
    print('E804 boundary family k',k,'n',L+Suf,'prefixes',len(funcs),'PASS')
print('E804 controls',ntrace,'literal trace matches',nform,'unique-positive formulas',ndist,'pair distinctions PASS')
