"""Actual native clause boundary induction support: paid beta schedules."""
from pathlib import Path
from itertools import product
from math import factorial
import runpy,random
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
rng=random.Random(3450)
def beta_pack(xs):
    B=(max(xs)+1)*factorial(max(1,len(xs)))
    M=1;code=0
    for j,x in enumerate(xs):
        m=1+(j+1)*B
        code+=M*(((x-code)*pow(M,-1,m))%m)
        M*=m
    assert [code%(1+(j+1)*B) for j in range(len(xs))]==xs
    return code,B
def read(pair,j):return pair[0]%(1+(j+1)*pair[1])
def bitpack(xs):return (1<<len(xs))+sum(int(v)<<j for j,v in enumerate(xs))
def bit(z,j):return bool((z>>j)&1)
fixtures=boundaries=literals=rows=hits=miss=0
for width in (1,2,4,7,16,40,80,150):
    for L in (0,1,2,5,11,24):
        for initialCap in (False,True):
            for z in range(5):
                w=tuple(rng.randrange(2)for _ in range(width))
                C=[(rng.randrange(width),rng.randrange(2))for _ in range(L)]
                F=N.encode_formula([C])
                # Actual clause entrance after 000 opening at live state;
                # initial cap may legitimately carry earlier clauses.
                M=N.Machine(F,5,q,K.row)
                M.s=K.ids[('fb',('verify',N.tok('outside',cap=int(initialCap),seen=int(initialCap))))]
                M.h=1;cells={0:2,**{i+1:x for i,x in enumerate(w)},width+1:2};M.tapes[2]=cells.copy()
                for _ in range(3):M.step()
                assert M.s==K.ids[('fb',('verify',N.tok('inside',hit=0,cap=int(initialCap),seen=1)))]
                # Precompute internal-coordinate schedule from source
                # tokens/witness, without any observed machine states.
                R=[M.t];I=[M.h];V=[];S=[];T=[];E=[];H=[False];P=[initialCap]
                for v,sg in C:
                    V.append(v);S.append(sg);T.append(w[v]==sg);E.append(v+1==width)
                    R.append(R[-1]+4*v+12);I.append(I[-1]+3*(v+3))
                    H.append(H[-1] or T[-1]);P.append(P[-1] or E[-1])
                rpack=beta_pack(R);ipack=beta_pack(I);vpack=beta_pack(V or [0])
                signBits=bitpack(S);truth=bitpack(T);capEvents=bitpack(E);hf=bitpack(H);cf=bitpack(P)
                for k in range(L+1):
                    assert M.t==read(rpack,k) and M.h==read(ipack,k)
                    assert M.s==K.ids[('fb',('verify',N.tok('inside',hit=int(bit(hf,k)),cap=int(bit(cf,k)),seen=1)))]
                    assert M.head[2]==0 and M.tapes[2]==cells
                    assert bit(hf,k)==any(bit(truth,j)for j in range(k))
                    assert bit(cf,k)==(initialCap or any(bit(capEvents,j)for j in range(k)))
                    boundaries+=1
                    if k<L:
                        v=read(vpack,k);sg=bit(signBits,k);ip=M.h
                        assert bit(truth,k)==(bool(w[v])==sg) and bit(capEvents,k)==(v+1==width)
                        assert tuple(F[ip-1:ip+2])==((0,1,0)if sg else(0,1,1))
                        assert tuple(F[ip+2:ip+5])==(1,0,0)
                        assert tuple(F[ip+5:ip+5+3*v])==(1,0,0)*v
                        assert tuple(F[ip+5+3*v:ip+8+3*v])==(1,0,1)
                        for _ in range(R[k+1]-R[k]):M.step()
                        literals+=1
                for _ in range(3):M.step()
                if H[-1]:
                    assert K.states[M.s]==('fb',('verify',N.tok('outside',cap=int(P[-1]),seen=1)))
                    hits+=1
                else:
                    assert K.states[M.s]==('fb',('carry',));miss+=1
                rows+=M.t;fixtures+=1
print('actual beta-paid clause schedules',fixtures,'boundaries',boundaries,'literals',literals,'rows',rows,'satisfied clauses',hits,'rejected clauses',miss,flush=True)
# Exact finite ClauseMachine certificate across all hit/cap/sign
# choices, actual original state-label maps, and close rows.
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
cert_checks=0
def selected(s,a,tr,expected,mv,im):
    global cert_checks
    for w0,w1,w3,w4 in product(range(3),repeat=4):
        r=sc(s,a,(w0,w1,tr,w3,w4))
        assert val(raw[rowaddr(r):rowaddr(r)+b])==expected
        assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(2,8,5)]==[tr,mv,im]
        cert_checks+=1
def tok_macro(s,token,tr,final,mv,im):
    for k,bit in enumerate(N.bits(token,3)):
        a=bit+1;dst=K.row(s,a,(0,0,tr,0,0)).dest
        selected(s,a,tr,dst,mv if k==2 else 1,im if k==2 else 2);s=dst
    assert s==final
def vid(st):return K.ids[('fb',('verify',st))]
for hit,cap,pos in product((0,1),repeat=3):
    inside=vid(N.tok('inside',hit=hit,cap=cap,seen=1))
    first=vid(N.tok('first',pos,hit,cap,1))
    stroke=vid(N.tok('stroke',pos,hit,cap,1))
    tok_macro(inside,2 if pos else 3,2,first,1,2)
    tok_macro(first,4,2,stroke,2,2)
    for tr in (0,1):
        endhit=int(hit or tr==pos)
        capstate=vid(('cap',endhit,cap,1))
        tok_macro(stroke,4,tr,stroke,2,2)
        tok_macro(stroke,5,tr,capstate,2,2)
        for a,cval in product(range(4),range(3)):
            cnew=int(cap or cval==2)
            rewind=vid(N.rewind(0,endhit,cnew,1))
            selected(capstate,a,cval,rewind,0,1)
            dest=vid(N.tok('inside',hit=endhit,cap=cnew,seen=1))
            selected(rewind,a,0,rewind,0,1)
            selected(rewind,a,1,rewind,0,1)
            selected(rewind,a,2,dest,1,1)
    close=vid(N.tok('outside',cap=cap,seen=1)) if hit else K.ids[('fb',('carry',))]
    tok_macro(inside,1,2,close,1 if hit else 2,2 if hit else 1)
print('actual full finite ClauseMachine/Close certificate check rows',cert_checks,flush=True)
