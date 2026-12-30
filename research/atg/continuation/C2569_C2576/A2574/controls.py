"""Actual C1201 raw CNF bytes; source ROOT2567 toy local tableaux.
The compact reader uses only literal index arithmetic, not witness computation."""
from pathlib import Path
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2009_C2016/G2012"))
import outer as Q
sys.path.insert(0,str(C/"C2561_C2568/ROOT2567"))
import controls as root  # input module name collision script executes __main__ instead
N=Q.N

def augmented(F,V):
    return [[l for (v,b) in cl for l in [(v,b),(2*V-1-v,True)]] for cl in F]+[[(V+j,False)] for j in range(V)]

def pin_start(V,j):
    return j*(V+5)+j*(j-1)//2 # j*(j-1) even for nonnegative j

def lit_token(v,b,r):
    assert 0<=r<v+3
    return 2 if r==0 and b else 3 if r==0 else 5 if r==v+2 else 4

def token(m,T,cells,i):
    V=(1<<m)*(T+1)*cells
    nc=(1<<m)*cells*(1+8*T)
    pair=2*V+5; width=2+4*pair
    main=nc*width
    if i<main:
        c,r=divmod(i,width)
        if r==0:return 0
        if r==width-1:return 1
        slot,u=divmod(r-1,pair)
        v,b=root.read_literal(m,T,cells,c,slot)
        if u<v+3:return lit_token(v,b,u)
        return lit_token(2*V-1-v,True,u-v-3)
    i-=main
    assert i<pin_start(V,V)
    lo,hi=0,V
    while hi-lo>1:
        j=(lo+hi)//2
        if pin_start(V,j)<=i:lo=j
        else:hi=j
    r=i-pin_start(V,lo)
    v=V+lo
    if r==0:return 0
    if r==v+4:return 1
    return lit_token(v,False,r-1)

def bit(m,T,cells,pos):
    V=(1<<m)*(T+1)*cells
    nc=(1<<m)*cells*(1+8*T)
    rawtokens=nc*(2+4*(2*V+5))+pin_start(V,V)
    if pos==3*rawtokens:return 1 # physical marker
    if pos>3*rawtokens:return 0
    t,j=divmod(pos,3)
    return (token(m,T,cells,t)>>(2-j))&1

bits=pins=valid=wrong=0
for m,T,cells in [(1,1,2),(1,2,3),(2,1,2),(2,2,3),(3,2,3)]:
    V=(1<<m)*(T+1)*cells
    F=root.build_explicit(m,T,cells)
    G=augmented(F,V)
    f=Q.mark(N.encode_formula(G))
    assert len(f)==3*(len(F)*(2+4*(2*V+5))+pin_start(V,V))+1
    for i,b in enumerate(f):
        assert bit(m,T,cells,i)==b
        bits+=1
    for j in range(V):
        assert pin_start(V,j+1)-pin_start(V,j)==V+j+5
        pins+=1
    w=root.direct(m,T,cells)
    W=Q.mark(w+[False]*V)
    assert Q.val(f,W);valid+=1
    # Every dummy pinned false. Corrupt each pin and one terminal bit.
    for j in range(V):
        bad=W.copy();bad[V+j]=1
        assert not Q.val(f,bad);wrong+=1
    for x in range(1<<m):
        bad=W.copy();bad[(x*(T+1)+T)*cells]^=1
        assert not Q.val(f,bad);wrong+=1
print("Historical raw compact reader bit checks",bits)
print("Pin prefix intervals",pins,"native valid marked witnesses",valid,"native wrong witness rejections",wrong)
