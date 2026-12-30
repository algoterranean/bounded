"""Exact nested historical pack and source-history replay, finite-front census only."""
from pathlib import Path
import importlib.util,sys,itertools
C=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location("prev2694",C/"C2689_C2696/A2694/controls.py")
A=importlib.util.module_from_spec(spec);sys.modules[spec.name]=A;spec.loader.exec_module(A)
# Import canonical finite-front census routines only (avoid its own fixtures).
root=C/"C2689_C2696/ROOT2695/controls.py"
ctx={'__file__':str(root)}
exec(root.read_text().split('sat0=raw(')[0],ctx)
raw,frame,unframe=A.raw,A.frame,A.unframe
Q,N=A.Q,A.N
prev=A.prev
def bits(w):return bytes(w)
def row_wire(row):F,b,w=row;return frame([F,[b],w])
def pack_wire(rows,c):return frame([frame([row_wire(r) for r in rows]),c])
def pack_read(wire):
    body,c=unframe(wire);rs=[]
    for data in unframe(body):
        f,b,w=unframe(data)
        if len(b)!=1:raise ValueError('row mask')
        rs.append((f,b[0],w))
    return rs,c
def residual(Fs):return Fs[0] if len(Fs)==1 else raw(ctx['family']([prev.ordered_parse(F) for F in Fs]))
# Original historical Selector.project + familyInject, parser checks actual
# marked witness before projection, including singleton literal.
def lift(Fs,j,w):
    if len(Fs)==1:return w
    fs=[prev.ordered_parse(x) for x in Fs]
    def go(L,j,a):
        k=max(ctx['width'](L[0]),ctx['width'](ctx['family'](L[1:])))
        b=go(L[1:],j-1,a) if j else list(a)
        return b+[0]*(k-len(b))+[int(bool(j))]
    return bits(Q.mark(go(fs,j,list(w[:-1]))))
def project(Fs,w):
    assert Q.val(residual(Fs),w)
    if len(Fs)==1:return 0,w
    fs=[prev.ordered_parse(x) for x in Fs]
    def go(L,a):
        k=max(ctx['width'](L[0]),ctx['width'](ctx['family'](L[1:])))
        if not a[k]:return 0,a[:ctx['width'](L[0])]
        j,b=go(L[1:],a[:k]);return j+1,b
    j,b=go(fs,list(w[:-1]));return j,bits(Q.mark(b))
def valid_pack(R,n,C,wire):
    rows,c=pack_read(wire)
    if [f for f,b,w in rows]!=C:return None
    if any(not ctx['legal'](f) or (b and not Q.val(f,w)) for f,b,w in rows):return None
    U=[f for f,b,w in rows if not b]
    if U and not R(n,residual(U),c):return None
    return rows,c
def specialize(R,n,C,L,wire):
    v=valid_pack(R,n,C,wire)
    if v is None:return None
    rows,c=v
    try:projected=[next(r for r in rows if r[0]==f) for f in L]
    except StopIteration:return None
    return projected
# Fixed descriptor library: only actual fixed H and g history outputs are
# accepted. The test census uses finite code/front bounds, not full C_N.
m=3;d=2;n=(m+2)**d
sat0=raw([[-1]]);sat1=raw([[1]]);neg=raw([[]])
front=[ctx['constant'](sat0),ctx['constant'](sat1),ctx['constant'](neg)]
Crows=[r[3] for r in ctx['census'](n,front,max_seed=1,max_advice=0)]
assert Crows==[sat0,sat1,neg]
L=[neg,sat1,sat1]
G=prev.constant_table(frame(L));gd=3
# Relative-positive toy negative residual: R is deliberately a finite test
# fixture, not claimed GlobalSafe. Also separately test actual absolute ER.
rows=[(sat0,1,bits(Q.mark([0]))),(sat1,0,b''),(neg,0,b'')]
receipt=frame([A.num(n),[1,0,1]])
R=lambda N,F,c: N==n and F==residual([sat1,neg]) and c==receipt
wire=pack_wire(rows,receipt);hd=1
while (n+2)**hd<len(wire):hd+=1
H=prev.constant_table(wire)
gc=A.cert(G,gd,[1]*m);hc=A.cert(H,hd,[1]*n)
# Each guard row is actual original historical native search Cert; a
# different fixed menu recipe producing a genuine projected witness fails.
gw=prev.constant_table(Q.mark([0]));badw=lift([neg,sat1,sat1],1,bits(Q.mark([1])))
bw=prev.constant_table(badw)
def witness_at(j):return (gw,1,[]) if j==0 else (gw,2,[])
def bad_at(j):return (bw,2,[]) if j==0 else witness_at(j)
def guard(i,at):
    stages=[]
    for j in range(i+1):
        h,e,es=at(j);rs=[]
        for a in itertools.product(*(range((m+2)**x+1) for x in es)):
            rs.append(A.cert(h,e,A.h_input(m,a)))
        stages.append(frame(rs))
    return frame(stages)
F=residual(L)
def encode_descriptor(desc):
    g,dg,h,dh,e=desc
    return frame([frame([g,[1]*(dg-1)]),frame([h,[1]*(dh-1)]),[1]*(e-1)])
def decode_descriptor(w):
    g,h,e=unframe(w);ge,gd=unframe(g);he,hd=unframe(h)
    return ge,len(gd)+1,he,len(hd)+1,len(e)+1
def descriptor_at(i):
    if i<2:return G,gd,H,hd,d # fixed tested finite prelude
    try:return decode_descriptor(A.word_at(i-2))
    except (ValueError,TypeError):
        return b'',1,b'',1,1
def full_census(N):
    return [r[3] for r in ctx['census'](N)]
def finite_front(N):
    return [r[3] for r in ctx['census'](N,front,max_seed=1,max_advice=0)]
def checker(F,packed,at=witness_at,census_at=finite_front,R=R,desc_at=descriptor_at):
    try:
        ix,scale,gcert,hcert,prefix=unframe(packed);i=A.readnum(ix);stages=unframe(prefix)
        if len(stages)!=i+1 or scale!=bytes([1])*len(scale):return False
        N=len(scale);G,gd,H,hd,d=desc_at(i)
        if not prev.paid_power(m+2,d,N):return False
        # Fixed exterior scale/descriptor. Inputs are regenerated, never
        # accepted from receipt. Exact actual source history equations.
        L_=unframe(A.checkcert(G,gd,[1]*m,gcert));wire_=bits(A.checkcert(H,hd,[1]*N,hcert))
        C_=census_at(N)
        sub=specialize(R,N,C_,L_,wire_)
        if sub is None:return False
        U=[f for f,b,w in sub if not b]
        if not U or residual(U)!=F:return False
        for j,s in enumerate(stages):
            h,e,es=at(j);rs=unframe(s)
            for a,cert in zip(A.menu(m,es,len(rs)),rs):
                if Q.val(F,A.checkcert(h,e,A.h_input(m,a),cert)):return False
        return True
    except (ValueError,IndexError,TypeError,AssertionError):return False
desc=(G,gd,H,hd,d)
assert decode_descriptor(encode_descriptor(desc))==desc
# Test actual ordinal inverse on small malformed word and small exact
# descriptor separately; large physical descriptor ordinal has a huge
# numeric value (complete prefix is deliberately not generated for it).
for ds in [(b'',1,b'',1,1),(b'',2,b'\x00',1,3),(b'\x01',3,b'',2,4)]:
    assert descriptor_at(A.word_code(encode_descriptor(ds))+2)==ds
p=frame([A.num(1),[1]*n,gc,hc,guard(1,witness_at)])
assert checker(F,p)
assert not checker(F,frame([A.num(1),[1]*n,gc,hc,guard(1,bad_at)]),bad_at)
# Actual projected row witness lifts to original census residual.
trans=0
for j in (1,2):
    w=lift(L,j,bits(Q.mark([1])))
    k,a=project(L,w);assert k==j and Q.val(L[k],a)
    v=lift([sat1,neg],0,a);assert Q.val(residual([sat1,neg]),v);trans+=1
# Actual original ER certificate on genuinely UNSAT rows, same verifier.
erd,erp=ctx['residual_neg']([prev.ordered_parse(neg)])
assert erd==neg and A.check_er_native(erd,erp)
absrows=[(sat0,1,bits(Q.mark([0]))),(sat1,1,bits(Q.mark([1]))),(neg,0,b'')]
absR=lambda N,F,c:A.check_er_native(F,c)
assert specialize(absR,n,Crows,[neg,sat1,neg],pack_wire(absrows,erp))
assert specialize(absR,n,Crows,[raw([[2]])],pack_wire(absrows,erp)) is None
badrows=list(absrows);badrows[0]=(sat0,1,bits(Q.mark([1])))
assert specialize(absR,n,Crows,L,pack_wire(badrows,erp)) is None
ix,sc,g,h,gs=unframe(p);rejects=0
for packet in [frame([ix,sc[:-1],g,h,gs]),frame([ix,sc,g[:-1],h,gs]),
               frame([ix,sc,g,h[:-1],gs]),frame([ix,sc,g,h,frame(unframe(gs)[:-1])])]:
    assert not checker(F,packet);rejects+=1
assert not checker(sat1,p);rejects+=1
print('actual original pack rows',len(rows),'projected occurrence rows',len(L),'raw pack bits',len(wire),
      'native source histories',2,'complete guard histories',2,'paid native checker receipt bits',len(p))
print('native projected conflicts/lifts',trans,'genuine absolute ER bits',len(erp),'relative conflict guard rejected',
      'malformed unpaid wrong-formula packet rejects',rejects)
