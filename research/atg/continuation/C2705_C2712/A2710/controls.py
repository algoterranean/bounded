"""Original positive-mask wire, physical producer histories and prefix guard.
Finite-front controls only, no empirical ESCov/saturation assumption."""
from pathlib import Path
import itertools
C=Path(__file__).resolve().parents[2]
old=C/'C2697_C2704/A2702/controls.py'
# Exact source helpers, with actual corrected ConePack framing.
ctx={'__file__':str(old)}
exec(old.read_text().split('# Fixed descriptor library:')[0],ctx)
A,Q,prev=ctx['A'],ctx['Q'],ctx['prev']
raw,frame,unframe=ctx['raw'],ctx['frame'],ctx['unframe']
residual,lift,project=ctx['residual'],ctx['lift'],ctx['project']
row_wire=ctx['row_wire']
bits=lambda w:bytes(w)
def mask_wire(rows):return frame([row_wire(r) for r in rows])
def decode_mask(w):
    out=[]
    for r in unframe(w):
        f,b,v=unframe(r)
        if len(b)!=1:raise ValueError('mask bit')
        out.append((f,b[0],v))
    return out
def active(C,wire):
    try:
        rows=decode_mask(wire)
        if [f for f,b,w in rows]!=C:return None
        if any(not ctx['ctx']['legal'](f) or (b and not Q.val(f,w)) for f,b,w in rows):return None
        return rows
    except (ValueError,TypeError,IndexError):return None
def negatives(rows):return [f for f,b,w in rows if not b]
def missed(rows,i,w):return 0<=i<len(rows) and not rows[i][1] and Q.val(rows[i][0],w)
def to_residual(rows,i,w):
    F=rows[i][0];L=negatives(rows)
    return lift(L,L.index(F),w)
def from_residual(rows,w):
    L=negatives(rows);j,a=project(L,w);F=L[j]
    i=next(i for i,(f,b,_) in enumerate(rows) if f==F and not b)
    return i,a
N=6
sat=raw([[1]]);neg=raw([[]]);sat0=raw([[-1]])
# Native literal census finite front, multiple actual equal raws.
front=[ctx['ctx']['constant'](sat),ctx['ctx']['constant'](sat),ctx['ctx']['constant'](neg),ctx['ctx']['constant'](sat0)]
# N=6 too small to emit SAT raw (16 bits); choose N=16; exact unary
# producer clock 18^d. Keep source history compact relative to N.
N=16
census=lambda n:[r[3] for r in ctx['ctx']['census'](n,front,max_seed=1,max_advice=0)]
rows=[(sat,1,bits(Q.mark([1]))),(sat,0,b''),(neg,0,b''),(sat0,1,bits(Q.mark([0])))]
assert census(N)==[r[0] for r in rows]
wire=mask_wire(rows);assert active(census(N),wire)==rows
F=residual(negatives(rows))
a=bits(Q.mark([1]));assert missed(rows,1,a) and not missed(rows,0,a)
w=to_residual(rows,1,a);assert Q.val(F,w)
i,b=from_residual(rows,w);assert i==1 and missed(rows,i,b)
# All actual legal positive-mask profiles including marked-before-negative
# duplicate, checking both directions against unchanged Val and original
# Selector family. No requirement that chosen example is saturated.
np=0;nc=0
W=[bits(Q.mark([1])),bits(Q.mark([1])),None,bits(Q.mark([0]))]
for mask in itertools.product([0,1],repeat=4):
    if any(m and w is None for m,w in zip(mask,W)):continue
    prof=[(f,m,w if m else b'') for (f,_,_),m,w in zip(rows,mask,W)]
    assert active(census(N),mask_wire(prof))==prof;np+=1
    for j in range(4):
        if W[j] is not None and not mask[j]:
            u=to_residual(prof,j,W[j]);k,z=from_residual(prof,u)
            assert Q.val(residual(negatives(prof)),u) and missed(prof,k,z)
            nc+=1
# Actual fixed positive-mask supplier H physical history on unary N.
H=prev.constant_table(wire);d=1
while (N+2)**d<len(wire):d+=1
hc=A.cert(H,d,[1]*N)
assert bits(A.checkcert(H,d,[1]*N,hc))==wire
good=prev.constant_table(Q.mark([0]));bad=prev.constant_table(w)
# For this relative SAT-positive residual, good outputs a false witness;
# actual conflicting output rejected by complete native guard.
def at(j):return good,1,[]
def at_bad(j):return bad,1,[]
def guard(i,at):
    return frame([frame([A.cert(at(j)[0],at(j)[1],A.h_input(N,[]))]) for j in range(i+1)])
def checker(F,packet,at,source=(H,d)):
    try:
        ix,hist,guards=unframe(packet);i=A.readnum(ix);stages=unframe(guards)
        if len(stages)!=i+1:return False
        code,deg=source
        W=bits(A.checkcert(code,deg,[1]*N,hist))
        rs=active(census(N),W)
        if rs is None or not negatives(rs) or residual(negatives(rs))!=F:return False
        for j,stage in enumerate(stages):
            h,e,es=at(j);R=unframe(stage)
            for a,cert in zip(A.menu(N,es,len(R)),R):
                if Q.val(F,A.checkcert(h,e,A.h_input(N,a),cert)):return False
        return True
    except (ValueError,IndexError,TypeError,AssertionError):return False
assert not Q.val(F,Q.mark([0]))
gs=guard(0,at);packet=frame([A.num(0),hc,gs])
assert checker(F,packet,at)
assert not checker(F,frame([A.num(0),hc,guard(0,at_bad)]),at_bad)
assert not checker(sat,packet,at)
assert not checker(F,packet[:-1],at)
assert not checker(F,frame([A.num(1),hc,gs]),at)
assert not checker(F,frame([A.num(0),hc[:-1],gs]),at)
alter=list(rows);alter[0]=(sat,1,bits(Q.mark([0])))
assert active(census(N),mask_wire(alter)) is None
assert active(census(N),wire[:-1]) is None
assert active(census(N),mask_wire(rows[:-1])) is None
print('actual duplicate census rows',len(rows),'valid positive profiles',np,'native missed lifts/extractions',nc,
      'actual original raw mask bits',len(wire),'native supplier and guard histories',2,'raw indexed receipt bits',len(packet))
print('marked-before-missed duplicate projected to exact occurrence',i,
      'actual conflicting guard rejected, seven malformed/wrong source cases rejected')
# Finite support-gap witnesses, no approximation to asymptotic hardness.
# An active orbit with misses at 0,1,3 and next marked only at 20: scan
# windows of k+1 see no marked from a missed point; k=3 has a gap.
A0={0,1,3,20,21};M0={20,21}
gaps=[k for k in A0-M0 if not any(j in A0 for j in range(k+1,k+k+2))]
assert 3 in gaps
print('support gap observed at missed active points',gaps)
