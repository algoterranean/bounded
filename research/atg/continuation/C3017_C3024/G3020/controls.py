"""Full (not projected) visible witness multiplicity for native CRT root graphs."""
from pathlib import Path
import itertools,math,collections
p=Path(__file__).resolve().parents[2]/'C3009_C3016/G3012/controls.py'
ns={'__file__':str(p)}
exec(p.read_text().split('h=15\nV=3')[0],ns)
N,R,build,lle,bip,lift,signrows,edge_clauses,signvar,er,emit=(ns[k] for k in ('N','R','build','lle','bip','lift','signrows','edge_clauses','signvar','er','emit'))
def q_clauses(E,h,V,offset=0):
    L=h.bit_length()
    n=0
    for v in range(V):
        s=signvar(h,v,offset)
        for yes in (False,True):
            x=1 if yes else h-1
            q=(x*x-1)//h
            for j,b in enumerate(lle(q,L)):
                y=offset+2*L*v+L+j+1
                E.rup((-s if yes else s,y if b else -y));n+=1
    return n
def full_rows(h,V,edges):
    F,B=build(h,V,edges)
    # Header is exact actual source; guard clauses appended.
    b=bip(V,edges) is None;header=[[(0,not b),(0,b)]]
    return F,B,header+B.rows+signrows(h,V)
def trial(h,V,edges):
    F,B,rows=full_rows(h,V,edges)
    E=er(rows);cnt=q_clauses(E,h,V)
    print('one-copy q conditional RUP',h,V,cnt,'hints',E.stats['hints'],flush=True)
    return F,B,rows

def raw_stream(rows):
    # Literal historical 3-bit token grammar; stream avoids giant list
    # intermediates from unary variable names. Same byte encoding.
    tok=[bytes([(i>>2)&1,(i>>1)&1,i&1]) for i in range(6)]
    out=bytearray()
    for row in rows:
        out+=tok[0]
        for v,b in row:
            out+=tok[2 if b else 3];out+=tok[4]*(v+1);out+=tok[5]
        out+=tok[1]
    out.append(1);return bytes(out)
def full_proof(h,V,edges):
    F,B,rows0=full_rows(h,V,edges);W=B.n
    assert raw_stream(rows0[:-len(signrows(h,V))])==bytes(F)+bytes([1])
    rows=[]
    for i in range(3):
        rows.extend([[(v+i*W,b) for v,b in c] for c in rows0])
    n=3*W;pairs=list(itertools.combinations(range(3),2))
    # All W bits including actual quotient, constants and arithmetic gates,
    # not only root coordinates. Pairwise distinct explicit witnesses.
    for a,b in pairs:
        diffs=[]
        for j in range(W):
            x=a*W+j;y=b*W+j;z=n;n+=1;diffs.append(z)
            for aa,bb in itertools.product((False,True),repeat=2):
                rows.append([(x,not aa),(y,not bb),(z,aa^bb)])
        rows.append([(z,True) for z in diffs])
    E=er(rows)
    qtotal=0
    for i in range(3):
        qtotal+=q_clauses(E,h,V,i*W)
        edge_clauses(E,h,edges,i*W)
    for a,b in pairs:
        x,y=signvar(h,0,a*W),signvar(h,0,b*W)
        E.rup((x,y));E.rup((-x,-y))
    E.rup((1,));end=E.rup(())
    rec,last=R.expand(E,end);proof=R.encode_proof(rec,last)
    raw=raw_stream(rows)
    print('full three-copy built',h,V,'W',W,'raw',len(raw),'proof',len(proof),'RUP q',qtotal,'all hints',E.stats['hints'],flush=True)
    assert R.check_er_native(raw,proof)
    # Avoid repeating giant raw parse for tamper: use exact same parser
    # on truncated proof as a separately recorded control.
    assert not R.check_er_native(raw,proof[:-1])
    print('actual full-copy checker PASS/truncation reject',h,V,'records',len(rec),
          'resolution',sum(r[0]=='s' for r in rec),'weakening',sum(r[0]=='w' for r in rec),flush=True)
    # Two full ordinary visible witnesses are actual native Val; they
    # differ in sign and gate fields; exact count proof isn't vacuous.
    c=bip(V,edges);assert c is not None
    for flip in (0,1):
        x=tuple(1 if (v^flip) else h-1 for v in c);w=lift(B,h,x)
        assert N.raw_verify(F,w) and N.raw_verify(N.encode_formula(rows0),w)
    print('two concrete visible full witnesses verified',h,V,flush=True)

if __name__=='__main__':
    trial(15,2,[(0,1)])
    full_proof(3,2,[(0,1)])
    full_proof(15,1,[])
