"""Finite controls for frontier/D352 exact-clock event dispatcher, not row serialization."""
from pathlib import Path
import sys
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf, V, parse, run, table, read_table

def repair(e,F,A,R,stats):
    q,rows=read_table(e)
    tape=[0]+[int(v)+1 for v in F]+[3]
    n=len(F); deadline=(n+2)**2
    i=j=l=state=0; W={}; Z={}; output=''
    f=0; prefix=''; held=None; monitoring=True
    for t in range(1,deadline+1):
        scan=tape[i]
        if monitoring:
            if scan in (1,2) and i>f:
                assert i==f+1
                f=i; prefix+=str(scan-1)
                assert prefix==F[:f]
            if f>R or len(output)>R or t>(R+2)**2:
                if held is not None:return held,output,t
                monitoring=False
            elif scan==3:
                assert prefix==F
                try:
                    _,m=parse(prefix)
                    candidates=[a[:m] for a in A if V(prefix,a[:m]) and a[:m].startswith(output)]
                except ValueError:
                    candidates=[]
                if candidates and t+max(1,len(candidates[0])-len(output))-1<=deadline:
                    stats['patch']+=1
                    if held is not None:stats['held_patch']+=1
                    if t>n+2:stats['late_patch']+=1
                    return True,candidates[0],t+max(1,len(candidates[0])-len(output))-1
                if held is not None:return held,output,t
                monitoring=False
        if held is not None:
            if t>=(f+2)**2:return held,output,t
            i=min(n+1,i+1);continue
        row=((state*4+scan)*3+W.get(j,0))*3+Z.get(l,0)
        state,W[j],Z[l],di,dj,dl,x=rows[row]
        if x:output+=str(x-1)
        if state>=q:
            if monitoring and t<(f+2)**2 and len(output)<=R:
                held=state==q
                stats['held']+=1
                i=min(n+1,i+1)
                continue
            return state==q,output,t
        i=min(n+1,max(0,i+di-1));j=max(0,j+dj-1);l=max(0,l+dl-1)
    return False,output,deadline

rng=Random(352)
stats=dict(patch=0,held_patch=0,late_patch=0,held=0,tests=0,prior_success=0)
forms=['']+[cnf([[i],[-i,i]]) for i in (1,2,3)]
forms += [cnf([[rng.choice([-1,1])*rng.randint(1,4) for _ in range(3)] for _ in range(rng.randint(1,3))]) for _ in range(32)]
R=max(map(len,forms))
A=[''.join(str((b>>j)&1) if j<4 else '0' for j in range(R)) for b in range(16)]
# Immediate reject, accepting empty, and oscillating forward walk which first scans
# each cell, then retreats, then accesses successively later frontier positions.
def reject(s,i,a,b):return (2,0,0,1,1,1,0)
def accept(s,i,a,b):return (1,0,0,1,1,1,0)
# Left-boundary special state makes zig eventually leave first element.
def zig(s,i,a,b):
    if i==3:return (4,0,0,1,1,1,0)
    if i==0:return (1,0,0,2,1,1,0)
    return ((s+1)%3,0,0,0 if s==0 else 2,1,1,0)
tables=[table(1,reject),table(1,accept),table(3,zig)]
for _ in range(70):
    q=5
    rows={(s,i,a,b):(rng.randrange(q+2) if rng.random()<0.12 else rng.randrange(q),rng.randrange(3),rng.randrange(3),rng.choice([0,1,2,2,2]),rng.randrange(3),rng.randrange(3),rng.choice([0,0,0,1,2])) for s in range(q) for i in range(4) for a in range(3) for b in range(3)}
    tables.append(table(q,lambda s,i,a,b:rows[s,i,a,b]))
for e in tables:
    for F in forms:
        for cutoff in (R,R//2):
            repaired=repair(e,F,A,cutoff,stats)
            assert repaired[2]<=(len(F)+2)**2
            old=run(e,F)
            if old[0] and V(F,old[1]):
                stats['prior_success']+=1
                assert repaired[0] and V(F,repaired[1])
            stats['tests']+=1
print(stats)
assert stats['late_patch']>0 and stats['held_patch']>0
