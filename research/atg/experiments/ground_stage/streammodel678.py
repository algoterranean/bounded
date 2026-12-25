#!/usr/bin/env python3
"""R678 actual source AST dependency and finite native trie/snapshot checks."""
from check_stream606 import LIB, DEFS, table, read_table, cnf, V, pair, run, W, mark, prefix, sl, cnfcheck
from formation604 import fn as f,var as v,const as c
def refs(x):
    if isinstance(x,dict):
        return ({x['fun']} if 'fun' in x else set())|set().union(*(refs(t) for t in x.values()))
    if isinstance(x,list):return set().union(*(refs(t) for t in x))
    return set()
r={'Stream606'}; ds=[]
for d in LIB['symbols']:
    if d['name']=='Stream606':continue
    dep=refs(d['body']) if d['kind']=='term' else {d[k] for k in ('g','h0','h1','bound')}
    if r&dep:r.add(d['name']);ds.append((d['name'],d['kind']))
assert ds==[('Final606','term'),('Wshort606','term')]
e,p,y,z=map(v,'epyz')
h=DEFS['Stream606H0']['body']
assert h==f('Cap606',f('If606',f('Lt606',f('len',y),f('Time606',p)),f('Step606',e,p,z),z),f('Bound606',e,p))
assert DEFS['Stream606']['h0']==DEFS['Stream606']['h1']
assert DEFS['Final606']['body']==f('Stream606',e,p,f('SmallClock606',e,p))
# Direct actual trie; unlisted branches go to a permanent live self-loop.
def trie(entries,pad):
    prefixes={''}
    for F in entries:
        assert V(F,entries[F])
        prefixes.update(F[:i] for i in range(1,len(F)+1))
    # Initial separate state 0, root id 1.
    states={x:i+1 for i,x in enumerate(sorted(prefixes,key=lambda s:(len(s),s)))}
    nxt=1+len(states);chains={}
    for F,a in entries.items():
        ids=list(range(nxt,nxt+len(a)));nxt+=len(a);chains[F]=ids
    loop=nxt;q=loop+1+pad
    rules={}
    for F,s in states.items():
        rules[s]=F
    emit={}
    for F,ids in chains.items():
        for i,s in enumerate(ids):emit[s]=(ids[i+1] if i+1<len(ids) else q,int(entries[F][i])+1)
    def tr(s,i,a,b):
        if s==0 and i==0:return 1,a,b,2,1,1,0
        if s in emit:
            dest,app=emit[s];return dest,a,b,1,1,1,app
        if s in rules:
            pref=rules[s]
            if i in (1,2) and pref+str(i-1) in states:return states[pref+str(i-1)],a,b,2,1,1,0
            if i==3 and pref in entries:return (chains[pref][0] if chains[pref] else q),a,b,1,1,1,0
        return loop,a,b,1,1,1,0
    return table(q,tr)
samples=[('', ''),(cnf([[1]]),'1'),(cnf([[-1]]),'0'),(cnf([[1],[2]]),'11'),(cnf([[1],[1]]),'1')]
entries=dict(samples[:3])
cnt=0
for pad in (0,1,10,100):
    e=trie(entries,pad)
    assert read_table(e)
    for F,a in samples:
        ok,out,t=run(e,F)
        if F in entries:assert (ok,out,t)==(True,a,len(F)+2+len(a))
        else:assert not ok and out=='' and t==(len(F)+2)**2
        # Test exact snapshot offset shape and verifying output for arbitrary Good p.
        en,pn=mark(e),mark(pair(F,a));n=len(F);m=len(a);A=(en+pn+255).bit_length();b=2*A+4;C=(pn.bit_length()+2)**2
        q=prefix(en);OO=5*b+4*(C+1);aval=sum(int(bit)<<j for j,bit in enumerate(a))
        s=q+((n+1)<<b)+(m<<(4*b))+(aval<<OO)
        assert [sl(s,i*b,b) for i in range(5)]==[q,n+1,0,0,m]
        assert sl(s,5*b,4*(C+1))==0 and sl(s,OO+m,C-m)==0
        assert cnfcheck(sl(pn,n+1,n),n,sl(s,OO,m),m)
        assert s.bit_length()<=5*b+5*C+4<=(A*A+1)**2
        cnt+=1
print('R678: actual Stream606 has 2 composition descendants; common guarded Step/freeze AST exact; real native trie and packed accepting shape:',cnt,'checks.')
