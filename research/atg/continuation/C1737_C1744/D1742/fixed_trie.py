"""Exact fixed-q literal trie and PaperI decision packed wire layout."""
from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
s=importlib.util.spec_from_file_location("d1742fixture",p)
m=importlib.util.module_from_spec(s);sys.modules[s.name]=m;s.loader.exec_module(m)
N=m.N
def hot(n,i):
    assert 0<=i<n
    return tuple(int(j==i) for j in range(n))
def packed(q,n,T,path):
    assert len(path)==T+1
    rank=tuple(b for i in range(q+2) for b in N.bits(i,N.width(q)))
    wire=[]
    for s,h,heads,work in path:
        wire.extend(hot(q+2,s)); wire.extend(hot(n+2,h))
        for x in heads: wire.extend(hot(T+1,x))
        for tape in work:
            for x in tape:wire.extend(N.bits(x,2))
    result=rank+tuple(wire)+(1,)
    assert len(result)==(q+2)*N.width(q)+(T+1)*(q+2+n+2+15*(T+1))+1
    return result
class Fixed:
    def __init__(self,q):
        self.q=q;self.trie=[{}]; self.accept=set()
    def add(self,F):
        assert not m.allw(F)
        v=0
        for b in F[:-1]:
            if b not in self.trie[v]:
                assert len(self.trie)<self.q
                self.trie[v][b]=len(self.trie);self.trie.append({})
            v=self.trie[v][b]
        self.accept.add(v)
    def compile(self):
        q=self.q
        stay=(0,)*5+(1,)+(1,)*5;advance=(0,)*5+(2,)+(1,)*5
        def row(v,a):
            if a==0:return N.Row(0,advance)
            if a==3:return N.Row(q if v in self.accept else q+1,stay)
            if v>=len(self.trie) or a-1 not in self.trie[v]:return N.Row(q+1,stay)
            return N.Row(self.trie[v][a-1],advance)
        rows=tuple(row(v,a) for v in range(q) for a in range(4) for _ in range(243))
        E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
        def go(F):
            n=len(F)-1
            M=N.Machine(F[:-1],5,q,lambda v,a,w:rows[N.scan_index(v,a,w)])
            T=n+2;path=[];used=[]
            def snap():
                return (M.s,M.h,tuple(M.head),tuple(tuple(t.get(j,0) for j in range(T+1)) for t in M.tapes))
            path.append(snap())
            while M.s<q:
                a=N.read_input(M.F,M.h);w=tuple(t.get(h,0) for t,h in zip(M.tapes,M.head))
                used.append(N.scan_index(M.s,a,w));M.step();path.append(snap())
            elapsed=M.t
            while len(path)<T+1:path.append(snap())
            assert elapsed<=T
            return M.s==q,packed(q,n,T,path),tuple(used),elapsed
        return E,rows,go
def cnf(cs):return m.enc(tuple(cs))
a=cnf(((),));b=cnf((((0,1),),((0,0),)));c=cnf((((0,1),),((0,0),),((0,0),(0,1))));d=cnf((((0,1),),))
T=Fixed(64);known={};runs=stable=rows_checked=0;E0=None;prior_rows=None
for F in (a,b,a,c):
    T.add(F);E,rows,go=T.compile()
    if E0 is None:E0=E
    assert len(E)==len(E0) and E[:65]==E0[:65]
    for G in (a,b,c,d):
        yes,record,used,elapsed=go(G);runs+=1
        assert yes==(G in set(known)|{F})
        if G in known:
            old,oldused,oldelapsed=known[G]
            assert old==record and oldused==used and oldelapsed==elapsed;stable+=1
            assert all(prior_rows[i]==rows[i] for i in used);rows_checked+=len(used)
        if yes:known[G]=(record,used,elapsed)
    prior_rows=rows
assert any(x!=y for x,y in zip(E,E0))
print(dict(fresh_native_runs=runs,stable_full_packed_records=stable,stable_selected_transition_rows=rows_checked,fixed_states=T.q,used_states=len(T.trie),code_bits=len(E),max_record_bits=max(len(v[0]) for v in known.values())))
