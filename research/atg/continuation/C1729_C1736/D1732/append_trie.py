"""Actual literal raw accepting trie with append-stable nonterminal path view."""
from pathlib import Path
import importlib.util, sys
p=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
s=importlib.util.spec_from_file_location("d1732fixture",p)
m=importlib.util.module_from_spec(s);sys.modules[s.name]=m;s.loader.exec_module(m)
N=m.N
class Trie:
    def __init__(self): self.rows=[{}]; self.accept=set()
    def add(self,F):
        assert not m.allw(F)
        v=0
        for b in F[:-1]:
            if b not in self.rows[v]:
                self.rows[v][b]=len(self.rows); self.rows.append({})
            v=self.rows[v][b]
        self.accept.add(v)
    def compile(self):
        q=len(self.rows)
        stay=(0,)*5+(1,)+(1,)*5
        advance=(0,)*5+(2,)+(1,)*5
        def row(v,a):
            if a==0:return N.Row(0,advance)
            if a==3:return N.Row(q if v in self.accept else q+1,stay)
            if a-1 not in self.rows[v]:return N.Row(q+1,stay)
            return N.Row(self.rows[v][a-1],advance)
        rows=tuple(row(v,a) for v in range(q) for a in range(4) for _ in range(243))
        E=N.serialize(rows,q,5)
        assert N.parse(E,5)==(q,rows)
        def go(F):
            M=N.Machine(F[:-1],5,q,lambda v,a,w: rows[N.scan_index(v,a,w)])
            view=[]
            while M.s<q:
                view.append((M.s,M.h,tuple(M.head)))
                M.step()
            assert M.t<=len(F)+1
            return M.s==q,tuple(view),M.t
        return E,go
def cnf(cs):return m.enc(tuple(cs))
a=cnf(((),))
b=cnf((((0,1),),((0,0),)))
c=cnf((((0,1),),((0,0),),((0,0),(0,1))))
d=cnf((((0,1),),))
T=Trie()
old={}
runs=stable=0
for F in (a,b,a,c):
    T.add(F)
    E,go=T.compile()
    for G in (a,b,c,d):
        v,view,t=go(G);runs+=1
        assert v==(G in set(old)|{F})
        if G in old:
            assert old[G]==view;stable+=1
        if v:old[G]=view
print(dict(fresh_actual_runs=runs,stable_accepted_views=stable,final_code_bits=len(E),final_live_states=len(T.rows),accepted_keys=len(old)))
