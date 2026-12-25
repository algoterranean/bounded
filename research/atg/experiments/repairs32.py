"""Finite replication extracted from results/L/cycle33.md. Run with assertions enabled."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
import checks as v
from itertools import product
ct=0
for cls in [[[1],[-2,1]], [[-1,2],[2,-1]], [[-3,-1],[3,1]], [[4,2,-3]], [[-7,2],[1,-1]], [[-1,1]], [[1,-1],[2,3]]]:
    F=v.cnf(cls)
    for a in map(''.join,product('01',repeat=v.parse(F)[1])):
        if not v.V(F,a): continue
        for N in range(len(F)):
            l=3*(max(0,N-30)//3)
            G=F[:l]
            r=G[-3:]
            if G and r!='001':
                if r in ('010','011'): G+='100101'
                if r=='100': G+='101'
                G+=('010' if a[0]=='1' else '011')+'100101001'
            w=a[:v.parse(G)[1]]
            assert v.V(G,w) and l<=len(G)<=N and N+2-(l+1)<=33
            y=v.pair(G,w)
            assert format(int('1'+y[::-1],2),'b')[::-1]==y+'1'
            ct+=1
print(ct)
