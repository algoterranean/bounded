"""Actual fixed-clock labeled board selector and exact small board hardwire."""
from pathlib import Path
import sys
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2009_C2016'/'G2012'))
import outer as O
N=O.N

def raw(f):return tuple(N.encode_formula([list(c)for c in f]))
def vars(f):return sorted({v for c in f for v,b in c})
def restrict(f,v,b):
    return tuple(tuple((u,a)for u,a in c if u!=v)for c in f if (v,b)not in c)
def children(f):
    v=vars(f)[0]
    return restrict(f,v,0),restrict(f,v,1)
def truth(f):
    F=raw(f);width=max(vars(f),default=-1)+1
    for a in product((0,1),repeat=width):
        if N.raw_verify(F,a):return True,a
    return False,None

def status(f,ep,k):
    E,q,rows=ep;F=raw(f)
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    M.run((len(F)+2)**k)
    return None if M.s<q else M.s==q

def timeout(f):return ('timeout',f)
def leaf(f):return ('leaf',f)
def split(f):return ('split',f)
def checked(z,ep,k):
    tag,f=z;s=status(f,ep,k)
    if tag=='timeout':return s is None
    if tag=='leaf':return not vars(f)and s is not None and s!=truth(f)[0]
    if tag=='split':
        if not vars(f)or s is None:return False
        a,b=[status(g,ep,k)for g in children(f)]
        return a is not None and b is not None and s!=(a or b)
    return False

def from_board(board,ep,k):
    """Board rows (formula,label,actual YES witness or None).
    Returns actual locally verified fault, or None if all rows match."""
    for f,y,w in board:
        s=status(f,ep,k)
        if s is None:return timeout(f)
        if s==y:continue
        if y:
            assert N.raw_verify(raw(f),w)
            while vars(f):
                v=vars(f)[0];ch=children(f);a,b=[status(g,ep,k)for g in ch]
                if a is None:return timeout(ch[0])
                if b is None:return timeout(ch[1])
                if not s and (a or b):return split(f)
                f=ch[w[v]];s=(a,b)[w[v]]
                assert s is False
            return leaf(f)
        else:
            # Negative label used only as advice; actual fault checked.
            # For correctness of a covered row the label must really be true.
            while vars(f):
                ch=children(f);a,b=[status(g,ep,k)for g in ch]
                if a is None:return timeout(ch[0])
                if b is None:return timeout(ch[1])
                if not (a or b):return split(f)
                f=ch[0 if a else 1];s=True
            return leaf(f)
    return None

def trie_machine(positive_words):
    """One physical code accepts exactly these explicit raw words.
    Needs 1 start + root + at most total positive raw bitlength states."""
    P=[{}];accept=set()
    for F in positive_words:
        v=0
        for b in F:
            if b not in P[v]:P[v][b]=len(P);P.append({})
            v=P[v][b]
        accept.add(v)
    q=len(P)+1;rows=[]
    for s in range(q):
        for a in range(4):
            if s==0:d=1 if a==0 else q+1;move=2 if a==0 else 1
            elif a==3:d=q if s-1 in accept else q+1;move=1
            elif a in (1,2)and a-1 in P[s-1]:d=1+P[s-1][a-1];move=2
            else:d=q+1;move=1
            rows.extend([N.Row(d,(0,)*5+(move,)+(1,)*5)]*(3**5))
    E=N.serialize(rows,q,5)
    assert len(E)==q+2+972*q*(N.width(q)+22)
    assert N.parse(E,5)==(q,tuple(rows))
    return E,q,rows

def const_machine(delay,yes):
    q=delay
    rows=[N.Row(s+1 if s+1<q else q if yes else q+1,(0,)*5+(1,)*6)
          for s in range(q)for _ in range(972)]
    return N.serialize(rows,q,5),q,rows
