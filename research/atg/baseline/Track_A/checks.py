"""Finite controls for Track A model v1. Run with Python 3.10+ and assertions enabled."""
from itertools import combinations, product
import json
if not __debug__:
    raise RuntimeError("Run without -O so assertions are checked.")
def word(x,w):
    if x < 0 or x >= 2**w: raise ValueError("field out of range")
    return format(x, f'0{w}b')
def cnf(clauses):
    def lit(i):
        if i == 0: raise ValueError()
        return ('010' if i>0 else '011')+'100'*abs(i)+'101'
    return ''.join('000'+''.join(lit(i) for i in C)+'001' for C in clauses)
def parse(F):
    if len(F)%3 or set(F)-set('01'): raise ValueError()
    fs=[]; cl=None; sign=0; index=0; mx=0
    for pos in range(0,len(F),3):
        tok=int(F[pos:pos+3],2)
        if cl is None:
            if tok: raise ValueError()
            cl=[]
        elif sign:
            if tok==4: index+=1
            elif tok==5 and index:
                cl.append(sign*index); mx=max(mx,index); sign=index=0
            else: raise ValueError()
        elif tok==1: fs.append(cl);cl=None
        elif tok in (2,3): sign=1 if tok==2 else -1
        else: raise ValueError()
    if cl is not None: raise ValueError()
    return fs,mx
def V(F,a):
    try: fs,mx=parse(F)
    except ValueError: return False
    return len(a)==mx and not set(a)-set("01") and all(
        any((a[abs(i)-1]=='1')==(i>0) for i in C) for C in fs)
def pair(F,a):return '1'*len(F)+'0'+F+a
def table(q,transition):
    w=(q+1).bit_length()
    chunks=['1'*q+'0']
    for state,i,a,b in product(range(q),range(4),range(3),range(3)):
        dest,*acts=transition(state,i,a,b)
        if len(acts)!=6:raise ValueError()
        chunks.append(word(dest,w)+''.join(word(x,2) for x in acts))
    return ''.join(chunks)
def read_table(e):
    if set(e)-set('01'):return None
    q=e.find('0')
    if q<1:return None
    w=(q+1).bit_length(); row=w+12
    if len(e)!=q+1+36*q*row:return None
    rules=[]
    for k in range(q+1,len(e),row):
        d=int(e[k:k+w],2)
        a=[int(e[j:j+2],2) for j in range(k+w,k+row,2)]
        if d>q+1 or 3 in a:return None
        rules.append((d,*a))
    return q,rules
def run(e,F):
    parsed=read_table(e)
    if not parsed:return False,'',0
    q,rules=parsed
    tape=[0]+[int(x)+1 for x in F]+[3]
    A={};B={};s=i=j=k=0;out=[]
    for step in range(1,(len(F)+2)**2+1):
        idx=((s*4+tape[i])*3+A.get(j,0))*3+B.get(k,0)
        s,A[j],B[k],di,dj,dk,x=rules[idx]
        i=min(len(tape)-1,max(0,i+di-1));j=max(0,j+dj-1);k=max(0,k+dk-1)
        if x:out.append(str(x-1))
        if s>=q:return s==q,''.join(out),step
    return False,''.join(out),step
def W(e,y):
    k=y.find('0')
    if k<0 or len(y)<2*k+1:return False
    F=y[k+1:2*k+1];a=y[2*k+1:]
    if not V(F,a):return False
    ok,b,_=run(e,F)
    return not(ok and V(F,b))
def native():
    F=cnf([[1]]); G=cnf([[-1]])
    assert F=="000010100101001" and len(F)==15
    assert V(F,'1') and V(G,'0') and not V(F,'11')
    assert V('','') and not V(cnf([[]]),'')
    assert not V('110','') and not V('000010101001','')
    def chain(q,act=0):
        return table(q,lambda s,i,a,b:(s+1,a,b,1,1,1,act))
    for q in (4,5):
        e=chain(q)
        assert run(e,'')==(q==4,'',4)
        assert W(e,'0')==(q==5)
    for act in (1,2):
        e=chain(1,act)
        assert len(e)==506
        assert W(e,pair(F,'1'))==(act==1)
        assert W(e,pair(G,'0'))==(act==2)
        assert not W(e,pair(F,'0'))
        assert not W(e,'1110')
    assert W('',pair(F,'1')) and not W(e,'')
    assert read_table(e+'0') is None and read_table(e[:-2]+'11') is None
    assert read_table(e[:2]+'11'+e[4:]) is None
    # Input head moves right twice. Write on A at cell 1 and B at cell 0, return to both.
    def walk(s,i,a,b):
        if s==0:return 1,0,0,2,2,0,0
        if s==1:return 2,1,2,2,1,1,0
        return (3 if (i,a,b)==(1,1,2) else 4),0,0,1,1,1,2
    assert run(table(3,walk),F)==(True,'1',3)
    return dict(unit=F,negative=G,valid_one_state_bits=len(e),deadline_on_empty=4)
def profile(weights,k):
    allv=(1<<k)-1
    cuts=[sum(a for s,a in weights.items() if s&x and s&(allv^x)) for x in range(allv+1)]
    obs=[sum(a for s,a in weights.items() if s&x) for x in range(allv+1)]
    inv={}
    for s in range(1,allv+1):
        a=sum((-1)**(s.bit_count()-x.bit_count())*(obs[allv]-obs[allv^x])
              for x in range(s+1) if x&s==x)
        if a:inv[s]=a
    assert inv==weights
    return cuts,obs
def geometry():
    pairs={x:1 for x in range(16) if x.bit_count()==2}
    triples={x:1 for x in range(16) if x.bit_count()==3}
    a,b=profile(pairs,4);c,d=profile(triples,4)
    assert a==c and b[-1]==6 and d[-1]==4
    shift=lambda w:{x<<4:v for x,v in w.items()}
    A,B=profile(pairs|shift(triples),8);C,D=profile(triples|shift(pairs),8)
    assert A==C and B[15]!=D[15] and B[-1]==D[-1]==10
    # Exhaust four-node labeled trees with positive edge weights.
    count=0
    for edges in combinations(combinations(range(4),2),3):
        def reachable(start,drop):
            seen={start}
            for _ in range(4):
                for e in edges:
                    if e!=drop and seen.intersection(e):seen.update(e)
            return seen
        if len(reachable(0,None))<4:continue
        def mask(vertices):return sum(1<<i for i in vertices)
        for w in product((1,2),repeat=3):
            for S in range(1,16):
                cut=sum(l for l,e in zip(w,edges) if (u:=mask(reachable(e[0],e)))&S and (15^u)&S)
                left=set(edges)
                while True:
                    leaves=[v for v in range(4) if not (S>>v)&1 and sum(v in e for e in left)==1]
                    if not leaves:break
                    left={e for e in left if leaves[0] not in e}
                assert cut==sum(l for l,e in zip(w,edges) if e in left)
                count+=1
    assert count==1920
    return dict(cut_profile=a,totals=[b[-1],d[-1]],swapped_equal_total=B[-1],
                projection_on_first_four=[B[15],D[15]],weighted_tree_tests=count)
def false_clause(formula, word):
    return next((clause for clause in formula
                 if not any(((word >> i) & 1) == bit for i, bit in clause)), None)

def repair(formula, start, target):
    current = start
    choices = []
    while (clause := false_clause(formula, current)) is not None:
        j = next(j for j, (i, bit) in enumerate(clause) if (target >> i) & 1 == bit)
        current ^= 1 << clause[j][0]
        choices.append(j)
        assert len(choices) <= (start ^ target).bit_count()
    number = sum(j * 3**i for i, j in enumerate(choices))
    replay = start
    for _ in choices:
        number, j = divmod(number, 3)
        replay ^= 1 << false_clause(formula, replay)[j][0]
    assert replay == current and false_clause(formula, replay) is None

def check_pure(formula, target):
    signs = [{b for c in formula for i, b in c if i == v} for v in range(3)]
    message = iter((target >> i) & 1 for i, s in enumerate(signs) if len(s) == 2)
    result = sum((next(message) if len(s) == 2 else int(1 in s)) << i
                 for i, s in enumerate(signs))
    assert false_clause(formula, result) is None

def repair_checks():
    clauses = [tuple(zip(indices, signs)) for r in range(1, 4)
               for indices in combinations(range(3), r)
               for signs in product(range(2), repeat=r)]
    forms = pure = paths = 0
    for size in range(1, 4):
        for formula in combinations(clauses, size):
            forms += 1
            for target in range(8):
                if false_clause(formula, target) is not None:
                    continue
                check_pure(formula, target)
                pure += 1
                for start in range(8):
                    repair(formula, start, target)
                    paths += 1
    assert (forms, pure, paths) == (2951, 9272, 74176)
    return dict(formulas=forms, pure=pure, repairs=paths)

if __name__=='__main__':
    print(json.dumps(dict(native=native(),geometry=geometry(),repair=repair_checks()),indent=2))
