from itertools import product
# All unlisted rows default-reject. The state names here are explicit native
# states; no incoming row metadata is stored beyond the two actual trits.
# Use base-three pairs indexed 0..7, both coordinates in 0..2 (0=blank).
TAGS={(g,b): ((2*g+b)//3, (2*g+b)%3) for g in range(4) for b in range(2)}
DECODE={tag:key for key,tag in TAGS.items()}
assert len(DECODE)==8 and all(0<=x<3 for pair in TAGS.values() for x in pair)

def run(word, policy, old=False):
    n=len(word); Q=(n+2)**2; inp='<'+word+'>'; i=0; w=(0,0)
    state=('scan',0); out=''; touched=set(); calls=0; route=None
    for t in range(1,Q+1):
        sym=inp[i]
        kind,g=state
        if kind=='scan':
            if (g==0 and sym=='<') or (1<=g<=6 and sym in '01'):
                i=min(i+1,n+1)
                if g==6:
                    route=2*int(sym); state=('gate',route)
                else: state=('scan',g+1)
            else: return False,out,t,touched,calls,route
        elif kind=='gate':
            assert w==(0,0)
            if sym=='1': i=min(i+1,n+1)
            elif sym=='>': return True,out+'1',t,touched,calls,route
            elif sym=='0':
                touched.add(g); calls+=1
                if old: state=('old',g)
                else: w=TAGS[(g,policy[g])]; state=('C',0)
            else: return False,out,t,touched,calls,route
        elif kind=='old':
            assert sym=='0' and w==(0,0)
            i=min(i+1,n+1); state=('gate',g^1)
        elif kind=='C':
            g,b=DECODE[w]; w=(0,0)
            i=min(i+b,n+1);state=('gate',g^1)
        else: raise AssertionError(state)
    return False,out,Q,touched,calls,route

policies=list(product((0,1),repeat=4))
checks=0
for n in range(11):
    for word in map(''.join,product('01',repeat=n)):
        old=run(word,(1,)*4,True)
        assert run(word,(1,)*4)[:3]==old[:3]
        for p in policies:
            acc,out,t,U,calls,route=run(word,p)
            assert len(U)<=2
            if route is not None: assert U <= {route,route+1}
            assert t<=(n+2)**2
            checks+=1
pos='010100101'; neg='011100101'
clauses=['000'+pos+neg+'001','000'+neg+pos+'001']
for route,c in enumerate(clauses):
    assert len(c)==24 and int(c[5])==route
    for k in range(1,21):
        word=c*k
        for p in policies:
            acc,out,t,U,calls,r=run(word,p)
            assert r==2*route and U <= {r,r+1}
            assert acc==bool(p[r] or p[r+1])
            if acc: assert out=='1' and t<=4*len(word)-16
            else: assert t==(len(word)+2)**2 and len(U)==2
            checks+=1
print('E243',checks)
# Check the finite scan abstraction itself, and a tag-forgetting variant.
from collections import deque

def local_with_scan_tags(forget=False):
    initial=(('scan',0),'<',(0,0),frozenset())
    queue=deque([initial]);seen={initial}
    def input_next(symbol, direction):
        if direction==0: return (symbol,)
        if direction==1: return ('>',) if symbol=='>' else ('0','1','>')
        return ('<',) if symbol=='<' else ('0','1','<')
    while queue:
        state,symbol,scan,U=queue.popleft(); kind,g=state
        actions=[]
        if kind=='scan' and scan==(0,0):
            if g==0 and symbol=='<': actions=[(('scan',1),1,(0,0))]
            elif 1<=g<=6 and symbol in '01':
                actions=[(('gate',2*int(symbol)) if g==6 else ('scan',g+1),1,(0,0))]
        elif kind=='gate' and scan==(0,0):
            if symbol=='1': actions=[(state,1,(0,0))]
            elif symbol=='0':
                U=U|{g}
                if len(U)>2: return False,len(seen)
                actions=[(('C',0),0,TAGS[(g,b)]) for b in (0,1)]
        elif kind=='C':
            keys=DECODE.values() if forget else [DECODE[scan]] if scan in DECODE else []
            actions=[(('gate',gate^1),b,(0,0)) for gate,b in keys]
        for dest,dr,ws in actions:
            for x in input_next(symbol,dr):
                nex=(dest,x,ws,U)
                if nex not in seen: seen.add(nex);queue.append(nex)
    return True,len(seen)
assert local_with_scan_tags()[0] and not local_with_scan_tags(True)[0]
print('E243 abstract',local_with_scan_tags(),local_with_scan_tags(True))
