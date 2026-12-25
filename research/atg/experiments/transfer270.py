# Native finite control examples; scan-level moves, no external per-token jumps.
def lit(i,s): return ('010' if s else '011')+'100'*i+'101'
def formula(i,j): return '000'+lit(i,1)+lit(j,0)+'001'
def verifies(i,j,w):
    return len(w)==max(i,j) and (w[i-1]=='1' or w[j-1]=='0')

def two_way(F,M):
    x='<'+F+'>'; n=len(F); p=0; state='right'; out=''; trace=[]
    for t in range(1,(n+2)**2+1):
        scan=x[p]; trace.append((state,p,(0,0),(0,0),len(out)))
        if state=='right':
            if scan=='>': state='left';p-=1
            else: p+=1
        elif state=='left':
            if scan=='<': out+='1';state=1
            else:p-=1
        else: out+='1';state+=1
        if len(out)==M:return True,out,t,trace
    return False,out,t,trace
F=formula(3,3);G=formula(4,3)
a,w,t,trace=two_way(F,3);b,z,t2,trace2=two_way(G,3)
assert a and b and verifies(3,3,w) and verifies(4,3,'1111') and not verifies(4,3,z)
assert t2==t+6 and z==w
# Check full crossing repeatability for the first 100 token at coordinates 7..9.
def visits(trace,p,q):
    out=[]; j=0
    while j<len(trace):
        if not p<=trace[j][1]<q:j+=1;continue
        k=j
        while k<len(trace) and p<=trace[k][1]<q:k+=1
        if k==len(trace):out.append(('term',j,k));break
        assert j>0
        left=trace[j-1][1]<p; exit_left=trace[k][1]<p
        out.append(('bounce' if left==exit_left else 'cross',j,k));j=k
    return out
V=visits(trace,7,10)
assert len(V)==2 and all(kind=='cross' and trace[j][0]==trace[k][0] and trace[j][2:]==trace[k][2:] for kind,j,k in V)
print('E270 two-way',t,t2)

# Define actual state names and transition rows for the finite parser.
# A prefix chain uses one finite state per raw bit to be consumed.
prefixes={'A':'000'+'010'+'100'*3, 'B':'011'+'100'*3, 'Z':'001'}
def parse_run(F):
    inp='<'+F+'>'; n=len(F); p=0; state=('start',0);out='';trace=[]
    for t in range(1,(n+2)**2+1):
        scan=inp[p];trace.append((state,p,(0,0),(0,0),len(out)))
        mode,k=state
        if mode=='start':
            if scan!='<':return False,out,t,trace
            p+=1;state=('A',0)
        elif mode in prefixes:
            target=prefixes[mode]
            if scan!=target[k]:return False,out,t,trace
            p+=1
            if k+1<len(target):state=(mode,k+1)
            elif mode=='Z':state=('finish',0)
            else:state=('loop'+mode,0)
        elif mode in ('loopA','loopB'):
            if k==0 and scan=='1':p+=1;state=(mode,1)
            elif k==1 and scan=='0':p+=1;state=(mode,2)
            elif k==2 and scan=='0':p+=1;state=(mode,0);out+='1'
            elif k==2 and scan=='1':p+=1;state=('B' if mode=='loopA' else 'Z',0)
            else:return False,out,t,trace
        elif mode=='finish':
            if scan!='>':return False,out,t,trace
            out+='1'
            if k==1:return True,out,t,trace
            state=('finish',1)
        else:raise AssertionError(state)
    return False,out,t,trace
F=formula(4,4);G1=formula(5,4);G2=formula(4,5);H=formula(5,3)
a,w,t,trace=parse_run(F)
b,z,t1,_=parse_run(G1);c,z2,t2,_=parse_run(G2);d,y,t3,_=parse_run(H)
assert a and verifies(4,4,w) and b and verifies(5,4,z) and c and verifies(4,5,z2)
assert len(H)==len(F) and d and t3==t and len(y)==4 and verifies(5,3,'11111') and not verifies(5,3,y)
# Last stroke in each literal occupies the chosen removable/repeatable block.
A=(16,19); B=(34,37)
for p,q in (A,B):
    assert F[p-1:q-1]=='100'
    V=visits(trace,p,q); assert len(V)==1 and V[0][0]=='cross'
    _,j,k=V[0];assert trace[j][0]==trace[k][0] and trace[j][2:4]==trace[k][2:4] and trace[k][4]-trace[j][4]==1
print('E270 compensated',t,t1,t2,t3,w,z,z2,y)
