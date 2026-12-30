# Small generic word/Cobham evaluation fixture. Program: succ(x), twice by composition,
# and recursive addition over word-prefix, with standard integer example states.
# Each node carries id, args, answer, refs. All refs must point strictly backwards.
def build(fid,args,trace):
    if fid==0: # successor
        ans=args[0]+1; refs=[]
    elif fid==1: # compose succ(succ(x))
        a=build(0,args,trace); b=build(0,(trace[a][2],),trace)
        ans=trace[b][2]; refs=[a,b]
    elif fid==2: # f(x,p), f(0,p)=p; f(x,p)=2 f(x//2,p)+(x%2)
        x,p=args
        if x==0: ans=p;refs=[]
        else:
            a=build(2,(x//2,p),trace)
            ans=2*trace[a][2]+x%2;refs=[a]
    else: raise ValueError
    trace.append((fid,args,ans,tuple(refs))); return len(trace)-1
def check(T,root,args):
    for k,(fid,ar,res,rs) in enumerate(T):
        if any(not isinstance(r,int) or r<0 or r>=k for r in rs):return False
        if fid==0:
            if len(ar)!=1 or rs or res!=ar[0]+1:return False
        elif fid==1:
            if len(ar)!=1 or len(rs)!=2:return False
            a,b=(T[r] for r in rs)
            if a[:2]!=(0,ar) or b[:2]!=(0,(a[2],)) or res!=b[2]:return False
        elif fid==2:
            if len(ar)!=2:return False
            x,p=ar
            if x<0 or p<0:return False
            if x==0:
                if rs or res!=p:return False
            else:
                if len(rs)!=1:return False
                a=T[rs[0]]
                if a[:2]!=(2,(x//2,p)) or res!=2*a[2]+x%2:return False
        else:return False
    return bool(T) and T[-1][:2]==(root,args)
def expected(fid,ar):
    if fid==0:return ar[0]+1
    if fid==1:return ar[0]+2
    x,p=ar; return (p<<x.bit_length())+x
runs=nodes=mutations=0
for x in range(128):
 for p in range(5):
    T=[];build(2,(x,p),T); assert check(T,2,(x,p))
    assert all(expected(fid,ar)==r for fid,ar,r,rs in T)
    assert len(T)==x.bit_length()+1
    runs+=1;nodes+=len(T)
    for i,(fid,ar,r,rs) in enumerate(T):
        C=T.copy();C[i]=(fid,ar,r^1,rs)
        assert not check(C,2,(x,p));mutations+=1
        if i>0:
            C=T.copy(); C[i]=(fid,ar,r,(i,))
            assert not check(C,2,(x,p));mutations+=1
for x in range(128):
    T=[];build(1,(x,),T);assert check(T,1,(x,))
    assert all(expected(fid,ar)==r for fid,ar,r,rs in T)
    runs+=1;nodes+=len(T)
print('verified generic evaluation fixtures',runs,'nodes',nodes,'rejected false/forward-reference mutations',mutations)
