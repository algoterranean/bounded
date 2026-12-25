"""G471 actual causal overwrite and observable quotient controls."""
import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,table,read_table,V
from complete406 import step,start,sym
from repeat414 import shorttrace

def rank(rows):
    piv={}
    for v in rows:
        while v:
            k=v.bit_length()-1
            if k not in piv:piv[k]=v;break
            v^=piv[k]
    return len(piv)

def causal_control():
    F=[cnf([[a*1],[b*2]]) for a,b in itertools.product((-1,1),repeat=2)]
    n=len(F[0]);q=n+2
    def rule(s,i,a,b):
        if i==3:return q+1,a,b,1,1,1,0
        # Actual last sign bit of unit x1 at physical coord6, unit x2 at coord21.
        w=i-1 if s==6 and i in (1,2) else (1 if s==22 else a)
        dj=2 if s==21 and i==2 else 1
        return min(s+1,q-1),w,b,2,dj,1,0
    e=table(q,rule);features=[];response=[]
    for f in F:
        z=shorttrace(e,f);old,new=z[22],z[23]
        assert old[0]==22 and old[1]==22
        x=old[4].get(0,0);H=int(old[2]==0);Y=new[4].get(0,0)
        assert x in (0,1) and Y==(x^(H*(x^1)))
        feat=(1,x,H,1-H);features.append(sum(v<<j for j,v in enumerate(feat)))
        response.append(Y)
    assert len(set(features))==4 and rank(features)==3
    augmented=[v|(Y<<4) for v,Y in zip(features,response)]
    assert rank(augmented)==4
    x=0
    for v in features:x^=v
    assert x==0 and sum(response)%2==1
    return len(F)

def actualrows(e,F,halt_only=False):
    q,rs=read_table(e);z=[start()];obs=[]
    for h in range((len(F)+2)**2):
        c=z[-1]
        if c[0]>=q:break
        s,x,j,k,A,B,out=c;sc=sym(F,x)
        row=rs[((s*4+sc)*3+A.get(j,0))*3+B.get(k,0)]
        new=step(q,rs,F,c);z.append(new)
        d,wa,wb,di,dj,dk,em=row
        obs.append((h,c,sc,di,em,'live' if d<q else 'yes' if d==q else 'no',new))
    if halt_only:assert z[-1][0]>=q
    return z,obs

def quotient(e,Fs,classfn,C):
    lookup={};records=[]
    for F in Fs:
        z,obs=actualrows(e,F)
        for h,c,sc,di,em,status,new in obs:
            k=(classfn(h,c),sc)
            val=(di,em,status,None if status!='live' else classfn(h+1,new))
            assert 0<=k[0]<C
            if k in lookup and lookup[k]!=val:return None,(k,lookup[k],val)
            lookup[k]=val;records.append((F,h,k,val))
    for cls,sc in itertools.product(range(C),range(4)):
        lookup.setdefault((cls,sc),(1,0,'no',None))
    return lookup,records

def transition(T,word,pos,cls):
    sc=sym(word,pos);di,em,status,d=T[cls,sc]
    return min(len(word)+1,max(0,pos+di-1)),('' if em==0 else str(em-1)),status,d

def direct(T,F,cls):
    pos=0;out='';obs=[]
    for h in range((len(F)+2)**2):
        new,s,status,d=transition(T,F,pos,cls);out+=s
        obs.append((pos,new,s,status));pos=new
        if status!='live':return status,out,obs
        cls=d
    return 'live',out,obs

def macro(T,base,suffix,cls):
    # Known actual suffix at portal, true right sentinel in same fixed target.
    G=base+suffix;n=len(base);Q=(len(G)+2)**2
    pos=0;out='';elapsed=0;ordinary=portals=0;status='live'
    while elapsed<Q and status=='live':
        if pos<=n:
            pos,s,status,d=transition(T,G,pos,cls);out+=s;elapsed+=1;ordinary+=1
            if status=='live':cls=d
            continue
        portals+=1
        # Static local finite suffix simulation (control recomputes, proof precomputes).
        seen=set()
        while pos>n and elapsed<Q and status=='live':
            key=(pos,cls)
            assert key not in seen  # these chosen finite controls halt/return
            seen.add(key)
            pos,s,status,d=transition(T,G,pos,cls);out+=s;elapsed+=1
            if status=='live':cls=d
    return status,out,elapsed,ordinary,portals

def compare(e,base,suffixes,classfn,C):
    G=[b+s for b,s in itertools.product(base,suffixes)]
    T,rec=quotient(e,G,classfn,C);assert T is not None
    compared=0;maxprofile=0;portals=0
    for b,s in itertools.product(base,suffixes):
        F=b+s;z,obs=actualrows(e,F,True)
        real=[(c[1],new[1],new[-1][len(c[-1]):],status) for h,c,sc,di,em,status,new in obs]
        res=direct(T,F,classfn(0,z[0]));assert res[2]==real
        mm=macro(T,b,s,classfn(0,z[0]))
        assert mm[:3]==(res[0],res[1],len(real))
        compared+=len(real);portals+=mm[-1]
        maxprofile=max(maxprofile,len({(x[0],x[2],x[3],tuple(sorted(x[4].items())),tuple(sorted(x[5].items()))) for x in z}))
    return compared,maxprofile,portals

base=[cnf([[1]]*8),cnf([[-1]]*8)]
suffixes=[cnf([[1,-1]]*10),cnf([[-1,1]]*10)]
# Constant work writes and head travel, observable success only on matching base.
E1=table(1,lambda s,i,a,b:(1,1,b,1,2,1,2) if i==3 else (0,1,b,2,2,1,0))
r1=compare(E1,base,suffixes,lambda h,c:0,1);assert r1[1]>100
# Actual return from true right wall, emit during both sweeps, write indefinitely.
E2=table(2,lambda s,i,a,b:((1,1,b,0,2,1,0) if i==3 else (0,1,b,2,2,1,int(i==2))) if s==0
         else ((3,1,b,1,2,1,0) if i==0 else (1,1,b,0,2,1,2 if i==2 else 0)))
r2=compare(E2,base,suffixes,lambda h,c:c[0],2);assert r2[1]>100 and r2[2]>0
bad,conflict=quotient(E2,[base[0]+suffixes[0]],lambda h,c:0,1);assert bad is None and conflict
# Old work configurations never repeat within Q, but visible quotient cycles and times out.
Eloop=table(1,lambda s,i,a,b:(0,1,b,1,2,1,2))
F=cnf([[1]]);z,obs=actualrows(Eloop,F)
T,_=quotient(Eloop,[F],lambda h,c:0,1);assert T is not None
status,out,oo=direct(T,F,0);assert status=='live' and len(oo)==(len(F)+2)**2
assert out==z[-1][-1] and len({(x[2],tuple(sorted(x[4].items()))) for x in z})==len(z)
print(f"passed {causal_control()} actual causal rows with affine rank obstruction, {r1[0]+r2[0]} actual quotient/native row comparisons, real profile maxima {r1[1]}/{r2[1]} vs quotient 1/2, {r1[2]+r2[2]} real suffix portal visits, actual clock-timeout loop {len(oo)} rows")
