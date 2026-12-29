from permit import *
# Delayed actual membership discoveries; no negative membership histories.
# True certs selected at sparse lengths, some unknown to bounded learner even
# when they are presented as current permit.
S=list(range(3,301,3))
events=[(n+17+(n%11)*6,n,(n&1,)) for n in S]
def kval(n):return n//9-(1 if n%17==0 else 0)
P=[n for n in S if permit(n,(n&1,),kval,events)]
H=[n for n in S if all(kval(n)>kval(s) for s in S if s<n)]
assert set(H)<=set(P)
# Eventually bounded invalid progress; every cert eventually discovered,
# can give more than one permit of same K before the earliest is found.
def bad(n):return min(3,n//10)
B=[n for n in S if permit(n,(n&1,),bad,events)]
assert B and max(B)<100
for n in B:
    t=next(t for t,s,a in events if s==n)
    for s in S:
        if s>n and s>=t and bad(s)<=bad(n):
            assert not permit(s,(s&1,),bad,events)
assert not permit(6,(1,),kval,events)
assert not permit(6,(0,),kval,events,True)
print('actual cert delayed permit controls',len(S),'true record highs',len(H),'valid permits',len(P),'bounded progress permits',len(B),flush=True)
# Actual current membership positive certificate physical Q for one permit.
n=P[0];F=enc([[(0,n&1)]]);a=(n&1,)
E,ep,u=compile_portfolio((a,));z,hit,t=run_portfolio(E,ep,u,(a,),F)
assert hit==a and Q.qcheck(E,u,F,Q.mark(a),z,ep) and permit(n,a,kval,events)
print('actual current membership acceptance Q',n,len(z),'steps',t,flush=True)

# Literal stage compiler, fixed reserved number of slots, exact time from
# occupied earliest hit or final negative slot. Import previous compiler.
sys.path.insert(0,str(cont/'C2345_C2352/Z2347'))
import stages
# Reuse exact public observer primitives (definitions only).
p=cont/'C2329_C2336/ROOT2335/control.py';exec(p.read_text().split('# Actual native constant public projection')[0])
p=cont/'C2337_C2344/Z2339/check.py';body=p.read_text();exec(body[body.index('def projected_row'):body.index('def source(target)')])
F1=enc([[(0,1)]]);F0=enc([[(0,0)]]);Fn=enc([[]])
def slot(bit,active):
    pat=tuple(Q.unmark(F1 if bit else F0))[:6]
    names=tuple(range(7))
    def step(s,a,w):
        if s==0:return 1,w,2,(1,1)
        if a!=pat[s-1]+1:return stages.MISS,(2,1),1,(2,2)
        if s==6:return (stages.Y if active else stages.MISS),(1,2),1,(2,2)
        return s+1,(1,1),2,(2,2)
    return names,step
# Fixed final negative slot; genuine current positive cert and permit
# checked above. Toy final test acts only on calibration raw keys, not
# an implementation of the old universal negative certificate checker.
def final(s,a,w):return stages.NO,w,1,(1,1)
ks=(1,1,1);controls=[];qbits=0;ops=direct=0
for active in (False,True):
    E,ep,u,ids=stages.compile_stages(ks,(slot(1,True),slot(0,active),((0,),final)))
    q=ep[0];d=len(Q.unmark(u));out=[]
    for F,w,full in ((F1,(1,),False),(F0,(0,),False),(Fn,None,True)):
        z,pre,yes,i,T=stages.native(E,ep,u,ids,F,ks,full,w)
        out.append((yes,i,T))
        if full:
            assert not yes and not Q.val(F,Q.mark(()))
            proj=project_actual(E,u,F,z);g=both(q,len(Q.unmark(F)),d,T,pre,yes,())
            assert expand(g)==proj
            for p in (4,8,9):
                x,c=evalgram(g,p);assert x==prodword(proj,p);ops+=c;direct+=len(z)
            qbits+=len(z)
            projected=proj
    controls.append((q,d,out,projected))
assert controls[0][:2]==controls[1][:2]
assert controls[0][2][0]==controls[1][2][0] # old YES stable
assert controls[0][2][2]==controls[1][2][2] and controls[0][3]==controls[1][3] # old NO unchanged
assert controls[0][2][1][0]==False and controls[1][2][1][0]==True
print('actual reserved slots terminal controls',[x[2] for x in controls],flush=True)
print('actual reserved final NO Q records',2,'bits',qbits,'ordered evals',6,'grammar multiplies',ops,'direct bits',direct,flush=True)
