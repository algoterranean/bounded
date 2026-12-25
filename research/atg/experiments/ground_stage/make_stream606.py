#!/usr/bin/env python3
"""R606 exact Def2.2 formation schedule for a packed W_short implementation.
Formation only: guarded recursion equations are not yet a checked universal
proof of progress/semantic agreement. All operations are formed from L604 base.
"""
import json,copy
from pathlib import Path
from formation604 import formation,canonical
HERE=Path(__file__).resolve().parent
lib=json.loads((HERE/'formation604_library.json').read_text());syms=lib['symbols']
def v(x):return {'var':x}
def c(x):return {'const':x}
def f(name,*args):return {'fun':name,'args':list(args)} if args else c(name)
Z=c('0');O=f('S',Z);T=f('S',O)
def num(n):
    if n==0:return Z
    if n==1:return O
    a=f('mul',T,num(n//2));return f('S',a) if n%2 else a
S=lambda a:f('S',a);add=lambda a,b:f('add',a,b);mul=lambda a,b:f('mul',a,b);msp=lambda a,b:f('msp',a,b);L=lambda a:f('len',a);sm=lambda a,b:f('smash',a,b)
def normalize(expr,ps):
    if 'var' in expr:return ('v',ps.index(expr['var']))
    if 'const' in expr:return ('c',expr['const'])
    return (expr['fun'],tuple(normalize(a,ps) for a in expr['args']))
seen={};aliases={}
for d in syms:
    if d['kind']=='term':seen[('term',len(d['params']),normalize(d['body'],d['params']))]=d['name']
    else:seen[('rec',len(d['params']),d['g'],d['h0'],d['h1'],d['bound'])]=d['name']
def term(name,ps,body):
    a=[v(p) for p in ps];body=body(*a) if callable(body) else body;key=('term',len(ps),normalize(body,ps))
    if key in seen:aliases[name]=seen[key];return lambda *x:f(seen[key],*x)
    syms.append({'name':name,'kind':'term','params':ps,'body':body});seen[key]=name
    return lambda *x:f(name,*x)
def rec(name,ps,g,h0,h1,bound):
    def helper(suf,params,expr):return term(name+suf,params,expr)(*[v(p) for p in params]).get('fun',term(name+suf,params,expr)(*[v(p) for p in params]).get('const'))
    gn=helper('G',ps,g);h0n=helper('H0',ps+['y','z'],h0);h1n=helper('H1',ps+['y','z'],h1);bn=helper('B',ps+['y'],bound)
    key=('rec',len(ps),gn,h0n,h1n,bn)
    if key in seen:aliases[name]=seen[key];return lambda *x:f(seen[key],*x)
    syms.append({'name':name,'kind':'rec','params':ps,'g':gn,'h0':h0n,'h1':h1n,'bound':bn});seen[key]=name;return lambda *x:f(name,*x)
# Elementary numeric tests. Bit598 is L604's actual formed LSB(msp).
Bit=lambda x,i:f('Bit598',x,i)
NRec=rec('ZeroRec606',['d'],lambda d:O,lambda d,y,z:Z,lambda d,y,z:Z,lambda d,y:O)
Not=term('Not606',['x'],lambda x:NRec(Z,x))
If=term('If606',['c','a','b'],lambda c,a,b:add(mul(c,a),mul(Not(c),b)))
And=lambda x,y:mul(x,y)
Or=term('Or606',['a','b'],lambda a,b:Not(mul(Not(a),Not(b))))
# Equality and comparison via highest differing bit (low-to-high index scan).
LEstep=lambda x,k,y,z:If(Bit(x,L(y)),If(Bit(k,L(y)),z,Z),If(Bit(k,L(y)),O,z))
LErec=rec('LErec606',['x','k'],lambda x,k:O,LEstep,LEstep,lambda x,k,y:O)
LE=term('LE606',['x','k'],lambda x,k:LErec(x,k,S(add(x,k))))
Eq=term('Eq606',['x','k'],lambda x,k:mul(LE(x,k),LE(k,x)))
Lt=term('Lt606',['x','k'],lambda x,k:Not(LE(k,x)))
Cap=term('Cap606',['x','b'],lambda x,b:If(LE(x,b),x,b))
# Pred even guard discharged by its own one-step predecessor invariant.
PredRec=rec('PredRec606',['d'],lambda d:Z,lambda d,y,z:S(mul(T,z)),lambda d,y,z:mul(T,y),lambda d,y:y)
Pred=term('Pred606',['x'],lambda x:PredRec(Z,x))
substep=lambda x,k,y,z:If(Lt(L(y),k),Pred(z),z)
SubRec=rec('SubRec606',['x','k'],lambda x,k:x,substep,substep,lambda x,k,y:x)
Sub=lambda x,k,clk:SubRec(x,k,clk)
# Width/clock and universal magnitude bound. 'w' term len(a) as in report.
AA=term('ASeed606',['e','p'],lambda e,p:add(add(e,p),num(255)))
WW=term('Width606',['e','p'],lambda e,p:L(AA(e,p)))
SC=term('SmallClock606',['e','p'],lambda e,p:sm(AA(e,p),AA(e,p)))
WC=term('WorkClock606',['e','p'],lambda e,p:sm(SC(e,p),num(65535)))
BB=term('Bound606',['e','p'],lambda e,p:sm(SC(e,p),SC(e,p)))
# Generic bounded bit packing folds parameterized by cap and actual clock.
ps=['k','cap']; powstep=lambda k,cap,y,z:Cap(If(Lt(L(y),k),mul(T,z),z),cap)
PowRec=rec('PowRec606',ps,lambda k,cap:Cap(O,cap),powstep,powstep,lambda k,cap,y:cap)
Pow=lambda k,cap,clk:PowRec(k,cap,clk)
lowstep=lambda x,k,cap,clk,y,z:Cap(If(Lt(L(y),k),add(z,mul(Bit(x,L(y)),Pow(L(y),cap,clk))),z),cap)
LowRec=rec('LowRec606',['x','k','cap','clk'],lambda *xs:Z,lowstep,lowstep,lambda x,k,cap,clk,y:cap)
Low=lambda x,k,cap,clk:LowRec(x,k,cap,clk,clk)
Slice=term('Slice606',['x','o','k','cap','clk'],lambda x,o,k,cap,clk:Low(msp(x,o),k,cap,clk))
Replace=term('Replace606',['x','o','k','a','cap','clk'],lambda x,o,k,a,cap,clk:Cap(add(add(Low(x,o,cap,clk),mul(Pow(o,cap,clk),Low(a,k,cap,clk))),mul(Pow(add(o,k),cap,clk),msp(x,add(o,k)))),cap))
bestep=lambda x,o,k,cap,y,z:Cap(If(Lt(L(y),k),add(mul(T,z),Bit(x,add(o,L(y)))),z),cap)
BERec=rec('BERec606',['x','o','k','cap'],lambda *xs:Z,bestep,bestep,lambda x,o,k,cap,y:cap)
BE=lambda x,o,k,cap,clk:BERec(x,o,k,cap,clk)
# Marked prefix and structural pair/table sizes (all numeric positions).
pstep=lambda x,y,z:If(And(Eq(z,L(y)),And(Lt(S(L(y)),L(x)),Bit(x,L(y)))),S(z),z)
PRec=rec('PrefixRec606',['x'],lambda x:Z,pstep,pstep,lambda x,y:L(x))
Prefix=term('Prefix606',['x'],lambda x:PRec(x,x))
Raw=term('RawLen606',['x'],lambda x:Pred(L(x)))
PairOK=term('PairShape606',['p'],lambda p:And(Not(Not(p)),And(Lt(Prefix(p),Raw(p)),LE(S(mul(T,Prefix(p))),Raw(p)))))
N=term('N606',['p'],lambda p:If(PairOK(p),Prefix(p),Z))
Q=term('Q606',['e'],lambda e:If(And(Not(Not(Prefix(e))),Lt(Prefix(e),Raw(e))),Prefix(e),O))
FieldW=lambda e:L(S(Q(e)))
# e,p parameterization avoids giant term duplication throughout.
Fbits=term('Formula606',['e','p'],lambda e,p:Slice(p,S(N(p)),N(p),BB(e,p),WC(e,p)))
ALen=term('AssignLen606',['e','p'],lambda e,p:Sub(Raw(p),S(mul(T,N(p))),WC(e,p)))
Abits=term('Assignment606',['e','p'],lambda e,p:Slice(p,S(mul(T,N(p))),ALen(e,p),BB(e,p),WC(e,p)))
ROW=term('RowOffset606',['e','j'],lambda e,j:add(S(Q(e)),mul(j,add(FieldW(e),num(12)))))
Dest=term('Dest606',['e','p','j'],lambda e,p,j:BE(e,ROW(e,j),FieldW(e),BB(e,p),WC(e,p)))
Action=term('Action606',['e','p','j','k'],lambda e,p,j,k:BE(e,add(add(ROW(e,j),FieldW(e)),mul(T,k)),T,BB(e,p),WC(e,p)))
def all_and(xs):
    z=O
    for x in xs:z=And(z,x)
    return z
def all_or(xs):
    z=Z
    for x in xs:z=Or(z,x)
    return z
RowOK=term('RowOK606',['e','p','j'],lambda e,p,j:all_and([LE(Dest(e,p,j),S(Q(e)))]+[LE(Action(e,p,j,num(k)),T) for k in range(6)]))
vrstep=lambda e,p,y,z:If(Lt(L(y),mul(num(36),Q(e))),And(z,RowOK(e,p,L(y))),z)
VRec=rec('ValidRec606',['e','p'],lambda e,p:O,vrstep,vrstep,lambda e,p,y:O)
Valid=term('Valid606',['e','p'],lambda e,p:all_and([Not(Not(e)),Not(Not(Prefix(e))),Lt(Prefix(e),Raw(e)),Eq(Raw(e),add(S(Q(e)),mul(mul(num(36),Q(e)),add(FieldW(e),num(12))))),VRec(e,p,WC(e,p))]))
# CNF token scan state: fields fixed width Bwid, for phase, sign, index,max,clause,conj,ok,consumed.
BW=term('FieldWidth606',['e','p'],lambda e,p:add(mul(T,WW(e,p)),num(4)))
def fld(e,p,s,k):return Slice(s,mul(num(k),BW(e,p)),BW(e,p),BB(e,p),WC(e,p))
def wr(e,p,s,k,a):return Replace(s,mul(num(k),BW(e,p)),BW(e,p),a,BB(e,p),WC(e,p))
# local field helper functions avoid literal exponential AST substitution.
CF=[term('CnfField606_'+str(k),['e','p','s'],lambda e,p,s,k=k:fld(e,p,s,k)) for k in range(8)]
def pack_fields(e,p,vals):
    out=Z
    for k,x in enumerate(vals):out=add(out,mul(x,Pow(mul(num(k),BW(e,p)),BB(e,p),WC(e,p))))
    return Cap(out,BB(e,p))
CInit=term('CnfInit606',['e','p','raw','n','ans','al'],lambda e,p,raw,n,ans,al:pack_fields(e,p,[Z,Z,Z,Z,Z,O,O,Z]))
# Phase 0 outside,1 between literals,2 requires first stroke,3 has stroke(s).
# Invalid token sets ok=0 forever; still consume fixed token schedule.
Token=term('Token606',['e','p','raw','i'],lambda e,p,raw,i:BE(raw,mul(num(3),i),num(3),BB(e,p),WC(e,p)))
def cases(e,p,ans,al,s,t):
    ph,sign,idx,mx,cl,co,ok,cons=[k(e,p,s) for k in CF]
    flags=[And(Eq(ph,Z),Eq(t,Z)),And(Eq(ph,O),Eq(t,O)),And(Eq(ph,O),Eq(t,T)),And(Eq(ph,O),Eq(t,num(3))),And(Eq(ph,T),Eq(t,num(4))),And(Eq(ph,num(3)),Eq(t,num(4))),And(Eq(ph,num(3)),Eq(t,num(5)))]
    op,close,pos,neg,first,more,end=flags
    literal=And(LE(idx,al),Eq(Bit(ans,Pred(idx)),sign))
    # sign 1 positive; sign 0 negative. Token 010/011 chosen above.
    newph=If(op,O,If(close,Z,If(Or(pos,neg),T,If(Or(first,more),num(3),If(end,O,ph)))))
    newsg=If(pos,O,If(neg,Z,sign));newidx=If(Or(pos,neg),Z,If(first,O,If(more,S(idx),If(end,Z,idx))))
    newmx=If(And(end,Lt(mx,idx)),idx,mx);newcl=If(op,Z,If(end,Or(cl,literal),cl));newco=If(close,And(co,cl),co)
    return pack_fields(e,p,[newph,newsg,newidx,newmx,newcl,newco,And(ok,all_or(flags)),add(cons,num(3))])
CStep=term('CnfStep606',['e','p','ans','al','s','tok'],cases)
csstep=lambda e,p,raw,n,ans,al,y,z:If(Lt(add(mul(num(3),L(y)),T),n),CStep(e,p,ans,al,z,Token(e,p,raw,L(y))),z)
CRec=rec('CnfRec606',['e','p','raw','n','ans','al'],CInit,csstep,csstep,lambda e,p,raw,n,ans,al,y:BB(e,p))
CFinal=term('CnfFinal606',['e','p','raw','n','ans','al'],lambda e,p,raw,n,ans,al:CRec(e,p,raw,n,ans,al,WC(e,p)))
CCheck=term('CnfCheck606',['e','p','raw','n','ans','al','s'],lambda e,p,raw,n,ans,al,s:all_and([CF[6](e,p,s),CF[5](e,p,s),Eq(CF[0](e,p,s),Z),Eq(CF[3](e,p,s),al),Eq(CF[7](e,p,s),n)]))
V=term('Verify606',['e','p','raw','n','ans','al'],lambda e,p,raw,n,ans,al:CCheck(e,p,raw,n,ans,al,CFinal(e,p,raw,n,ans,al)))
Good=term('Good606',['e','p'],lambda e,p:And(PairOK(p),V(e,p,Fbits(e,p),N(p),Abits(e,p),ALen(e,p))))
# Snapshot layout. C=capacity (|p|+2)^2; exact T=(N(p)+2)^2.
Capacity=term('Capacity606',['p'],lambda p:mul(add(L(p),T),add(L(p),T)))
Time=term('Time606',['p'],lambda p:mul(add(N(p),T),add(N(p),T)))
SF=[term('SnapshotField606_'+str(k),['e','p','s'],lambda e,p,s,k=k:fld(e,p,s,k)) for k in range(5)]
AO=term('AOffset606',['e','p','j'],lambda e,p,j:add(mul(num(5),BW(e,p)),mul(T,j)))
BO=term('BOffset606',['e','p','j'],lambda e,p,j:add(AO(e,p,S(Capacity(p))),mul(T,j)))
OO=term('OOffset606',['e','p','j'],lambda e,p,j:add(BO(e,p,S(Capacity(p))),j))
Input=term('InputSymbol606',['e','p','s'],lambda e,p,s:If(Eq(SF[1](e,p,s),Z),Z,If(Eq(SF[1](e,p,s),S(N(p))),num(3),S(Bit(Fbits(e,p),Pred(SF[1](e,p,s)))))))
ReadA=term('ReadA606',['e','p','s'],lambda e,p,s:Slice(s,AO(e,p,SF[2](e,p,s)),T,BB(e,p),WC(e,p)))
ReadB=term('ReadB606',['e','p','s'],lambda e,p,s:Slice(s,BO(e,p,SF[3](e,p,s)),T,BB(e,p),WC(e,p)))
RowIndex=term('RowIndex606',['e','p','s'],lambda e,p,s:add(mul(add(mul(add(mul(SF[0](e,p,s),num(4)),Input(e,p,s)),num(3)),ReadA(e,p,s)),num(3)),ReadB(e,p,s)))
Move=term('Move606',['x','d'],lambda x,d:If(Eq(d,Z),Pred(x),If(Eq(d,T),S(x),x)))
Min=term('Min606',['x','k'],lambda x,k:Cap(x,k))
# Compute all row outputs from original s. Update fields in sequence but never consult modified row for choosing actions.
SAct=[term('SnapshotAction606_'+str(k),['e','p','s'],lambda e,p,s,k=k:Action(e,p,RowIndex(e,p,s),num(k))) for k in range(6)]
SWriteA=term('SWriteA606',['e','p','s'],lambda e,p,s:Replace(s,AO(e,p,SF[2](e,p,s)),T,SAct[0](e,p,s),BB(e,p),WC(e,p)))
SWriteB=term('SWriteB606',['e','p','s'],lambda e,p,s:Replace(SWriteA(e,p,s),BO(e,p,SF[3](e,p,s)),T,SAct[1](e,p,s),BB(e,p),WC(e,p)))
SAppend=term('SAppend606',['e','p','s'],lambda e,p,s:If(Eq(SAct[5](e,p,s),Z),SWriteB(e,p,s),Replace(SWriteB(e,p,s),OO(e,p,SF[4](e,p,s)),O,Pred(SAct[5](e,p,s)),BB(e,p),WC(e,p))))
def update(e,p,s):
    vals=[Dest(e,p,RowIndex(e,p,s)),Min(Move(SF[1](e,p,s),SAct[2](e,p,s)),S(N(p))),Move(SF[2](e,p,s),SAct[3](e,p,s)),Move(SF[3](e,p,s),SAct[4](e,p,s)),If(Eq(SAct[5](e,p,s),Z),SF[4](e,p,s),S(SF[4](e,p,s)))]
    u=SAppend(e,p,s)
    for k,x in enumerate(vals):u=wr(e,p,u,k,x)
    return u
Update=term('Update606',['e','p','s'],update)
Guard=term('StepGuard606',['e','p','s'],lambda e,p,s:all_and([Valid(e,p),Lt(SF[0](e,p,s),Q(e)),LE(SF[1](e,p,s),S(N(p))),LE(SF[2](e,p,s),Capacity(p)),LE(SF[3](e,p,s),Capacity(p)),LE(SF[4](e,p,s),Capacity(p)),LE(ReadA(e,p,s),T),LE(ReadB(e,p,s),T),RowOK(e,p,RowIndex(e,p,s)),Or(Eq(SAct[5](e,p,s),Z),Lt(SF[4](e,p,s),Capacity(p))) ]))
Step=term('Step606',['e','p','s'],lambda e,p,s:Cap(If(Guard(e,p,s),Update(e,p,s),s),BB(e,p)))
Init=term('Init606',['e','p'],lambda e,p:If(Valid(e,p),Z,S(Q(e))))
sstep=lambda e,p,y,z:Cap(If(Lt(L(y),Time(p)),Step(e,p,z),z),BB(e,p))
Stream=rec('Stream606',['e','p'],Init,sstep,sstep,lambda e,p,y:BB(e,p))
Final=term('Final606',['e','p'],lambda e,p:Stream(e,p,SC(e,p)))
Out=term('Out606',['e','p','s'],lambda e,p,s:Slice(s,OO(e,p,Z),SF[4](e,p,s),BB(e,p),WC(e,p)))
Success=term('Success606',['e','p','s'],lambda e,p,s:And(Valid(e,p),And(Eq(SF[0](e,p,s),Q(e)),V(e,p,Fbits(e,p),N(p),Out(e,p,s),SF[4](e,p,s)))))
Wshort=term('Wshort606',['e','p'],lambda e,p:And(Good(e,p),Not(Success(e,p,Final(e,p)))))
# R598's chosen source-dependent term is now an actual formed composition.
Qprefix598=term('Qprefix598',['x'],lambda x:Prefix(x))
def firstoff(x):return add(add(add(Qprefix598(x),O),L(S(Qprefix598(x)))),num(10))
Hi598=term('FirstAppendHi598',['x'],lambda x:Bit(x,firstoff(x)))
Lo598=term('FirstAppendLo598',['x'],lambda x:Bit(x,S(firstoff(x))))
T598=term('T598',['x'],lambda x:If(Hi598(x),num(5543854079),num(7689240575)))
ValidShort=term('ValidShort606',['x'],lambda x:Valid(x,T))
# Syntactic formation checked for every exact declared function and guard.
basis=formation(lib)
(HERE/'stream606_library.json').write_text(json.dumps(lib,indent=2)+'\n')
(HERE/'stream606_formation_basis.json').write_text(json.dumps(basis,indent=2)+'\n')
(HERE/'stream606_aliases.json').write_text(json.dumps(aliases,indent=2)+'\n')
print('R606',len(syms),'actual Def2.2 declarations checked;',len(basis['schemas']),'literal formation schemas; guarded operational proofs not machine-authenticated')
