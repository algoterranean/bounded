#!/usr/bin/env python3
"""Literal native DFA completion and selected R702 exclusion portfolio controls.
Uses genuine v1 standard simulator and exact formed-term specializations from
R598/R614/R694/L612, not a generic evaluator of enormous Wshort recursions.
"""
import hashlib,json
from pathlib import Path
from check_stream606 import table,read_table,cnf,V,pair,run,W,prefix,DEFS as SDEFS
P=Path(__file__).resolve().parent
PLUS=cnf([[1]]);MINUS=cnf([[-1]])
assert PLUS=='000010100101001' and MINUS=='000011100101001'
def mark(raw):return int('1'+raw[::-1],2)
def unmark(x):return None if x==0 else bin(x)[3:][::-1]
def paircheck(x):
    s=unmark(x)
    if s is None:return False,None,None
    n=s.find('0')
    if n<0 or len(s)<2*n+1:return False,None,None
    F,a=s[n+1:2*n+1],s[2*n+1:]
    return V(F,a),F,a
def numeral(t):
    if t=={'const':'0'}:return 0
    if t.get('fun')=='S':return numeral(t['args'][0])+1
    if t.get('fun')=='mul':return numeral(t['args'][0])*numeral(t['args'][1])
    if t.get('fun')=='add':return numeral(t['args'][0])+numeral(t['args'][1])
    raise AssertionError('not a literal numeral')
assert SDEFS['Qprefix598']['body']=={'fun':'Prefix606','args':[{'var':'x'}]}
T=SDEFS['T598']['body'];assert T['fun']=='If606' and T['args'][0]['fun']=='FirstAppendHi598'
TNEG,TPOS=map(numeral,T['args'][1:]);assert (TNEG,TPOS)==(mark(pair(MINUS,'0')),mark(pair(PLUS,'1')))
# Actual finite native control: prefix trie for first block, plus-only repeat loop.
FIRST=set()
for F in (PLUS,MINUS):
    FIRST.update(F[:i] for i in range(1,len(F)))
names=['init','start']+[('first',s) for s in sorted(FIRST,key=lambda z:(len(z),z))]+['plus','minus']+[('repeat',i) for i in range(1,len(PLUS))]
idx={s:i for i,s in enumerate(names)}
def code(pad):
    q=len(names)+pad
    def tr(s,i,a,b):
        def go(t,move=2):return idx[t],a,b,move,1,1,0
        def accept(bit=None):return q,a,b,1,1,1,0 if bit is None else int(bit)+1
        reject=(q+1,a,b,1,1,1,0)
        if s>=len(names):return reject
        nm=names[s]
        if nm=='init':return go('start') if i==0 and a==b==0 else reject
        if i==3:
            if nm=='start':return accept()
            if nm=='plus':return accept('1')
            if nm=='minus':return accept('0')
            return reject
        if i not in (1,2):return reject
        braw=str(i-1)
        if nm=='start' or isinstance(nm,tuple) and nm[0]=='first':
            p=("" if nm=='start' else nm[1])+braw
            if p==PLUS:return go('plus')
            if p==MINUS:return go('minus')
            return go(('first',p)) if p in FIRST else reject
        if nm=='plus' or isinstance(nm,tuple) and nm[0]=='repeat':
            j=0 if nm=='plus' else nm[1]
            if PLUS[j]!=braw:return reject
            return go('plus' if j+1==len(PLUS) else ('repeat',j+1))
        return reject
    return table(q,tr)
def r702_value(t,C,D):
    if 'const'in t:
        name=t['const']
        if name=='c':return C
        if name=='0':return 0
        d=D[name];assert d['kind']=='term' and not d['params']
        return r702_value(d['body'],C,D)
    f=t['fun'];xs=t['args']
    if f=='S':return r702_value(xs[0],C,D)+1
    if f=='Pred606':return max(0,r702_value(xs[0],C,D)-1)
    if f=='T598':
        x=r702_value(xs[0],C,D);q=prefix(x);h=(x>>(q+1+(q+1).bit_length()+10))&1
        return TNEG if h else TPOS
    if f=='Pstar694':
        x=r702_value(xs[0],C,D)
        if x==0:return 2
        F=PLUS*x.bit_length();return mark(pair(F,'1'))
    raise ValueError('unsupported new portfolio term '+f)
manifest='u702_fair5_manifest.json'
D={d['name']:d for d in json.load(open(P/'u702_fair5_library.json'))['symbols']}
records=json.load(open(P/manifest))['records']
terms=[(r['id'],r['formula']['not']['eq'][0]['args'][1]) for r in records if r['kind']=='type_exclusion']
assert len(terms)==8
summary=[]
for pad in (0,7,33):
    E=code(pad);C=mark(E);q,rules=read_table(E)
    assert q==len(names)+pad and len(rules)==36*q
    # Verify first physical scan row's append idle, independent of rest.
    assert rules[0][0]==idx['start'] and rules[0][-1]==0
    assert len(E)==q+1+36*q*((q+1).bit_length()+12)
    # Exact nonGood arithmetic for code itself / predecessor.
    assert prefix(C)==q and len(E)-2*q-1>q and prefix(C-1)==0 and (C-1).bit_length()==C.bit_length()
    tests=[]
    for rid,t in terms:
        x=r702_value(t,C,D);good,F,a=paircheck(x)
        if good:
            assert V(F,a)
            ok,out,tau=run(E,F)
            assert ok and V(F,out) and tau==len(F)+2<=(len(F)+2)**2
            assert not W(E,pair(F,a))
            tests.append(dict(id=rid,good=True,raw_n=len(F),assignment=a,emitted=out,tau=tau))
        else:
            p=unmark(x)
            if p is not None:assert not W(E,p)
            tests.append(dict(id=rid,good=False))
    # Both T598 branch possibilities accepted by the same actual solver.
    for F,a in (('', ''),(PLUS,'1'),(MINUS,'0'),(PLUS*2,'1'),(PLUS*7,'1')):
        assert run(E,F)==(True,a,len(F)+2) and V(F,a)
    for F in (MINUS*2,PLUS+MINUS,MINUS+PLUS,'0',PLUS+'0',cnf([[2]])):
        assert not run(E,F)[0]
    summary.append(dict(q=q,native_table_sha256=hashlib.sha256(E.encode()).hexdigest(),c_bitlength=C.bit_length(),portfolio=tests))
# Save the exact smallest actual raw table, independent of proof state.
out=dict(scope='selected R702 round5 exclusion terms by actual standard native solver; not a full ground atom valuation or theorem checker',manifest_sha256=hashlib.sha256((P/manifest).read_bytes()).hexdigest(),live_states=len(names),raw_table=code(0),controls=summary)
(P/'menu708_certificate.json').write_text(json.dumps(out,indent=2)+'\n')
print('L708:',len(names),'live-state actual DFA;',len(terms),'exact selected exclusions on',len(summary),'padding variants; all satisfied; both unit choices and repeated positives actual native checks.')
