# Finite controls only: name-extension grammar, output counts and length bounds.
# Complete native token strings. 0=open, 1=close, 2=positive, 3=negative,
# 4=stroke, 5=end.
from itertools import product

def lit(i,sign): return [2 if sign else 3]+[4]*i+[5]
def clause(*xs): return [0]+sum((lit(i,s) for i,s in xs),[])+[1]
def parse(tokens):
    j=0; out=[]
    while j<len(tokens):
        assert tokens[j]==0; j+=1; C=[]
        while tokens[j]!=1:
            sign=tokens[j]==2; assert tokens[j] in [2,3]; j+=1
            i=0
            while tokens[j]==4: i+=1; j+=1
            assert i>=1 and tokens[j]==5; j+=1; C.append((i,sign))
        j+=1;out.append(C)
    return out

def verifies(tokens,a):
    F=parse(tokens); M=max((i for C in F for i,_ in C),default=0)
    return len(a)==M and all(any(bool(a[i-1])==s for i,s in C) for C in F)

checked=0
for M in range(1,16):
    for i in range(1,M+1):
        for sign in (False,True):
            # Target clause is true regardless of selected literal; add maximal
            # name unit that remains true. The replacement will make target true.
            F=clause((i,sign),(i,not sign))+clause((M,True))
            a=[1]*M
            assert verifies(F,a)
            for g in range(1,i+1):
                # choose token boundary after g strokes of the first literal
                p1=2+g
                for e in range(0,21):
                    k0=(M-i)//g+1
                    good=[k for k in (k0,k0+1) if i+k*g!=M+k*e]
                    if not good:
                        assert e==g and i==M
                        continue
                    k=good[0]
                    G=F[:p1]+[4]*(k*g)+F[p1:]
                    new=i+k*g
                    assert new>M
                    w=a+[0]*(new-M);w[new-1]=int(sign)
                    assert verifies(G,w)
                    assert len(w)!=M+k*e
                    assert 3*len(G)<=3*len(F)+6*M<=9*len(F)
                    checked+=1
print('E262',checked)
# A real native table template: stationary work heads, one scanner state,
# right-sentinel action starts an M-bit emission chain. No external step.
# Every unlisted scan is default reject. The whole original accepting trace
# has already scanned the right sentinel; the pump is in its first sweep.
def run_late(tokens, h):
    raw=''.join(f'{t:03b}' for t in tokens); inp='<'+raw+'>'; n=len(raw)
    head=0; state=0; out=''; trace=[]
    for t in range(1,(n+2)**2+1):
        scan=inp[head];trace.append((state,head,0,0,(),(),len(out)))
        if state==0:
            if scan=='<': head+=1
            elif scan in '01': head+=1
            elif scan=='>':
                out+='1'
                if h==1: return True,out,t,trace
                state=1
        else:
            out+='1'
            if state==h-1: return True,out,t,trace
            state+=1
    return False,out,(n+2)**2,trace
F=clause((5,True),(5,False)); acc,w,t,trace=run_late(F,5)
p0,p1=7,10 # 000, sign token, then strokes start at bits 7 and 10.
C0=trace[p0]; C1=trace[p1]
assert C0[0]==C1[0] and C0[2:]==C1[2:] and C0[1]==p0 and C1[1]==p1
assert acc and verifies(F,list(map(int,w))) and any(c[1]==3*len(F)+1 for c in trace)
G=F[:3]+[4]+F[3:]; acc,z,t2,trace2=run_late(G,5)
assert verifies(G,[1]*6) and acc and t2==t+3 and z==w and not verifies(G,list(map(int,z)))
print('E262 late-native',t,t2,len(w),6)
