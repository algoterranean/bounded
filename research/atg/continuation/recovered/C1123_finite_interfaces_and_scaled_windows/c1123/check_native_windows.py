"""Exact raw-CNF/framed-CNF translation and scaled window finite controls."""
from itertools import product
OPEN,CLOSE,POS,NEG,NAME,END=('000','001','010','011','100','101')
def raw(f):
    return ''.join(OPEN+''.join((POS if b else NEG)+NAME*v+END for v,b in c)+CLOSE for c in f)
def parse(s):
    if len(s)%3 or any(b not in '01' for b in s):return None
    ts=[s[i:i+3] for i in range(0,len(s),3)]
    i=0;f=[]
    while i<len(ts):
        if ts[i]!=OPEN:return None
        i+=1;c=[]
        while i<len(ts) and ts[i]!=CLOSE:
            sign=ts[i];i+=1;v=0
            if sign not in (POS,NEG): return None
            while i<len(ts) and ts[i]==NAME:i+=1;v+=1
            if not v or i==len(ts) or ts[i]!=END:return None
            i+=1;c.append((v,sign==POS))
        if i==len(ts):return None
        i+=1;f.append(c)
    return f
def frame(w):return ''.join('1'+b for b in w)+'0'
def binary(v):return '' if not v else bin(v)[2:][::-1]
def enc_lit(l):v,b=l;return frame(binary(v))+str(int(b))
def enc_clause(c):return ''.join(frame(enc_lit(l)) for l in c)
def enc(f):return ''.join(frame(enc_clause(c)) for c in f)
def unframe(s,i=0):
    w=[]
    while i<len(s) and s[i]=='1':
        i+=1
        if i>=len(s): raise ValueError("trunc")
        w.append(s[i]);i+=1
    if i>=len(s) or s[i]!='0': raise ValueError("delimiter")
    return ''.join(w),i+1
def split_frames(s):
    i=0;out=[]
    while i<len(s):
        w,i=unframe(s,i);out.append(w)
    return out
def decode(s):
    f=[]
    for c in split_frames(s):
        ls=[]
        for l in split_frames(c):
            idx,i=unframe(l)
            if (idx and idx[-1]!='1') or i+1!=len(l):raise ValueError("noncanonical literal")
            ls.append((int(idx[::-1],2) if idx else 0,l[i]=='1'))
        f.append(ls)
    return f
def evalf(f,vs):return all(any(vs[v-1]==b for v,b in c) for c in f)
cs=[[],[(1,True)],[(1,False)],[(2,True)],[(2,False)],[(1,True),(1,False)],[(1,True),(2,False)],[(3,False),(1,True)],[(3,False),(3,False)]]
forms=[[]]+[[c] for c in cs]+[[c,d] for c,d in product(cs,repeat=2)]+[[c,d,e] for c,d,e in product(cs,repeat=3)]
valid=truth=scales=0
for f in forms:
    s=raw(f); z=enc(f)
    assert parse(s)==f and decode(z)==f and len(z)<=3*len(s)
    valid+=1
    for bits in product((False,True),repeat=3):
        assert evalf(f,bits)==evalf(decode(z),bits);truth+=1
    for m in range(3,11):
        for j in range(1,5):
            if len(s)<=m**j:
                t=max(m,len(z));assert m<=t<=m**(j+1) and len(z)<=t
                scales+=1
bad=0
for n in range(1,13):
    for w in product('01',repeat=n):
        if parse(''.join(w)) is None:
            bad+=1 # wrapper's explicit parser rejection branch; never calls scaled solver
print(valid,"exact raw-to-framed CNF round trips (including empty conjunction/clause)")
print(truth,"assignment preservation controls")
print(scales,"scaled-window inclusion controls")
print(bad,"malformed raw inputs identified for explicit rejection")
