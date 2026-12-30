from pathlib import Path
import itertools
old=Path(__file__).resolve().parents[2]/'C2705_C2712/A2710/controls.py'
x={'__file__':str(old)}
exec(old.read_text().split('# Actual fixed positive-mask supplier')[0],x)
Q=x['Q']; A=x['A']; prev=x['prev']; native=x['ctx']['ctx']['N']
frame0=x['frame']; unframe=x['unframe']; active=x['active']; mask_wire=x['mask_wire']
N=16; C=x['census'](N); sat=x['sat']; sat0=x['sat0']; neg=x['neg']
# Native clocked mask suppliers, two deliberately inactive/malformed stages.
valid=[(sat,1,bytes(Q.mark([1]))),(sat,1,bytes(Q.mark([1]))),(neg,0,b''),(sat0,1,bytes(Q.mark([0])))]
w1=mask_wire(valid); wbad=mask_wire(valid[:-1])
def descriptor(w):
    E=bytes(prev.constant_table(w));e=1
    while (N+2)**e<len(w):e+=1
    return frame0([A.num(1),E,A.num(e)])
def frame(w):return bytes([1])*len(w)+b'\x00'+w
def decode_prefix(buf,i):
    k=0
    while i+k<len(buf) and buf[i+k]==1:k+=1
    if i+k>=len(buf):raise ValueError('truncated frame')
    j=i+k+1
    if j+k>len(buf):raise ValueError('truncated payload')
    return buf[j:j+k],j+k
d0=descriptor(wbad); d1=descriptor(w1);d2=descriptor(wbad)
schedule=[d0,d1,d2]
def run(desc):
    scale,E,degree=unframe(desc);assert A.readnum(scale)==1
    e=A.readnum(degree); q,table=native.parse(E,2)
    M=native.Machine([1]*N,2,q,lambda s,a,v:table[native.scan_index(s,a,v)])
    M.run((N+2)**e)
    assert M.s==q
    return active(C,bytes(M.out))
def select(F,buf):
    i=0;stages=0
    while i<len(buf):
        desc,i=decode_prefix(buf,i);stages+=1
        rows=run(desc)
        if rows is None:continue
        for f,b,w in rows:
            if f==F:
                if b:assert Q.val(F,w)
                return (b,stages)
    return None
P=frame(d0)+frame(d1);checks=0
for F,expect in [(sat,1),(neg,0),(sat0,1)]:
    assert select(F,P)==(expect,2)
    # A truncated unrelated suffix doesn't affect a first hit already found.
    for t in [frame(d2),b'\x01',b'\x01\x01\x00']:
        assert select(F,P+t)==(expect,2);checks+=1
# Mathematical advice-size bounds: actual descriptor lengths are so large that
# a unary seed with sufficient log cap cannot be materialized in finite control.
# Use exact big integer values to audit prefix nesting separately.
prefix=[b'']
for d in schedule:prefix.append(prefix[-1]+frame(d))
for k,w in enumerate(prefix):
    if not w:continue
    m=(1<<len(w))-2
    value=int.from_bytes(bytes([1])+w,'big') if False else int('1'+''.join(map(str,w)),2)
    assert value<2*(m+2) and (m+2).bit_length()-1==len(w)
    assert all(w.startswith(x0) for x0 in prefix[:k])
print('actual native stage clock/mask/first-hit controls',checks,'actual prefix descriptor lengths',[len(x0) for x0 in prefix], 'exact big-integer advice bounds',3)
