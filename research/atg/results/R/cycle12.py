"""R12 finite serialization and heap-state controls. No universal machine."""
import json
from itertools import product

def run(k):
    # Tiny independent template for the event component only. Use all
    # d-bit words in the addressed data, including these with leading zeros.
    d = k-1
    K = 1 << k
    mem = [(a ^ (a >> 1)) % (1 << d) for a in range(K)]
    commands = ['idle','abort','start','0','1','pop']
    def text_step(st, op):
        mode, s = st
        if op=='idle':
            return st, ''
        if op=='abort':
            return ('I',''), ''
        if mode=='I' and op=='start':
            return ('A',''), ''
        if mode=='A' and op in '01':
            a = s+op
            if len(a)==k:
                return ('R',format(mem[int(a,2)],f'0{d}b')), ''
            return ('A',a), ''
        if mode=='R' and op=='pop':
            return (('R',s[1:]) if len(s)>1 else ('I','')), s[0]
        return ('I',''), 'error'

    def encoded(st):
        m,s=st
        return (m,0 if m=='I' else int('1'+s,2))

    def eval_heap(m,h,op):
        if op=='idle':
            return (m,h), ''
        if op=='abort':
            return ('I',0), ''
        if m=='I' and op=='start':
            return ('A',1), ''
        if m=='A' and op in ('0','1'):
            a = 2*h+int(op)
            if a<K:
                return ('A',a), ''
            return ('R',(1 << d) + mem[a-K]), ''
        if m=='R' and op=='pop':
            b = 1 << (h.bit_length()-2)
            suffix = b+(h % b)
            return (('I',0) if b==1 else ('R',suffix)), str((h//b)%2)
        return ('I',0), 'error'

    states = [('I','')]
    for m,lo,hi in [('A',0,k),('R',1,d+1)]:
        for w in range(lo,hi):
            states.extend((m,''.join(x)) for x in product('01',repeat=w))
    assert len(set(map(encoded,states)))==len(states)
    for st,op in product(states,commands):
        dest,res=text_step(st,op)
        assert eval_heap(*encoded(st),op)==(encoded(dest),res)
    return len(states)*len(commands)

def mirror(w):
    # Exercise the actual v1 width and slot formula symbolically for large q.
    d=w//3
    seen=set()
    for st,scan,off in product((0,1,2,3),range(36),range(8)):
        address=(st << 9) | (scan << 3) | off
        assert address not in seen
        seen.add(address)
    for q in (2**w,2**(w+1)-2,2**(w+1)-1):
        W=(q+1).bit_length()
        assert W+12<=8*d
        for target in (0,q-1,q,q+1):
            row=(target<<12)|0b000110000110
            slices=[(row>>(i*d))%2**d for i in range(8)]
            assert row==sum(v<<(j*d) for j,v in enumerate(slices))
    return len(seen)

if __name__=='__main__':
    assert __debug__
    print(json.dumps(dict(events=sum(map(run,range(2,13))),
                          slots=sum(map(mirror,range(24,129)))),
                     indent=2))
