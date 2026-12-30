"""Independent decoder and exact historical selector-family check.
Input row bytes are bit arrays in JSON, including original final 1 marker.
Compare proof CNF canonical clauses in input order, with no discarded clauses.
"""
import json,sys
def parse(raw):
    assert raw and raw[-1]==1 and all(type(b)==int and b in (0,1) for b in raw)
    raw=raw[:-1];assert len(raw)%3==0
    tok=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    clauses=[];i=0
    while i<len(tok):
        assert tok[i]==0;i+=1;c=[]
        while i<len(tok) and tok[i]!=1:
            assert tok[i] in (2,3);sign=1 if tok[i]==2 else -1;i+=1
            j=i
            while i<len(tok) and tok[i]==4:i+=1
            assert i>j and i<len(tok) and tok[i]==5;c.append(sign*(i-j));i+=1
        assert i<len(tok) and tok[i]==1;i+=1;clauses.append(tuple(c))
    return clauses
def width(cs):return max((abs(x) for c in cs for x in c),default=0)
def fold(cs):
    if not cs:return [()]
    left,*other=cs
    right=fold(other);idx=max(width(left),width(right))+1
    return [(idx,)+c for c in left]+[(-idx,)+c for c in right]+[(idx,-idx)]
def canon(c):return sorted(set(c),key=lambda x:(abs(x),x))
def verify(path):
    p=json.load(open(path));F=parse(p['raw']);assert p['n_input']==width(F)
    assert [canon(c) for c in F]==p['cnf']
    if 'rows' in p:
        rows=[parse(v) for v in p['rows']]
        assert len(rows)>=2 and F==fold(rows)
        # reject middle literal mutation (a structurally valid sign flip)
        bad=[tuple(c) for c in rows[0]];bad[0]=(-bad[0][0],)+bad[0][1:]
        assert F!=fold([bad]+rows[1:])
    print('PASS independent marked raw decode/canonical clause equality',path,'clauses',len(F),'width',width(F),'rawbits',len(p['raw']))
if __name__=='__main__':
    for p in sys.argv[1:]: verify(p)
