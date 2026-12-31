from cap5 import *
# Distinct packed read values determine actual source state and result.
def source2():
    q=2;rows=[]
    for s in range(q):
        for a,w in SCANS:
            if s==0:
                wr=(1,2,0,2,1);im=2;mv=(0,2,1,1,1);d=1
            else:
                wr=(2,1,2,1,2);im=1;mv=(2,0,2,0,2);d=q if a==1 and w[3:]==(2,1) else q+1
            rows.append(N.Row(d,wr+(im,)+mv))
    return N.serialize(rows,q,5)
if __name__=='__main__':
    C=Capped(source2(),1)
    wire=N.serialize([C.row(s,a,w) for s in range(C.q) for a,w in SCANS],C.q,5)
    assert hashlib.sha256(bytes(wire)).hexdigest()==C.digest and len(wire)==C.nbits
    q,rows=N.parse(wire,5);assert q==C.q
    for F in [(),(0,),(1,),(0,1),(1,0)]:
        m=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
        results=test(C,F)
        m.run(results[3]);assert (m.s,m.t)==(results[1],results[3])
        print('parsed',F,results)
    print('parsed-native',q,len(rows),len(wire),C.digest)
