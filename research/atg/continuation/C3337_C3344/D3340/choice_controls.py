from query_kernel import *
checks=0
for sign in (True,False):
    E=N.serialize([N.Row(1+(not sign),(1,2,0,2,1)+(2,)+(2,0,1,2,0))
                   for _ in range(972)],1,5)
    C=ChoiceCompiler(E)
    for Q,meta in (((),()),((1,0,1),(1,1,0))):
        m=N.Machine((0,1),2,C.q,C.row);payload=prepare(m,Q,meta)
        m.h=2;m.run(6000)
        assert m.s==m.q and m.out==[int(not sign)]
        assert m.head==[0,len(meta)]and not mem(m.tapes[0])
        assert m.h==2 and mem(m.tapes[1])==mem(dict(enumerate(payload)))
        checks+=1
print('actual single greedy chosen-bit output after query restore',checks,'source signs both','no complete Val claim',1)
