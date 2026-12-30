from binwrap import *
B=2**20
F=tuple(N.encode_formula((((0,1),),((1,0),))))
W,E,z,u,ep,steps,r=run(N.constant_output((1,0)),B,F)
assert r.yes and steps==2 and len(z)<B and len(r.trace)<B
assert Q.qcheck(E,u,Q.mark(F),Q.mark((1,0)),z,ep)
print('early actual terminal trace',len(r.trace),'clock',len(r.clock),'full packet',len(z),'literal fuel',B,'all shorter than fuel')
