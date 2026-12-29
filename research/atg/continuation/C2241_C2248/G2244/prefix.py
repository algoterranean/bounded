"""Independent actual bit-prefix symbolic-span receipt guard."""
from pathlib import Path
p=Path(__file__).resolve().parent/'check.py'
env={'__file__':str(p)}
txt=p.read_text()
exec(txt.split('rng=random.Random(2244)')[0],env)
exec('def moving'+txt.split('def moving',1)[1].split('for n in (3,4,6,8,12)')[0],env)
exec('def encode'+txt.split('def encode',1)[1].split('E,parsed=yes()')[0],env)
h,m,Ps,ns,U,coords,pairs=env['moving'](3);S=tuple(range(len(Ps)))
B=env['encode'](h,m,Ps,ns,True,False)[0].raw()
def receipt(F,U,coords):
 return tuple(F[:len(B)])==B and env['verify_symbolic'](Ps,S,U,coords,h,m)
count=0
for clause in (((0,1),),((200,1),),()):
 F=B+env['N'].encode_formula((clause,))
 assert receipt(F,U,coords)
 assert not receipt(F[3:],U,coords)
 bad=coords.copy();bad[0,pairs[0]]=[(0,frozenset((0,1)))]
 assert not receipt(F,U,bad)
 assert not receipt(F,U[:-1],coords)
 count+=4
print('actual shared-chart raw prefix receipt and mutation guards',count)
