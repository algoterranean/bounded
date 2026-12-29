"""Replay EXACT relevant syntax blocks from repository BinaryPVProof,
without heavy model-theoretic imports. Ax is empty in isolated harness;
proof bodies use no Ax constructor. This is a syntax-fragment replay,
NOT a complete BinaryPVProof module rebuild."""
from pathlib import Path
base=Path(__file__).resolve().parents[3]/'formalization'
# path parents[0]=G2028, 1=C...,2=continuation,3=atg
src=(base/'BinaryPVFormation.lean').read_text()
f=(base/'BinaryPVFOL.lean').read_text()
p=(base/'BinaryPVProof.lean').read_text()
a=src.index('mutual\ninductive Code')
b=src.index('\nmutual\ndef evalCode',a)
code=src[a:b]
form=f[f.index('inductive Form :'):f.index('\ndef Holds')]
rename=f[f.index('def renameTerm'):f.index('\ntheorem value_rename')]
weaken=f[f.index('def weaken'):f.index('\ntheorem value_weaken')]
subst=p[p.index('abbrev Sub'):p.index('\ndef envSub')]
der=p[p.index('inductive Derives'):p.index('\ntheorem context_cons')]
body=Path(__file__).with_name('ObjectPullback.lean').read_text()
assert body.startswith('import BinaryPVProof\n')
out='''import Std
namespace ATG.BinaryPVFormation
'''+code+'''
end ATG.BinaryPVFormation
namespace ATG.BinaryPVFOL
open ATG.BinaryPVFormation
'''+form+'\n'+rename+'\n'+weaken+'''
end ATG.BinaryPVFOL
namespace ATG.BinaryPVProof
open ATG.BinaryPVFormation ATG.BinaryPVFOL
'''+subst+'''
inductive Ax : {n:Nat} → Form n → Prop where
'''+der+'''
end ATG.BinaryPVProof
'''+body.split('\n',1)[1]
Path('/tmp/G2028-Pullback.lean').write_text(out)
print('actual Code/Term/Form/Subst/Derives blocks extracted verbatim; isolated empty Ax')
