from pathlib import Path
import re
B=Path('research/atg/continuation')
N=(B/'C3553_C3560/L3554/NOTE.md').read_text()
F=re.findall(r'```lean\n(.*?)```',N,re.S)
def src(path,pre,theorem,stop):
 s=(B/path).read_text()
 p=s[:s.index(pre)] + s[s.index('include P in\ntheorem '+theorem):s.index(stop)]
 return re.sub(r'^import .*?$','',p,flags=re.M)
def finish(s,n,ns):
 return s.rstrip()+'\n#print axioms '+n+'\nend ATG.PAResearch.'+ns+'\n'
def op(s,ns):
 return s.replace('open ATG.TwoSorted','open '+' '.join('ATG.PAResearch.'+n for n in ns)+'\nopen ATG.TwoSorted',1)
def cov(s,v,expr,states):
 return s.replace(v+'\n      EchoFrame',v+'\n      (∀j,'+expr+'→\n        StateIn3514 A P (num M q) (num M b) n T j W '+states+')∧\n      EchoFrame')
a=src('C3433_C3440/L3434/CapRewind3434.lean','-- Actual finite tape','capRewind3434','#print axioms witnessRead3434')
a=op(a,['L3514']).replace('capRewind3434','capRewindCovered3554').replace('    ∃newCap:Bool,(newCap=true↔oldCap=true∨len=width)∧\n      EchoFrame','    ∃newCap:Bool,(newCap=true↔oldCap=true∨len=width)∧\n      (∀j,leP A i j→ltP A j (sc M (A.add (sc M i) len))→\n        StateIn3514 A P (num M q) (num M b) n T j W [s,rew0,rew1])∧\n      EchoFrame').replace('  refine ⟨newCap,hNew,?_⟩',F[1].rstrip())
a=finish(a,'capRewindCovered3554','L3434')
e=src('C3441_C3448/L3442/LiteralEnd3434.lean','structure LiteralEndCert3434','literalEnd3434','#print axioms literalEnd3434')
e=op(e,['L3442','L3514','L3554']).replace('literalEnd3434','literalEndCovered3554')
e=cov(e,'      (newCap=true↔cap=true∨A.succ v=width)∧','leP A i j→ltP A j (sc M (A.add (sc M (sc M (sc M (sc M i)))) (A.succ v)))','[s,s1,s2,capS newHit,rew newHit false,rew newHit true]')
e=e[:e.index('  have h3:=strokeThree3426')]+F[2]+e[e.index("  have hip':"):]
e=e.replace('obtain ⟨newCap,hC,hFinal⟩:=capRewind3434','obtain ⟨newCap,hC,hCover,hFinal⟩:=capRewindCovered3554').replace('  refine ⟨newHit,newCap,hNewHit,hC,?_⟩',F[3].rstrip())
e=finish(e,'literalEndCovered3554','L3434')
f=src('C3441_C3448/L3442/FullLiteral3434.lean','theorem onePlus3434','fullLiteral3434','#print axioms onePlus3434')
f=op(f,['L3442','L3514','L3554']).replace('fullLiteral3434','fullLiteralCovered3554')
f=cov(f,'      (newCap=true↔cap=true∨A.succ v=width)∧','leP A start j→ltP A j (sc M (A.add (sc M (sc M (sc M (sc M (tripleAt3434 A P start v))))) (A.succ v)))','[s,s1,s2,capS newHit,rew newHit false,rew newHit true]')
f=f.replace('  exact literalEnd3434','  obtain ⟨newHit,newCap,hNewHit,hNewCap,hCover,hFinal⟩:=literalEndCovered3554').rstrip()+'\n'+F[4]
f=finish(f,'fullLiteralCovered3554','L3434')
g=src('C3449_C3456/L3450/SignStart3442.lean','noncomputable def next3_3442','signPrelude3442','-- One complete literal')
g=op(g,['L3514','L3554']).replace('signPrelude3442','signPreludeCovered3554')
g=g.replace('    EchoFrame3426 A P (num M q) (num M b) n T origin (next3_3442 A P (next3_3442 A P i)) W','    (∀j,leP A i j→ltP A j (next3_3442 A P (next3_3442 A P i))→\n       StateIn3514 A P (num M q) (num M b) n T j W [inside,sign1,sign2,first,f1,f2])∧\n    EchoFrame3426 A P (num M q) (num M b) n T origin (next3_3442 A P (next3_3442 A P i)) W')
g=g.replace('have hFirst:=tokenThree3442','have hFirst:=tokenThreeCovered3546').replace('  exact tokenThree3442','  have hSecond:=tokenThreeCovered3546').replace('hRead hFirst hCert.firstRows','hRead hFirst.2.2.2 hCert.firstRows').rstrip()+'\n'+F[5]
g=finish(g,'signPreludeCovered3554','L3442')
l=src('C3449_C3456/L3450/SignStart3442.lean','noncomputable def next3_3442','clauseLiteral3442','#print axioms next3Le3442')
l=op(l,['L3514','L3554']).replace('clauseLiteral3442','clauseLiteralCovered3554')
l=cov(l,'      (newCap=true↔cap=true∨A.succ v=width)∧','leP A i j→ltP A j (sc M (A.add (sc M (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) v))) (A.succ v)))','[inside,sign1,sign2,first,f1,f2,stroke,s1,s2,capS newHit,rew newHit false,rew newHit true]')
l=l.replace('have hStartFrame:=signPrelude3442','obtain ⟨hCoverSign,hStartFrame⟩:=signPreludeCovered3554').replace('  exact fullLiteral3434','  obtain ⟨newHit,newCap,hHit,hCap,hCoverLit,hDone⟩:=fullLiteralCovered3554').rstrip()+'\n'+F[6]
l=finish(l,'clauseLiteralCovered3554','L3442')
print('import Recovered3546\n'+'\n'.join([F[0],a,e,f,g,l]),end='')
