from pathlib import Path
R=Path('research/atg/continuation')
old=R/'C3545_C3552/D3548/BackSweep3548.lean'
new=R/'C3553_C3560/D3556'
s=old.read_text();body=s[s.index('def BackRow3548'):s.index('def BackExitRow3548')]
header=(new/'BlockEnd3556.lean').read_text().split('noncomputable def dstLane3556')[0].replace('import RoundEnds3556','import BlockEnd3556')
names=['BackRow3548','BackTable3548','actualBackSelected3548','backHeadD3548','backDataD3548','backCoreD3548','backD3548','backEnv3548','BackCore3548','backExact3548','baseBackAdvance3548','actualBaseBack3548','baseBackAtLeft3548']
newnames=['DestBackRow3556','DestBackTable3556','actualDestBackSelected3556','destBackHeadD3556','destBackDataD3556','destBackCoreD3556','destBackD3556','destBackEnv3556','DestBackCore3556','destBackExact3556','destBackAdvance3556','actualDestBack3556','destBackAtLeft3556']
for n,m in zip(names,newnames):body=body.replace(n,m)
body=body.replace('def DestBackRow3556(q b e W S a w0 w1 w2 w3 w4:A.α)','def DestBackRow3556(q b e W S:A.α)(parity:Bool)(a w0 w1 w2 w3 w4:A.α)')
body=body.replace('def DestBackTable3556(q b e W S:A.α)','def DestBackTable3556(q b e W S:A.α)(parity:Bool)')
body=body.replace('→w1=(M).one→','→(if parity then w0 else w2)=(M).one→')
body=body.replace('DestBackRow3556 A P q b e W S a','DestBackRow3556 A P q b e W S parity a')
body=body.replace('theorem actualDestBackSelected3556(q b n T e W F i S old:A.α)','theorem actualDestBackSelected3556(q b n T e W F i S old:A.α)(parity:Bool)')
body=body.replace('DestBackTable3556 A P q b e W S)','DestBackTable3556 A P q b e W S parity)')
body=body.replace('have hv:w1=(M).one:=actualReadMatch3540 A P q b n T i W (num M 1) old w1\n   (numeralLt3532 A P 1 5 (by decide)) hShape ho hh hc hread.2.1','''have hv:(if parity then w0 else w2)=(M).one:=by
   cases parity
   · exact actualReadMatch3540 A P q b n T i W (num M 2) old w2
       (numeralLt3532 A P 2 5 (by decide)) hShape ho hh hc hread.2.2.1
   · exact actualReadMatch3540 A P q b n T i W (num M 0) old w0
       (numeralLt3532 A P 0 5 (by decide)) hShape ho hh hc hread.1''')
body=body.replace('(num M 1)','(dstLane3556 A P parity)').replace('(nTerm3101 1)','(nTerm3101 (if parity then 0 else 2))').replace('(numeralLt3532 A P 1 5 (by decide))','(dstLaneLegal3556 A P parity)')
for n in ['destBackHeadD3556','destBackDataD3556','destBackCoreD3556','destBackD3556']:body=body.replace('def '+n+':DFormula','def '+n+'(parity:Bool):DFormula')
body=body.replace('(dand destBackHeadD3556 (dand destBackDataD3556','(dand (destBackHeadD3556 parity) (dand (destBackDataD3556 parity)')
body=body.replace('(.var 1)) destBackCoreD3556','(.var 1)) (destBackCoreD3556 parity)')
for x in ['def DestBackCore3556(k l q b n T start W S m:A.α)','theorem destBackExact3556(k l q b n T start W S m:A.α)','theorem destBackAdvance3556(k l q b n T start e W F S m:A.α)','theorem actualDestBack3556(l q b n T start e W F S m:A.α)','theorem destBackAtLeft3556(l q b n T start W S m:A.α)']:body=body.replace(x,x+'(parity:Bool)')
for old,newtext in [('DestBackCore3556 A P k l q b n T start W S m)','DestBackCore3556 A P k l q b n T start W S m parity)'),('DestBackCore3556 A P (A.succ k) l q b n T start W S m:=by','DestBackCore3556 A P (A.succ k) l q b n T start W S m parity:=by'),('DestBackCore3556 A P A.zero l q b n T start W S m)','DestBackCore3556 A P A.zero l q b n T start W S m parity)'),('DestBackCore3556 A P l l q b n T start W S m:=by','DestBackCore3556 A P l l q b n T start W S m parity:=by'),('DestBackCore3556 A P l l q b n T start W S m):','DestBackCore3556 A P l l q b n T start W S m parity):'),('start W S m)) destBackD3556↔','start W S m)) (destBackD3556 parity)↔'),('→feval E _ destBackCoreD3556)','→feval E _ (destBackCoreD3556 parity))'),('actualDestBackSelected3556 A P q b n T e W F row S p hTrace','actualDestBackSelected3556 A P q b n T e W F row S p parity hTrace'),('feval E (Arithmetic.push A.zero ρ) destBackD3556','feval E (Arithmetic.push A.zero ρ) (destBackD3556 parity)'),('feval E (Arithmetic.push k ρ) destBackD3556','feval E (Arithmetic.push k ρ) (destBackD3556 parity)'),('feval E (Arithmetic.push (A.succ k) ρ) destBackD3556','feval E (Arithmetic.push (A.succ k) ρ) (destBackD3556 parity)'),('destBackExact3556 A P _ _ _ _ _ _ _ _ _ _','destBackExact3556 A P _ _ _ _ _ _ _ _ _ _ _'),('destBackAdvance3556 A P k l q b n T start e W F S m hTrace','destBackAdvance3556 A P k l q b n T start e W F S m parity hTrace'),('expanded_induction A C destBackD3556 ρ','expanded_induction A C (destBackD3556 parity) ρ')]:body=body.replace(old,newtext)
body=body.replace('nTermEval3101 A P]','nTermEval3101 A P,←dstLaneNum3556 A P parity]')
num='''include P in
theorem dstLaneNum3556(parity:Bool):dstLane3556 A P parity=num M (if parity then 0 else 2):=by
 cases parity <;> rfl
'''
prints='\n#print axioms dstLaneNum3556\n#print axioms actualDestBackSelected3556\n#print axioms destBackExact3556\n#print axioms destBackAdvance3556\n#print axioms actualDestBack3556\n#print axioms destBackAtLeft3556\nend ATG.PAResearch.D3556\n'
(new/'DestBack3556.lean').write_text(header+num+body+prints)
