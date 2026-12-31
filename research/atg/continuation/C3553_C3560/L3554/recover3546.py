from pathlib import Path
import re
B=Path('research/atg/continuation')
read=lambda x:(B/x).read_text()
noimp=lambda s:re.sub(r'^import .*$', '',s,flags=re.M)
NOTE=read('C3545_C3552/L3546/NOTE.md')
triple=NOTE.split('```lean\n')[1].split('```')[0]
stroke=read('C3441_C3448/L3442/StrokePhase3434.lean')
s=noimp(stroke[:stroke.index('theorem tripleZero3434')]+stroke[stroke.index('include P in\ntheorem strokeAll3434'):stroke.index('\n  let ρ:=strokeEnv3434')])
s=s.replace('open Arithmetic (feval)','open Arithmetic (feval)\nopen ATG.PAResearch.L3546 ATG.PAResearch.L3514').replace('strokeAll3434','strokeRange3546').replace('(L n T start origin W F ip h k0:A.α)','(L n T start origin W F ip h t:A.α)').replace('(hTable:StdStrokeRepeat3434 raw q b s s1 s2)(hk0:leP A k0 L)','(hTable:StdStrokeRepeat3434 raw q b s s1 s2)(hLo:leP A start t)(hHi:ltP A t (tripleAt3434 A P start L))')
s=s[:s.index('    StrokeCore3434 A P k0')]+NOTE.split('```lean\n')[2].split('```')[0]+'\n#print axioms strokeRange3546\nend ATG.PAResearch.L3434\n'
rw=read('C3433_C3440/L3434/RewPhase3434.lean')
r=noimp(rw[:rw.index('-- Literal table families')]+rw[rw.index('include P in\ntheorem rewindAll3434'):rw.index('\n  let ρ:=rewEnv3434')])
r=r.replace('rewindAll3434','rewindRange3546').replace('(len n T start origin W F ip k0:A.α)','(len n T start origin W F ip t:A.α)').replace('(hk0:leP A k0 len)','(hLo:leP A start t)(hHi:leP A t (A.add start len))')
r=r[:r.index('    RewCore3434 A P k0')]+NOTE.split('```lean\n')[3].split('```')[0]+'\n#print axioms rewindRange3546\nend ATG.PAResearch.L3434\n'
o=read('C3473_C3480/L3474/OuterFrame3474.lean')
f=noimp(o[:o.index('def frameMap3474')]+o[o.index('def outerExecD3474'):o.index('theorem outerFlagsExact3474')]+o[o.index('theorem outerExecExact3474'):o.index('#print axioms frameAppExact3474')])
f=f.replace('outerExecD3474','outerOrderedD3546').replace('OuterFrame3474','OuterOrderedFrame3546').replace('outerExecExact3474','outerOrderedExact3546')
start=f.index('def outerOrderedD3546');end=f.index('def OuterOrderedFrame3546')
f=f[:start]+NOTE.split('```lean\n')[4].split('```')[0]+'\n'+f[end:]
f=f.replace(' ∃r:A.α,leP A r',' ∃r:A.α,leP A i r∧leP A r').replace('   obtain ⟨hle,hh⟩:=hr','   obtain ⟨hlo,hr⟩:=hr\n   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H] at hr\n   obtain ⟨hle,hh⟩:=hr').replace('exact ⟨r,by simpa','exact ⟨r,hlo,by simpa').replace('rintro ⟨r,hle,seen,cap,h⟩','rintro ⟨r,hlo,hle,seen,cap,h⟩').replace('   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,boolCasesExact3450 A P]','   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]\n   refine ⟨hlo,?_⟩\n   rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,boolCasesExact3450 A P]')+'\n#print axioms outerOrderedExact3546\nend ATG.PAResearch.L3474\n'
p=noimp(read('C3489_C3496/L3490/OuterPrefixRange3490.lean')).replace('outerPrefixRange3490','outerPrefixOrdered3546').replace('OuterFrame3474','OuterOrderedFrame3546').replace('outerExecD3474','outerOrderedD3546').replace('outerExecExact3474','outerOrderedExact3546').replace('actualClause3474','actualClauseOrdered3546').replace('⟨i,add_ge_left A _ _,false,false','⟨i,le_refl A C _,add_ge_left A _ _,false,false').replace('⟨r,hr,seen,cap,hSeen,hCap,hFrame⟩','⟨r,hlo,hr,seen,cap,hSeen,hCap,hFrame⟩').replace("⟨r',ip,hit,cap',hh,hc,hrow,hip,hf⟩","⟨r',ip,hit,cap',hh,hc,hrowlo,hrow,hip,hf⟩").replace("⟨r',le_trans A C _ _ _ hrow hPay,true","⟨r',le_trans A C _ _ _ hlo hrowlo,le_trans A C _ _ _ hrow hPay,true")
(B/'C3553_C3560/L3554/Recovered3546.lean').write_text('import FirstExit3538\nimport OrderedSlots3546\nimport OuterPrefixRange3490\n'+triple+'\n'+s+'\n'+r+'\n'+f+'\n'+p)
