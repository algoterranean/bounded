from pathlib import Path
s=Path('FullBlock3572.lean').read_text()
hdr=s[:s.index('include P in\ntheorem actualFullBack3572')].replace('import BlockEcho3572','import FullBlock3572')
t=s[s.index('include P in\ntheorem actualFullBlock3572'):s.index(' obtain ⟨hst3,hbH3')].replace('actualFullBlock3572','actualFullBlockUnchanged3572')
i=t.index(' (hInput:');j=t.index('\n let row:=',i)
t=t[:i]+''' (hInput:(M).bit (inputAtI M q b n T start ip) W)
 (u:Nat)(hu:u<5)(old:A.α)(ho:leP A old T)
 (hOther1:EchoTable3564 A P q b e j [1] u)(hOther2:EchoTable3564 A P q b e j [2] u)
 (hhOther:(M).bit (headAtI M q b n T start (num M u) old) W):
 let z:=A.add (sc M (A.add start m)) (A.succ m)
 (M).bit (headAtI M q b n T z (num M u) old) W∧
 RowCells3572 A P q b n T start z W (num M u):=by'''+t[j:]
t+='''
 have hFirstStates:∀k,leP A k m→(M).bit (stateAtI M q b n T (A.add start k) (roundState3564 A P j 1)) W:=
   fun k hk=>(allDivideRows3564 A P m q b n T start e W F j s0 (sc M A.zero) parity hTrace hData hq htime1 hS hB hInit k hk).1
 have htimeFirst:leP A (A.add start (A.succ m)) T:=by rw [←shiftedSucc2989 A P];exact htime2
 have hOtherFirst:=echoWholePhase3564 A P m q b n T start e W F j old ip 1 u hu hTrace hOther1 hq htimeFirst hFirstStates ho hip hhOther hInput
 have he:A.add start (A.succ m)=t:=(shiftedSucc2989 A P start m).symm
 have hhOther2:(M).bit (headAtI M q b n T t (num M u) old) W:=he ▸ hOtherFirst.1
 have hiOther2:(M).bit (inputAtI M q b n T t ip) W:=he ▸ hOtherFirst.2.1
 have hOtherLast:=echoWholePhase3564 A P m q b n T t e W F j old ip 2 u hu hTrace hOther2 hqB hTime hBackStates ho hip hhOther2 hiOther2
 have hKeepFirst:RowCells3572 A P q b n T start t W (num M u):=by
   intro p hp
   rw [←he]
   exact hOtherFirst.2.2 p hp
 exact ⟨hOtherLast.1,rowCellsTrans3572 A P q b n T start t z W _ hKeepFirst hOtherLast.2.2⟩
#print axioms actualFullBlockUnchanged3572
'''
Path('OtherBlock3572.lean').write_text(hdr+t+'end ATG.PAResearch.D3572\n')
