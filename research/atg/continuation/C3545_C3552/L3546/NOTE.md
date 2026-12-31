# L3546 — literal time order and row coverage
Read-only agent checked 11 new endpoints in Lean stdin; first five independently materialized in OrderedSlots3546 (actualClauseOrdered3546, crossExact3546, crossPaidBoundary3546, tokenThreeCovered3546, strokeCovered3546). Their actual clause endpoint includes lower bound i≤r; represented beta crossing is valid even for nonmonotone sequences, and actual three token rows and one stroke's rows are exposed. Further six stdin-checked theorems (tripleCrossExact3546, tripleCross3546, strokeRange3546, rewindRange3546, outerOrderedExact3546, outerPrefixOrdered3546) are preserved as exact reconstruction instructions below for next cycle; not counted as independently materialized or object-cached. Agent native arithmetic 89,209 arbitrary crossing points and 35,100 affine triples; historical first-exit 173 states/168156 rows/1200 traces replayed, prior fixtures not new.

## Checked follow-up patches (read-only author, reconstruct next)
Use imports LeastFormula3490, FirstExit3538, StrokePhase3434, RewPhase3434, OrderedSlots3546, OuterPrefixRange3490 and ActualClause3474, OuterFrame3474. Open appropriate previous namespaces.

Triple source:
```lean
namespace ATG.PAResearch.L3546
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3490
open ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3269 ATG.PAResearch.L3370
open Arithmetic (feval beta teval)
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
def tripleCrossD3546:DFormula := dlt (.var 2) (.add (.var 1) (.mul (nTerm3101 3) (.var 0)))
def tripleCrossEnv3546(A:Arithmetic.{0})(start t:A.α):A.Env := fun i => if i=0 then start else t
theorem tripleCrossExact3546(start t k:A.α):
  feval E (Arithmetic.push k (tripleCrossEnv3546 A start t)) tripleCrossD3546 ↔ ltP A t (tripleAt3434 A P start k) := by
  unfold tripleCrossD3546
  rw [Arithmetic.dlt_eval E H]
  unfold tripleAt3434
  simp only [Arithmetic.teval,nTermEval3101 A P]
  rfl
include P in
theorem tripleCross3546(start t K:A.α)(hLo:leP A start t)(hHi:ltP A t (tripleAt3434 A P start K)):
  ∃j,ltP A j K∧(t=tripleAt3434 A P start j∨t=sc M (tripleAt3434 A P start j)∨t=sc M (sc M (tripleAt3434 A P start j))) := by
  obtain ⟨k,hK,hk,hpre⟩:=leastFormula3490 A P tripleCrossD3546 (tripleCrossEnv3546 A start t) K ((tripleCrossExact3546 A P start t K).mpr hHi)
  have ht:ltP A t (tripleAt3434 A P start k):=(tripleCrossExact3546 A P start t k).mp hk
  have hn:k≠A.zero:=by intro h;rw [h,tripleZero3434 A P] at ht;exact lt_not_le A C _ _ ht hLo
  have hp:ltP A A.zero k:=(strictPA3085 A P _ _).mp ⟨zero_le A C _,Ne.symm hn⟩
  obtain ⟨j,hj⟩:=hp
  rw [zero_add A C] at hj
  subst k
  have hL:leP A (tripleAt3434 A P start j) t:=not_lt_le A C _ _ (fun h=>hpre j (lt_self_succ A C _) ((tripleCrossExact3546 A P start t j).mpr h))
  have hJ:ltP A j K:=(succ_le_lt A C _ _).mp hK
  rw [tripleSucc3434 A P] at ht
  rw [scEq3005 A P (sc M (sc M (tripleAt3434 A P start j)))] at ht
  rcases (lt_succ_cases A C _ _).mp ht with hlt|he
  · rw [scEq3005 A P (sc M (tripleAt3434 A P start j))] at hlt
    rcases (lt_succ_cases A C _ _).mp hlt with hlt'|he'
    · rw [scEq3005 A P (tripleAt3434 A P start j)] at hlt'
      rcases (lt_succ_cases A C _ _).mp hlt' with hn|he''
      · exact False.elim (lt_not_le A C _ _ hn hL)
      · exact ⟨j,hJ,Or.inl he''⟩
    · exact ⟨j,hJ,Or.inr (Or.inl he')⟩
  · exact ⟨j,hJ,Or.inr (Or.inr he)⟩
#print axioms tripleCrossExact3546
#print axioms tripleCross3546
end ATG.PAResearch.L3546
```

strokeRange: use StrokePhase3434 namespace preamble before tripleZero3434, open L3546 and L3514; copy only strokeAll3434 signature before body, rename strokeRange3546, k0→t; replace hk0 by (hLo:leP A start t)(hHi:ltP A t (tripleAt3434 A P start L)). Replace return/body:
```lean
    StateIn3514 A P (num M q) (num M b) n T t W [s,s1,s2]:=by
  obtain ⟨k,hk,hAt⟩:=tripleCross3546 A P start t L hLo hHi
  have hPrev:=strokeAll3434 A P raw q b s s1 s2 hs hs1 hs2 L n T start origin W F ip h k hTrace hTable
    (lt_le A _ _ hk) hEnd hInputEnd hHeadEnd hRaw hPayload hBase
  obtain ⟨h0,h1,h2⟩:=strokeCovered3546 A P raw q b s s1 s2 hs hs1 hs2 k L n T start origin W F ip h
    hTrace hTable hk hEnd hInputEnd hHeadEnd hRaw hPayload hPrev
  rcases hAt with he|he|he
  · exact ⟨s,by simp,he.symm ▸ h0⟩
  · exact ⟨s1,by simp,he.symm ▸ h1⟩
  · exact ⟨s2,by simp,he.symm ▸ h2⟩
```
rewindRange: RewPhase3434 namespace preamble before Literal table families; copy rewindAll3434 signature before let ρ, rename rewindRange3546, k0→t, replace hk0 by (hLo:leP A start t)(hHi:leP A t (A.add start len)); return/body:
```lean
    (M).bit (stateAtI M (num M q) (num M b) n T t (num M s)) W:=by
  obtain ⟨k,hk⟩:=hLo
  subst t
  obtain ⟨d,hd⟩:=hHi
  rw [add_assoc A C] at hd
  have hK:leP A k len:=⟨d,add_cancel_left A C _ _ _ hd⟩
  obtain ⟨p,hp,hFrame⟩:=rewindAll3434 A P raw q b s dst hs len n T start origin W F ip k
    hTrace hTable hEnd hLen hip hK hPayload hBase
  exact hFrame.1
```

Ordered outer: import OuterPrefixRange3490, ActualClause3474. From OuterFrame3474 namespace preamble before frameMap3474, append outerExecD3474 through before outerFlagsExact3474, append outerExecExact3474 through before print axioms. Rename outerExecD3474→outerOrderedD3546, OuterFrame3474→OuterOrderedFrame3546, outerExecExact3474→outerOrderedExact3546. New literal:
```lean
def outerOrderedD3546(outside:Bool→Bool→Nat):DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
   (.ex (dand (dle (.var 12) (.var 0)) (dand (dle (.var 0) (.add (.var 12) (.mul (nTerm3101 10) (.var 1))))
     (boolCases3450 (fun seen=>boolCases3450 (fun cap=>outerFrameFlags3474 outside seen cap))))))))
```
OuterOrderedFrame return ∃r,leP A i r∧leP A r ...; exact proof before obtain ⟨hle,hh⟩:=hr insert obtain ⟨hlo,hr⟩:=hr then rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H] at hr. Change exact ⟨r,by simpa to exact ⟨r,hlo,by simpa; rintro ⟨r,hle,seen,cap,h⟩ to rintro ⟨r,hlo,hle,seen,cap,h⟩; before final rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,boolCasesExact3450 A P] insert rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H] then refine ⟨hlo,?_⟩. Print outerOrderedExact3546 and close.
Append entire OuterPrefixRange3490 without imports, rename outerPrefixRange3490→outerPrefixOrdered3546, OuterFrame3474→OuterOrderedFrame3546, outerExecD3474→outerOrderedD3546, outerExecExact3474→outerOrderedExact3546, actualClause3474→actualClauseOrdered3546; replace ⟨i,add_ge_left A _ _,false,false with ⟨i,le_refl A C _,add_ge_left A _ _,false,false; ⟨r,hr,seen,cap,hSeen,hCap,hFrame⟩ with ⟨r,hlo,hr,seen,cap,hSeen,hCap,hFrame⟩; ⟨r',ip,hit,cap',hh,hc,hrow,hip,hf⟩ with ⟨r',ip,hit,cap',hh,hc,hrowlo,hrow,hip,hf⟩; ⟨r',le_trans A C _ _ _ hrow hPay,true with ⟨r',le_trans A C _ _ _ hlo hrowlo,le_trans A C _ _ _ hrow hPay,true.

Full first correct CARRY/YES still needs combine local coverage through all literal subphases and ordered outer intervals. No independence claim.
