# L3554 — exact physical literal coverage
Six previously author-checked endpoints materialized via recover3546.py and independently replayed with no sorryAx (Recovered3546.log). Seven genuinely new author-checked stdin endpoints extend coverage from three rows to full clause-literal intervals. No assertion of complete first terminal/no early YES yet. New fragments need materialization/replay; author content SHA and exact patches follow.
- utils3554 92826d7362f1d2bb00914558f9daa994bb7ab9775402f0cb4f105e1c85509c81
- capcov3554 2ea4f65c81a0ef1a7bd5a9583d0e079642606f0375174c4b16aa55b414387c54
- endcov3554 590681a1230c6567ba0f31431ef11212a13478547de7dcbfe8ee67cbadc73652
- fullcov3554 e8adc27406c7dc99467185e789573f37bf2de7462f68658f978ff945402d
- signcov3554 2f9cbfc741d310057d53bc6885b761fee272fe921732a3c2638b754cd2bdf352
- literalcov3554 12faf19ce80a72b8a5edbb7716d3f72b37e6898733c6aab9cc24d08bc2085dc1
Combined author stdin SHA 2abbf3700c5adac630b26e0d19945f68c720a0bf349a1ef85870d3c2c2e95942.
Append utility source to Recovered3546:
```lean
namespace ATG.PAResearch.L3554
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3514 ATG.PAResearch.L3370
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem threePositions3554(i t:A.α)(hLo:leP A i t)(hHi:ltP A t (sc M (sc M (sc M i)))):
  t=i∨t=sc M i∨t=sc M (sc M i):=by
  rw [scEq3005 A P (sc M (sc M i))] at hHi
  rcases (lt_succ_cases A C _ _).mp hHi with hlt|he
  · rw [scEq3005 A P (sc M i)] at hlt
    rcases (lt_succ_cases A C _ _).mp hlt with hlt'|he'
    · rw [scEq3005 A P i] at hlt'
      rcases (lt_succ_cases A C _ _).mp hlt' with hn|he''
      · exact False.elim (lt_not_le A C _ _ hn hLo)
      · exact Or.inl he''
    · exact Or.inr (Or.inl he')
  · exact Or.inr (Or.inr he)
include P in
theorem stateSubset3554(q b n T i W:A.α)(S R:List Nat)(hSubset:∀s∈S,s∈R)
 (h:StateIn3514 A P q b n T i W S):StateIn3514 A P q b n T i W R:=by
  obtain ⟨s,hs,hbit⟩:=h
  exact ⟨s,hSubset s hs,hbit⟩
#print axioms threePositions3554
#print axioms stateSubset3554
end ATG.PAResearch.L3554
```
Cap covered patch: C3433_C3440/L3434/CapRewind3434.lean preamble before -- Actual finite tape, then only capRewind3434 theorem to before #print axioms witnessRead3434. Open L3514; rename capRewindCovered3554. Insert (∀j,leP A i j→ltP A j (sc M (A.add (sc M i) len))→StateIn3514 A P (num M q) (num M b) n T j W [s,rew0,rew1])∧ before EchoFrame return. Replace refine ⟨newCap,hNew,?_⟩ with:
```lean
  have hCovered(j:A.α)(hLo:leP A i j)(hHi:ltP A j (sc M (A.add (sc M i) len))):
      StateIn3514 A P (num M q) (num M b) n T j W [s,rew0,rew1]:=by
    rcases (le_lt_or_eq A C _ _).mp hLo with hlt|he
    · have hj0:leP A (sc M i) j:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hlt
      have hj1:leP A j (A.add (sc M i) len):=by
        rw [scEq3005 A P] at hHi
        exact (lt_succ_le A C _ _).mp hHi
      cases hc:newCap
      · simp only [hc,Bool.false_eq_true,if_false] at hOne
        have hSt:=rewindRange3546 A P raw q b rew0 dst0 hr0 len n T (sc M i) origin W F ip j
          hTrace hRew0 (lt_le A _ _ hEnd) hLenT hip hj0 hj1 hPayload hOne
        exact ⟨rew0,by simp,hSt⟩
      · simp only [hc,if_true] at hOne
        have hSt:=rewindRange3546 A P raw q b rew1 dst1 hr1 len n T (sc M i) origin W F ip j
          hTrace hRew1 (lt_le A _ _ hEnd) hLenT hip hj0 hj1 hPayload hOne
        exact ⟨rew1,by simp,hSt⟩
    · subst j;exact ⟨s,by simp,hFrame.1⟩
  refine ⟨newCap,hNew,hCovered,?_⟩
```
Keep rest, print theorem/end. Remove import lines from appended fragments.
literalEndCovered3554: C3441_C3448/L3442/LiteralEnd3434.lean preamble before structure LiteralEndCert3434, theorem literalEnd3434 only, rename; open L3442 L3514 L3554. Insert coverage before EchoFrame:
(∀j,leP A i j→ltP A j (sc M (A.add (sc M (sc M (sc M (sc M i)))) (A.succ v)))→ StateIn3514 A P (num M q) (num M b) n T j W [s,s1,s2,capS newHit,rew newHit false,rew newHit true])∧.
Replace from have h3:=strokeThree3426 through before have hip':
```lean
  have h3:=tokenThreeCovered3546 A P raw q b s s1 s2 (capS newHit) 2 1 2 tr 2 2
    hCert.live0 hCert.live1 hCert.live2 (by have hc:=hCert.capLive newHit;omega)
    n T origin i ip (sc M (sc M (sc M ip))) (sc M v) (sc M (sc M v)) W F hTrace hTime hh hIP
    h0 h1 h2 hReadOrig hFrame (hCert.endRows tr htr)
    (Or.inr (Or.inr ⟨rfl,rfl⟩)) (inputRight3442 A P n _ hIP)
  have hAt:EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (sc M (sc M i))) W
      (num M (capS newHit)) (sc M (sc M (sc M ip))) (sc M (A.succ v)):=by
    have he:sc M (sc M v)=sc M (A.succ v):=by rw [scEq3005 A P v]
    rw [←he]
    exact h3.2.2.2
```
Change obtain ⟨newCap,hC,hFinal⟩:=capRewind3434 to obtain ⟨newCap,hC,hCover,hFinal⟩:=capRewindCovered3554. Replace refine ⟨newHit,newCap,hNewHit,hC,?_⟩ with:
```lean
  refine ⟨newHit,newCap,hNewHit,hC,?_,?_⟩
  · intro j hLo hHi
    by_cases hEarly:ltP A j (sc M (sc M (sc M i)))
    · rcases threePositions3554 A P i j hLo hEarly with he|he|he
      · exact ⟨s,by simp,he.symm ▸ h3.1⟩
      · exact ⟨s1,by simp,he.symm ▸ h3.2.1⟩
      · exact ⟨s2,by simp,he.symm ▸ h3.2.2.1⟩
    · obtain ⟨u,hu,hBit⟩:=hCover j (not_lt_le A C _ _ hEarly) hHi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl <;> exact ⟨_,by simp,hBit⟩
```
Keep original cases newCap <;> exact hFinal; print/end.
FullLiteralCovered3554: C3441_C3448/L3442/FullLiteral3434.lean preamble before onePlus3434 + fullLiteral3434 only; open L3442,L3514,L3554. Rename, add (∀j,leP A start j→ltP A j (sc M (A.add (sc M (sc M (sc M (sc M (tripleAt3434 A P start v))))) (A.succ v)))→ StateIn3514 A P (num M q) (num M b) n T j W [s,s1,s2,capS newHit,rew newHit false,rew newHit true])∧ before EchoFrame. Change exact literalEnd3434 ... to obtain ⟨newHit,newCap,hNewHit,hNewCap,hCover,hFinal⟩:=literalEndCovered3554 ... . Append:
```lean
  refine ⟨newHit,newCap,hNewHit,hNewCap,?_,hFinal⟩
  intro j hLo hHi
  by_cases hEarly:ltP A j r
  · have hSt:=strokeRange3546 A P raw q b s s1 s2 hCert.live0 hCert.live1 hCert.live2 v n T start origin W F ip (M).one j
      hTrace hStroke hLo hEarly hb hi hh hRaw hp hFrame
    apply stateSubset3554 A P _ _ _ _ _ _ [s,s1,s2] _ _ hSt
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl <;> simp
  · exact hCover j (not_lt_le A C _ _ hEarly) hHi
```
SignPrelude: C3449_C3456/L3450/SignStart3442.lean preamble before noncomputable def next3_3442, then signPrelude3442 only before -- One complete literal; open L3514 L3554; rename. Insert (∀j,leP A i j→ltP A j (next3_3442 A P (next3_3442 A P i))→StateIn3514 A P (num M q) (num M b) n T j W [inside,sign1,sign2,first,f1,f2])∧ before EchoFrame. have hFirst:=tokenThree3442→have hFirst:=tokenThreeCovered3546; exact tokenThree3442→have hSecond:=tokenThreeCovered3546; hRead hFirst hCert.firstRows→hRead hFirst.2.2.2 hCert.firstRows. Append:
```lean
  refine ⟨?_,hSecond.2.2.2⟩
  intro j hLo hHi
  by_cases hEarly:ltP A j (next3_3442 A P i)
  · rcases threePositions3554 A P i j hLo hEarly with he|he|he
    · exact ⟨inside,by simp,he.symm ▸ hFirst.1⟩
    · exact ⟨sign1,by simp,he.symm ▸ hFirst.2.1⟩
    · exact ⟨sign2,by simp,he.symm ▸ hFirst.2.2.1⟩
  · rcases threePositions3554 A P (next3_3442 A P i) j (not_lt_le A C _ _ hEarly) hHi with he|he|he
    · exact ⟨first,by simp,he.symm ▸ hSecond.1⟩
    · exact ⟨f1,by simp,he.symm ▸ hSecond.2.1⟩
    · exact ⟨f2,by simp,he.symm ▸ hSecond.2.2.1⟩
```
clauseLiteralCovered3554: same SignStart3442 preamble, only clauseLiteral3442, rename, open L3514 L3554. Add (∀j,leP A i j→ltP A j (sc M (A.add (sc M (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) v))) (A.succ v)))→StateIn3514 A P (num M q) (num M b) n T j W [inside,sign1,sign2,first,f1,f2,stroke,s1,s2,capS newHit,rew newHit false,rew newHit true])∧ before EchoFrame. have hStartFrame:=signPrelude3442→obtain ⟨hCoverSign,hStartFrame⟩:=signPreludeCovered3554; exact fullLiteral3434→obtain ⟨newHit,newCap,hHit,hCap,hCoverLit,hDone⟩:=fullLiteralCovered3554. Append:
```lean
  refine ⟨newHit,newCap,hHit,hCap,?_,hDone⟩
  intro j hLo hHi
  by_cases hEarly:ltP A j start
  · have hSt:=hCoverSign j hLo hEarly
    apply stateSubset3554 A P _ _ _ _ _ _ [inside,sign1,sign2,first,f1,f2] _ _ hSt
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · have hSt:=hCoverLit j (not_lt_le A C _ _ hEarly) hHi
    apply stateSubset3554 A P _ _ _ _ _ _ [stroke,s1,s2,capS newHit,rew newHit false,rew newHit true] _ _ hSt
    intro u hu
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
```
Print/end for all. Native/exact grammar progress does not itself establish independence.
