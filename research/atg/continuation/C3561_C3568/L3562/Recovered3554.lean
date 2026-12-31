import Recovered3546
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


namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.PAResearch.L3514
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem capRewindCovered3554(raw:List Bool)(q b s rew0 rew1 dst0 dst1:Nat)(oldCap:Bool)
    (hs:s<q)(hr0:rew0<q)(hr1:rew1<q)(hd0:dst0≤q+1)(hd1:dst1≤q+1)
    (n T i origin ip W F w width len:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hEnd:ltP A (A.add (sc M i) len) T)(hWidth:leP A (sc M width) T)(hLen:leP A len width)(hip:leP A ip (sc M n))
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s) ip (sc M len))
    (hCap:StdCap3434 raw q b s rew0 rew1 oldCap)
    (hRew0:StdRew3434 raw q b rew0 dst0)(hRew1:StdRew3434 raw q b rew1 dst1):
    ∃newCap:Bool,(newCap=true↔oldCap=true∨len=width)∧
      (∀j,leP A i j→ltP A j (sc M (A.add (sc M i) len))→
        StateIn3514 A P (num M q) (num M b) n T j W [s,rew0,rew1])∧
      EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (A.add (sc M i) len)) W
        (num M (if newCap then dst1 else dst0)) ip A.zero:=by
  have hi:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
    (le_trans A C _ _ _ (add_ge_left A (sc M i) len) (lt_le A _ _ hEnd))
  have hHo:leP A (sc M len) T:=by
    obtain ⟨d,hd⟩:=hLen
    apply le_trans A C _ _ _ (show leP A (sc M len) (sc M width) from ?_) hWidth
    rw [scEq3005 A P len,scEq3005 A P width]
    exact ⟨d,by rw [succ_add A C,hd]⟩
  have hLenT:leP A len T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hHo
  have hPayload:∀p,ltP A p len→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr):=by
    intro p hp
    obtain ⟨tr,ht,hr,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ p hTape (lt_le_trans A C _ _ _ hp hLen)
    exact ⟨tr,ht,hr⟩
  obtain ⟨tr,htr,hRead,hEq⟩:=capRead3434 A P _ _ _ _ _ _ _ _ _ hTape hLen
  let newCap:=oldCap || tr==2
  have hNew:(newCap=true↔oldCap=true∨len=width):=by
    simp [newCap,hEq]
  have hOne:=verifierLeft3426 A P raw q b s (if newCap then rew1 else rew0) tr hs (by split <;> omega)
    n T origin i ip len W F hTrace hi hHo hip (inputSymbolExists3434 A P n ip F hip) hRead hFrame (fun a ha=>hCap a tr ha htr)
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
  cases hc:newCap
  · simp only [hc,Bool.false_eq_true,if_false] at hOne ⊢
    exact rewindExit3434 A P raw q b rew0 dst0 hr0 hd0 len n T (sc M i) origin W F ip hTrace hRew0 hEnd hLenT hip hPayload hTape.1 hOne
  · simp only [hc,if_true] at hOne ⊢
    exact rewindExit3434 A P raw q b rew1 dst1 hr1 hd1 len n T (sc M i) origin W F ip hTrace hRew1 hEnd hLenT hip hPayload hTape.1 hOne
#print axioms capRewindCovered3554
end ATG.PAResearch.L3434


namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.PAResearch.L3442 ATG.PAResearch.L3514 ATG.PAResearch.L3554
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem literalEndCovered3554(raw:List Bool)(q b s s1 s2 sg:Nat)(hit cap:Bool)
    (capS:Bool→Nat)(rew dst:Bool→Bool→Nat)
    (n T i origin ip W F w width v:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hCert:LiteralEndCert3434 raw q b s s1 s2 sg hit cap capS rew dst)(hsg:sg≤1)
    (hV:ltP A v width)(hWidth:leP A (sc M width) T)
    (hEnd:ltP A (A.add (sc M (sc M (sc M (sc M i)))) (A.succ v)) T)
    (hIP:ltP A (sc M (sc M ip)) (sc M n))
    (h0:inputSymbolI M n ip (num M 2) F)
    (h1:inputSymbolI M n (sc M ip) (num M 1) F)
    (h2:inputSymbolI M n (sc M (sc M ip)) (num M 2) F)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s) ip (sc M v)):
    ∃newHit newCap:Bool,
      (newHit=true↔hit=true∨(if sg=1 then (M).bit v w else ¬(M).bit v w))∧
      (newCap=true↔cap=true∨A.succ v=width)∧
      (∀j,leP A i j→ltP A j (sc M (A.add (sc M (sc M (sc M (sc M i)))) (A.succ v)))→
        StateIn3514 A P (num M q) (num M b) n T j W [s,s1,s2,capS newHit,rew newHit false,rew newHit true])∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (sc M (A.add (sc M (sc M (sc M (sc M i)))) (A.succ v))) W
        (num M (dst newHit newCap)) (sc M (sc M (sc M ip))) A.zero:=by
  classical
  have hLen:leP A (A.succ v) width:=(succ_le_lt A C _ _).mpr hV
  have hh:leP A (sc M v) T:=by
    rw [scEq3005 A P]
    exact le_trans A C _ _ _ hLen (le_trans A C _ _ _ (show leP A width (sc M width) from by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth)
  obtain ⟨tr,htr,hReadOrig,hbit⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ _ hTape hV
  have hKeep:=hFrame.2.2.2
  have hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i J (sc M v)) (num M tr):=
    (pairTransport3245 A P W W _ _ _ (hKeep _ hh).1 (hKeep _ hh).2).mp hReadOrig
  let newHit:=hit || tr==sg
  have hNewHit:newHit=true↔hit=true∨(if sg=1 then (M).bit v w else ¬(M).bit v w):=by
    have he:tr=sg↔(if sg=1 then (M).bit v w else ¬(M).bit v w):=by
      interval_cases sg
      · simp only [Nat.zero_ne_one,if_false]
        constructor
        · intro ht hb
          have he:=hbit.mpr hb
          omega
        · intro hn
          have ht:tr≠1:=fun he=>hn (hbit.mp he)
          omega
      · simpa using hbit
    simp [newHit,he]
  have ltSc(x:A.α):ltP A x (sc M x):=by rw [scEq3005 A P];exact lt_self_succ A C _
  have hTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (ltSc _) (le_trans A C _ _ _
    (lt_le A _ _ (ltSc _)) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd)))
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
  have hip':leP A (sc M (sc M (sc M ip))) (sc M n):=by
    rw [scEq3005 A P (sc M (sc M ip))]
    exact (succ_le_lt A C _ _).mpr hIP
  obtain ⟨newCap,hC,hCover,hFinal⟩:=capRewindCovered3554 A P raw q b (capS newHit) (rew newHit false) (rew newHit true)
    (dst newHit false) (dst newHit true) cap (hCert.capLive _) (hCert.rewLive _ _) (hCert.rewLive _ _) (hCert.dstBound _ _) (hCert.dstBound _ _)
    n T (sc M (sc M (sc M i))) origin (sc M (sc M (sc M ip))) W F w width (A.succ v)
    hTrace hEnd hWidth hLen hip' hTape hAt (hCert.capRows newHit) (hCert.rewRows newHit false) (hCert.rewRows newHit true)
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
  cases newCap <;> exact hFinal
#print axioms literalEndCovered3554
end ATG.PAResearch.L3434



namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.PAResearch.L3442 ATG.PAResearch.L3514 ATG.PAResearch.L3554
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem fullLiteralCovered3554(raw:List Bool)(q b s s1 s2 sg:Nat)(hit cap:Bool)
    (capS:Bool→Nat)(rew dst:Bool→Bool→Nat)
    (n T start origin ip W F w width v:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hCert:LiteralEndCert3434 raw q b s s1 s2 sg hit cap capS rew dst)(hsg:sg≤1)
    (hStroke:StdStrokeRepeat3434 raw q b s s1 s2)
    (hV:ltP A v width)(hWidth:leP A (sc M width) T)
    (hRaw:RawStrokeRun3434 A P n ip F v)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin start W (num M s) ip (M).one)
    (hEnd:ltP A (A.add (sc M (sc M (sc M (sc M (tripleAt3434 A P start v))))) (A.succ v)) T)
    (hIP:ltP A (sc M (sc M (tripleAt3434 A P ip v))) (sc M n))
    (h0:inputSymbolI M n (tripleAt3434 A P ip v) (num M 2) F)
    (h1:inputSymbolI M n (sc M (tripleAt3434 A P ip v)) (num M 1) F)
    (h2:inputSymbolI M n (sc M (sc M (tripleAt3434 A P ip v))) (num M 2) F):
    ∃newHit newCap:Bool,
      (newHit=true↔hit=true∨(if sg=1 then (M).bit v w else ¬(M).bit v w))∧
      (newCap=true↔cap=true∨A.succ v=width)∧
      (∀j,leP A start j→ltP A j (sc M (A.add (sc M (sc M (sc M (sc M (tripleAt3434 A P start v))))) (A.succ v)))→
        StateIn3514 A P (num M q) (num M b) n T j W [s,s1,s2,capS newHit,rew newHit false,rew newHit true])∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (sc M (A.add (sc M (sc M (sc M (sc M (tripleAt3434 A P start v))))) (A.succ v))) W
        (num M (dst newHit newCap)) (sc M (sc M (sc M (tripleAt3434 A P ip v)))) A.zero:=by
  have sub(x:A.α):leP A x (sc M x):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  let r:=tripleAt3434 A P start v
  let p:=tripleAt3434 A P ip v
  have hb:leP A r T:=le_trans A C _ _ _ (sub _) (le_trans A C _ _ _ (sub _) (le_trans A C _ _ _ (sub _) (le_trans A C _ _ _ (sub _)
    (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd)))))
  have hi:leP A p (sc M n):=le_trans A C _ _ _ (sub _) (le_trans A C _ _ _ (sub _) (lt_le A _ _ hIP))
  have hh:leP A (A.add (M).one v) T:=by
    rw [onePlus3434 A P,scEq3005 A P]
    have hv:leP A (A.succ v) width:=(succ_le_lt A C _ _).mpr hV
    exact le_trans A C _ _ _ hv (le_trans A C _ _ _ (sub _) hWidth)
  have hp:∀j,ltP A j v→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (A.add (M).one j)) (num M tr):=by
    intro j hj
    rw [onePlus3434 A P]
    obtain ⟨tr,ht,hr,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ _ hTape (lt_trans A C _ _ _ hj hV)
    exact ⟨tr,ht,hr⟩
  have hs:=strokeAll3434 A P raw q b s s1 s2 hCert.live0 hCert.live1 hCert.live2 v n T start origin W F ip (M).one v
    hTrace hStroke (le_refl A C _) hb hi hh hRaw hp hFrame
  unfold StrokeCore3434 at hs
  rw [onePlus3434 A P] at hs
  obtain ⟨newHit,newCap,hNewHit,hNewCap,hCover,hFinal⟩:=literalEndCovered3554 A P raw q b s s1 s2 sg hit cap capS rew dst n T r origin p W F w width v hTrace hCert hsg
    hV hWidth hEnd hIP h0 h1 h2 hTape hs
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
#print axioms fullLiteralCovered3554
end ATG.PAResearch.L3434



namespace ATG.PAResearch.L3442
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434
open ATG.PAResearch.L3514 ATG.PAResearch.L3554
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem signPreludeCovered3554(raw:List Bool)(q b inside sign1 sign2 first f1 f2 stroke sg:Nat)
    (n T origin i ip W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hCert:StdSignPrelude3442 raw q b inside sign1 sign2 first f1 f2 stroke sg)
    (hTime:ltP A (sc M (sc M (next3_3442 A P i))) T)
    (hRawSign:RawToken3442 A P n F ip 1 2 (if sg=1 then 1 else 2))
    (hRawFirst:RawToken3442 A P n F (next3_3442 A P ip) 2 1 1)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M inside) ip A.zero):
    (∀j,leP A i j→ltP A j (next3_3442 A P (next3_3442 A P i))→
       StateIn3514 A P (num M q) (num M b) n T j W [inside,sign1,sign2,first,f1,f2])∧
    EchoFrame3426 A P (num M q) (num M b) n T origin (next3_3442 A P (next3_3442 A P i)) W
      (num M stroke) (next3_3442 A P (next3_3442 A P ip)) (M).one:=by
  obtain ⟨hp0,ha0,ha1,ha2⟩:=hRawSign
  have hi0:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P i)
    (le_trans A C _ _ _ (scLe3442 A P _) (le_trans A C _ _ _ (scLe3442 A P _) (lt_le A _ _ hTime)))
  have hFirst:=tokenThreeCovered3546 A P raw q b inside sign1 sign2 first 1 2 (if sg=1 then 1 else 2) 2 1 2
    hCert.insideLive hCert.signLive1 hCert.signLive2 (by have ht:=hCert.firstLive;omega)
    n T origin i ip (next3_3442 A P ip) A.zero A.zero W F hTrace hi0 (zero_le A C _) hp0 ha0 ha1 ha2 hRead hBase hCert.signRows
    (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (inputRight3442 A P n _ hp0)
  obtain ⟨hp1,hb0,hb1,hb2⟩:=hRawFirst
  have hSecond:=tokenThreeCovered3546 A P raw q b first f1 f2 stroke 2 1 1 2 2 2
    hCert.firstLive hCert.f1Live hCert.f2Live (by have ht:=hCert.strokeLive;omega)
    n T origin (next3_3442 A P i) (next3_3442 A P ip) (next3_3442 A P (next3_3442 A P ip)) A.zero (M).one W F
    hTrace hTime (zero_le A C _) hp1 hb0 hb1 hb2 hRead hFirst.2.2.2 hCert.firstRows
    (Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩)) (inputRight3442 A P n _ hp1)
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
#print axioms signPreludeCovered3554
end ATG.PAResearch.L3442



namespace ATG.PAResearch.L3442
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434
open ATG.PAResearch.L3514 ATG.PAResearch.L3554
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

include P in
theorem clauseLiteralCovered3554(raw:List Bool)(q b inside sign1 sign2 first f1 f2 stroke s1 s2 sg:Nat)(hit cap:Bool)
    (capS:Bool→Nat)(rew dst:Bool→Bool→Nat)
    (n T origin i ip W F w width v:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hPrelude:StdSignPrelude3442 raw q b inside sign1 sign2 first f1 f2 stroke sg)
    (hLiteral:LiteralEndCert3434 raw q b stroke s1 s2 sg hit cap capS rew dst)(hsg:sg≤1)
    (hStroke:StdStrokeRepeat3434 raw q b stroke s1 s2)
    (hV:ltP A v width)(hWidth:leP A (sc M width) T)
    (hRawSign:RawToken3442 A P n F ip 1 2 (if sg=1 then 1 else 2))
    (hRawFirst:RawToken3442 A P n F (next3_3442 A P ip) 2 1 1)
    (hRawStroke:RawStrokeRun3434 A P n (next3_3442 A P (next3_3442 A P ip)) F v)
    (hRawEnd:RawToken3442 A P n F (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) v) 2 1 2)
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hBase:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M inside) ip A.zero)
    (hEnd:ltP A (A.add (sc M (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) v))) (A.succ v)) T):
    ∃newHit newCap:Bool,
      (newHit=true↔hit=true∨(if sg=1 then (M).bit v w else ¬(M).bit v w))∧
      (newCap=true↔cap=true∨A.succ v=width)∧
      (∀j,leP A i j→ltP A j (sc M (A.add (sc M (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) v))) (A.succ v)))→
        StateIn3514 A P (num M q) (num M b) n T j W [inside,sign1,sign2,first,f1,f2,stroke,s1,s2,capS newHit,rew newHit false,rew newHit true])∧
      EchoFrame3426 A P (num M q) (num M b) n T origin
        (sc M (A.add (sc M (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P i)) v))) (A.succ v))) W
        (num M (dst newHit newCap)) (next3_3442 A P (tripleAt3434 A P (next3_3442 A P (next3_3442 A P ip)) v)) A.zero:=by
  let start:=next3_3442 A P (next3_3442 A P i)
  let qip:=next3_3442 A P (next3_3442 A P ip)
  let endRow:=tripleAt3434 A P start v
  have hStart:leP A start endRow:=add_ge_left A _ _
  have hEndB:leP A endRow T:=le_trans A C _ _ _ (next3Le3442 A P _)
    (le_trans A C _ _ _ (scLe3442 A P _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hEnd)))
  have hTime:ltP A (sc M (sc M (next3_3442 A P i))) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) (le_trans A C _ _ _ hStart hEndB)
  obtain ⟨hCoverSign,hStartFrame⟩:=signPreludeCovered3554 A P raw q b inside sign1 sign2 first f1 f2 stroke sg n T origin i ip W F hTrace
    hPrelude hTime hRawSign hRawFirst hTape.1 hBase
  obtain ⟨hIP,h0,h1,h2⟩:=hRawEnd
  obtain ⟨newHit,newCap,hHit,hCap,hCoverLit,hDone⟩:=fullLiteralCovered3554 A P raw q b stroke s1 s2 sg hit cap capS rew dst n T start origin qip W F w width v hTrace hLiteral hsg hStroke
    hV hWidth hRawStroke hTape hStartFrame hEnd hIP h0 h1 h2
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
#print axioms clauseLiteralCovered3554
end ATG.PAResearch.L3442
