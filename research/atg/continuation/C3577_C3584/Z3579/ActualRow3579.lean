import LaneIP3579
namespace ATG.PAResearch.Z3579
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual selected raw finite historical table row, any input move and
-- arbitrary simultanous five-work writes/movements.
def StdPhysicalRow3579(raw:List Bool)(q b s a0 w0 w1 w2 w3 w4 dst im:Nat)(wr mv:Nat→Nat):Prop:=
 let r:=stdScan3362 s a0 w0 w1 w2 w3 w4
 beValue (stdDest3362 raw q b r)=dst∧
 StdPair3362 raw (stdAction3362 q b r 5) im∧
 (∀j,j<5→StdPair3362 raw (stdAction3362 q b r j) (wr j))∧
 (∀j,j<5→StdPair3362 raw (stdAction3362 q b r (6+j)) (mv j))

include P in
theorem actualPhysicalRow3579(raw:List Bool)(q b s a0 w0 w1 w2 w3 w4 dst im:Nat)(wr mv:Nat→Nat)
 (n T i ip ip' W F:A.α)(H H':A.α→A.α)(V V':A.α→A.α→A.α)
 (hs:s<q)(hdst:dst≤q+1)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hf:Frame3378 A P (num M q) (num M b) n T i (num M s) ip W H V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (h0:V (num M 0) (H (num M 0))=num M w0)
 (h1:V (num M 1) (H (num M 1))=num M w1)
 (h2:V (num M 2) (H (num M 2))=num M w2)
 (h3:V (num M 3) (H (num M 3))=num M w3)
 (h4:V (num M 4) (H (num M 4))=num M w4)
 (hTable:StdPhysicalRow3579 raw q b s a0 w0 w1 w2 w3 w4 dst im wr mv)
 (hIM:inputMoveI M ip ip' (num M im) (sc M n))
 (hMove:∀j,j<5→moveI M (H (num M j)) (H' (num M j)) (num M (mv j)))
 (hNew:∀j p,ltP A j (num M 5)→leP A p T→
    (p=H j→V' j p=laneMv3555 A P wr j)∧(p≠H j→V' j p=V j p)):
 Frame3378 A P (num M q) (num M b) n T (A.succ i) (num M dst) ip' W H' V':=by
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨hDest,hI,hWr,hMv⟩:=hTable
 let r:=num M (stdScan3362 s a0 w0 w1 w2 w3 w4)
 have hS:=scan3378 A P raw q b s dst a0 w0 w1 w2 w3 w4 n T i ip W F H V hs hdst hTrace hi hf hInput hIp h0 h1 h2 h3 h4 hDest
 have hFin(j:A.α)(hj:ltP A j (num M 5)):∃k:Nat,k<5∧j=num M k:=by
   obtain ⟨k,hk,he⟩:=finiteIndex2973 A P j 5 (lt_le A _ _ hj)
   refine ⟨k,?_,he⟩
   by_contra h
   have hk':k=5:=by omega
   subst k;rw [he] at hj;exact lt_irrefl A C _ hj
 have hW:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q' b' r j) (laneMv3555 A P wr j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [laneMvExact3555 A P wr k hk,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ (hWr k hk)
 have hM:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q' b' r ((M).add (sc M (num M 5)) j)) (laneMv3555 A P mv j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [laneMvExact3555 A P mv k hk,moveField3370 A P,actionNum3362 A P]
   exact embeddedPair3362 A P raw _ _ (hMv k hk)
 have hHead:∀j,ltP A j (num M 5)→moveI M (H j) (H' j) (laneMv3555 A P mv j):=by
   intro j hj;obtain ⟨k,hk,rfl⟩:=hFin j hj
   rw [laneMvExact3555 A P mv k hk];exact hMove k hk
 have hIA:pairAtI M e (actionAtI M q' b' r (num M 5)) (num M im):=by
   rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hI
 have hf':=frameAdvance3378 A P q' b' n T i r e W (num M s) (num M dst) ip ip' (num M im) H H'
   (laneMv3555 A P wr) (laneMv3555 A P mv) V V' hf hShape hS.2.2 hS.2.1 hIA hIM hS.1 hW hM hHead hNew
 rw [scEq3005 A P] at hf';exact hf'

#print axioms actualPhysicalRow3579
end ATG.PAResearch.Z3579
