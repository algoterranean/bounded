import ActualTokenRun3587
namespace ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem pairPosNumSucc3587(base:A.α)(k:Nat):
 pairPos3587 A base (num M (k+1))=A.succ (A.succ (pairPos3587 A base (num M k))):=by
 rw [numSucc2973 A P k,pairPosSucc3587 A P]
-- Finite (standard count) chain of actual plain tokens, arbitrary internal
-- tape positions. External induction is only on the fixed finite control chain;
-- nonstandard unary repeat uses actualTokenRun3587 above.
include P in
theorem actualPlainChain3587(raw:List Bool)(q b a0 r:Nat)(ss uu vv:Nat→Nat)
 (n T start ip W F base:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M q) (num M b) n T start (num M (ss 0)) ip W H0 V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 3)=base)(hEnd:leP A (pairPos3587 A start (num M r)) T)
 (hState:∀j,j≤r→ss j<q)
 (hRead:∀j,j<r→V (num M 3) (pairPos3587 A base (num M j))=num M (uu j)∧
   V (num M 3) (A.succ (pairPos3587 A base (num M j)))=num M (vv j))
 (hTable:∀j,j<r→StdPlainToken3587 raw q b (ss j) a0 (uu j) (vv j) (ss (j+1))):
 Frame3378 A P (num M q) (num M b) n T (pairPos3587 A start (num M r)) (num M (ss r)) ip W
  (atHead3555 A P H0 3 (pairPos3587 A base (num M r))) V:=by
 have all :∀j:Nat,j≤r→Frame3378 A P (num M q) (num M b) n T (pairPos3587 A start (num M j)) (num M (ss j)) ip W
   (atHead3555 A P H0 3 (pairPos3587 A base (num M j))) V:=by
   intro j;induction j with
   | zero =>
     intro hj
     change Frame3378 A P (num M q) (num M b) n T (pairPos3587 A start A.zero) (num M (ss 0)) ip W
       (atHead3555 A P H0 3 (pairPos3587 A base A.zero)) V
     rw [pairPosZero3587 A P,pairPosZero3587 A P,←hH,pairHeadNoop3587 A P];exact hBase
   | succ j ih =>
     intro hj
     have hPay:leP A (A.succ (A.succ (pairPos3587 A start (num M j)))) T:=by
       rw [←pairPosNumSucc3587 A P]
       apply le_trans A C _ _ _ _ hEnd
       apply pairPosLe3587 A P
       rcases Nat.lt_or_eq_of_le hj with he|he
       · exact lt_le A _ _ (numLt3362 A P (j+1) r he)
       · rw [he];exact le_refl A C _
     have hf:=ih (by omega)
     obtain ⟨hu,hv⟩:=hRead j (by omega)
     have hf':=actualPlainToken3587 A P raw q b (ss j) a0 (uu j) (vv j) (ss (j+1)) n T
       (pairPos3587 A start (num M j)) ip W F (pairPos3587 A base (num M j))
       (atHead3555 A P H0 3 (pairPos3587 A base (num M j))) V (hState j (by omega)) (by have h:=hState (j+1) hj;omega)
       hTrace hf hInput hIp hPay (by simp [atHead3555]) hu hv (hTable j (by omega))
     rw [←pairPosNumSucc3587 A P start j,←pairPosNumSucc3587 A P base j,pairHeadMerge3587 A P] at hf'
     exact hf'
 exact all r (by omega)
#print axioms pairPosNumSucc3587
#print axioms actualPlainChain3587
end ATG.PAResearch.Z3587
