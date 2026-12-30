import GrammarBits3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
local notation "s3" => fun z=>sc M (sc M (sc M z))
local notation "three" => num M 3

include P in
theorem rawStrokeAddress3085(base k:A.α):
    A.mul three (A.add base (A.succ k))=A.add (s3 (A.mul three base)) (A.mul three k):=by
  rw [show A.add base (A.succ k)=A.add (A.succ base) k by rw [(C).addS,succ_add A C],mul_add A C,tokenAdvance3085 A P]

-- Exact historical RawLiteralI grammar supplies every physical bit
-- used by the same-W native literal proof. Token indices and name
-- are genuinely internal PA elements.
include P in
theorem literalSpelling3085(F N start L i a:A.α)(pos:Bool)
    (h:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a (if pos then (M).one else (M).zero)):
    let j:=A.mul three (A.add start i)
    let n:=A.mul three N
    ltP A (A.succ (A.succ j)) n∧¬(M).bit j F∧(M).bit (A.succ j) F∧
    dataBit3037 A P F (A.succ (A.succ j)) (signBit3077 pos)∧
    (∀k,ltP A k (A.succ a)→
      let u:=A.add (s3 j) (A.mul three k)
      ltP A (A.succ (A.succ u)) n∧(M).bit u F∧¬(M).bit (A.succ u) F∧¬(M).bit (A.succ (A.succ u)) F)∧
    (let v:=A.add (s3 j) (A.mul three (A.succ a))
     ltP A (A.succ (A.succ v)) n∧(M).bit v F∧¬(M).bit (A.succ v) F∧(M).bit (A.succ (A.succ v)) F):=by
  dsimp only
  obtain ⟨hs,he,hr⟩:=h
  have sign:GlobalRawCode M F N (A.add start i) (nv M (if pos then 2 else 3)):=by
    cases pos
    · rcases hs with h|h
      · exact h.2.2
      · exact False.elim ((C).noZero _ h.1.symm)
    · rcases hs with h|h
      · exact False.elim ((C).noZero _ h.1)
      · exact h.2.2
  obtain ⟨hroom,hb0,hb1,hb2⟩:=rawTokenPhysical3085 A P F N (A.add start i) (if pos then 2 else 3) sign
  refine ⟨hroom,?_,?_,?_,?_,?_⟩
  · intro hh
    have he:=hb0.mp hh
    cases pos <;> simp at he
  · apply hb1.mpr
    cases pos <;> decide
  · cases pos
    · exact Or.inr ⟨rfl,hb2.mpr (by decide)⟩
    · exact Or.inl ⟨rfl,fun ht=>by have he:=hb2.mp ht;simp at he⟩
  · intro k hk
    have h1:leP A (oneA A) (A.succ k):=⟨k,by rw [add_comm A C,add_one A C]⟩
    have h2:leP A (A.succ k) (A.succ a):=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) (le_refl A C _)
    have h2':(M).le (A.succ k) (suc M a):=by rw [show suc M a=A.succ a from scEq3005 A P a];exact h2
    have hh:= (hr (A.succ k) h1 h2').2
    change GlobalRawCode M F N (A.add start (A.add i (A.succ k))) (nv M 4) at hh
    rw [←add_assoc A C] at hh
    obtain ⟨r,h0,h1,h2⟩:=rawTokenPhysical3085 A P F N _ 4 hh
    rw [rawStrokeAddress3085 A P] at r h0 h1 h2
    exact ⟨r,h0.mpr (by decide),fun hb=>by have e:=h1.mp hb;omega,fun hb=>by have e:=h2.mp hb;omega⟩
  · have hh:=he.2
    change GlobalRawCode M F N (A.add start (A.add i (A.add a (nv M 2)))) (nv M 5) at hh
    have htwo:A.add a (nv M 2)=A.succ (A.succ a):=by
      rw [numNV3085 A P,show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
    rw [←add_assoc A C,htwo] at hh
    obtain ⟨r,h0,h1,h2⟩:=rawTokenPhysical3085 A P F N _ 5 hh
    rw [rawStrokeAddress3085 A P] at r h0 h1 h2
    exact ⟨r,h0.mpr (by decide),fun hb=>by have e:=h1.mp hb;omega,h2.mpr (by decide)⟩

include P in
theorem literalRunFromGrammar3085(F N start L i a x T row:A.α)(sat pos val:Bool)
    (h:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a (if pos then (M).one else (M).zero))
    (hn:leP A (A.mul three N) T)(ha:ltP A a (A.mul three N))
    (hv:((M).bit a x↔val=true))
    (hfinal:leP A (A.add (s3 (A.add (s3 row) (A.mul three (A.succ a)))) (A.succ a)) T):
    let j:=A.mul three (A.add start i)
    let n:=A.mul three N
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      LiteralFrames3077 A P n T x row j a W sat pos val∧
      ThreeSteps3077 A P n T row W F∧
      (∀k,ltP A k (A.succ a)→ThreeSteps3077 A P n T (A.add (s3 row) (A.mul three k)) W F)∧
      ThreeSteps3077 A P n T (A.add (s3 row) (A.mul three (A.succ a))) W F∧
      (∀k,leP A k a→Eval M (stepEnvI M q b n T (A.add (s3 (A.add (s3 row) (A.mul three (A.succ a)))) k) A.zero)
        (stringsI M codeW W F) (dynStep .decision (free 4) 0)):=by
  obtain ⟨hsr,hs0,hs1,hs2,hstr,her,he0,he1,he2⟩:=literalSpelling3085 A P F N start L i a pos h
  exact literalRun3077 A P (A.mul three N) T x row (A.mul three (A.add start i)) a F sat pos val hn ha hfinal
    hsr hs0 hs1 hs2 hstr her he0 he1 he2 hv

#print axioms rawStrokeAddress3085
#print axioms literalSpelling3085
#print axioms literalRunFromGrammar3085
end ATG.PAResearch.L2781
