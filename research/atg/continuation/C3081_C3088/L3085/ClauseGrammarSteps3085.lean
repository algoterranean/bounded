import GrammarBits3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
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
theorem openGrammarStep3085(F N t T x row W:A.α)(m:Nat)(hm:m<2)
    (h:GlobalRawCode M F N t (nv M 0))(hn:leP A (A.mul three N) T)
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))
    (f0:RowFrame3021 A P q b (A.mul three N) T x W row (A.succ (A.mul three t)) (num M (base m)) A.zero A.zero)
    (f1:RowFrame3021 A P q b (A.mul three N) T x W (sc M row) (A.succ (A.succ (A.mul three t))) (num M (first m 0)) A.zero A.zero)
    (f2:RowFrame3021 A P q b (A.mul three N) T x W (sc M (sc M row)) (A.succ (A.succ (A.succ (A.mul three t)))) (num M (second m 0)) A.zero A.zero)
    (f3:RowFrame3021 A P q b (A.mul three N) T x W (s3 row) (A.succ (s3 (A.mul three t))) (num M (base 2)) A.zero A.zero):
    ThreeSteps3077 A P (A.mul three N) T row W F:=by
  obtain ⟨hroom,h0,h1,h2⟩:=rawTokenPhysical3085 A P F N t 0 h
  exact openClauseFrames3085 A P (A.mul three N) T x row (A.mul three t) W F m hm hn hroom
    (fun hb=>by have he:=h0.mp hb;omega) (fun hb=>by have he:=h1.mp hb;omega) (fun hb=>by have he:=h2.mp hb;omega)
    hrank f0 f1 f2 f3

include P in
theorem closeGrammarStep3085(F N t T x row W:A.α)(sat:Bool)
    (h:GlobalRawCode M F N t (nv M 1))(hn:leP A (A.mul three N) T)
    (ht:leP A (oneA A) T)
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))
    (f0:RowFrame3021 A P q b (A.mul three N) T x W row (A.succ (A.mul three t)) (num M (base (clauseMode3077 sat))) A.zero A.zero)
    (f1:RowFrame3021 A P q b (A.mul three N) T x W (sc M row) (A.succ (A.succ (A.mul three t))) (num M (first (clauseMode3077 sat) 0)) A.zero A.zero)
    (f2:RowFrame3021 A P q b (A.mul three N) T x W (sc M (sc M row)) (A.succ (A.succ (A.succ (A.mul three t)))) (num M (second (clauseMode3077 sat) 0)) A.zero A.zero)
    (f3:RowFrame3021 A P q b (A.mul three N) T x W (s3 row)
      (if sat then A.succ (s3 (A.mul three t)) else s3 (A.mul three t)) (num M (if sat then base 1 else 6)) (if sat then A.zero else oneA A) A.zero):
    ThreeSteps3077 A P (A.mul three N) T row W F:=by
  obtain ⟨hroom,h0,h1,h2⟩:=rawTokenPhysical3085 A P F N t 1 h
  exact closeClauseFrames3085 A P (A.mul three N) T x row (A.mul three t) W F sat hn hroom ht
    (fun hb=>by have he:=h0.mp hb;omega) (fun hb=>by have he:=h1.mp hb;omega) (h2.mpr (by decide))
    hrank f0 f1 f2 f3

#print axioms openGrammarStep3085
#print axioms closeGrammarStep3085
end ATG.PAResearch.L2781
