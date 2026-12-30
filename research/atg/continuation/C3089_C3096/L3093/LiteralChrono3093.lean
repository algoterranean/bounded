import CountInterval3093
import GrammarLiteral3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (beta)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "three" => num M 3
local notation "s3" => fun z=>sc M (sc M (sc M z))

-- At the start of each clause or literal (not interior strokes),
-- physical time relative to the parser origin is 3*t plus the
-- number of earlier stroke tokens. Each completed literal rewinds
-- exactly one step per stroke, so no explicit external segment list.
noncomputable def parserTime3093(u v t:A.α):A.α:=A.add (A.mul three t) (beta E u v t)

include P in
theorem strokeCountNot3093(F N u v i:A.α)(h:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hi:ltP A i N)(hn:¬isStroke3093 A P F i):beta E u v (A.succ i)=beta E u v i:=by
  classical
  rw [strokePrefixStep3093 A P F N u v i h hi,if_neg hn]

-- Actual literal source supplies exact count increment, even for an
-- internally nonstandard unary name. Use actual original RawLiteralI.
include P in
theorem literalCount3093(F N start L i a pol u v:A.α)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hlit:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol):
    let t:=A.add start i
    let e:=A.add (A.succ t) (A.succ a)
    leP A (A.succ e) N∧beta E u v (A.succ e)=A.add (beta E u v t) (A.succ a):=by
  dsimp only
  let t:=A.add start i
  let e:=A.add (A.succ t) (A.succ a)
  obtain ⟨hs,he,hst⟩:=hlit
  have ht:ltP A t N∧¬isStroke3093 A P F t:=by
    rcases hs with h|h
    · have hh:=h.2.2
      exact ⟨(strictPA3085 A P _ _).mp hh.1,fun hv=>by have he:3=4:=(rawIsStroke3093 A P F N t 3 hh).mp hv;omega⟩
    · have hh:=h.2.2
      exact ⟨(strictPA3085 A P _ _).mp hh.1,fun hv=>by have he:2=4:=(rawIsStroke3093 A P F N t 2 hh).mp hv;omega⟩
  have hEnd:GlobalRawCode M F N e (nv M 5):=by
    have hh:=he.2
    change GlobalRawCode M F N (A.add start (A.add i (A.add a (nv M 2)))) (nv M 5) at hh
    have htwo:A.add a (nv M 2)=A.succ (A.succ a):=by
      rw [numNV3085 A P,show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
    rw [←add_assoc A C,htwo] at hh
    unfold e t
    rw [succ_add A C,←(C).addS]
    exact hh
  have heN:ltP A e N:=(strictPA3085 A P _ _).mp hEnd.1
  have hEndN:leP A (A.succ e) N:=(succ_le_lt A C _ _).mpr heN
  have hEndCount:=strokeCountNot3093 A P F N u v e hcount heN
    (fun hv=>by have hf:5=4:=(rawIsStroke3093 A P F N e 5 hEnd).mp hv;omega)
  have hFirstCount:=strokeCountNot3093 A P F N u v t hcount ht.1 ht.2
  have hmid:=allStrokeInterval3093 A P F N u v (A.succ t) (A.succ a) hcount (lt_le A _ _ heN) (by
    intro k hk
    have hk1:leP A (oneA A) (A.succ k):=⟨k,by rw [add_comm A C,add_one A C]⟩
    have hk2:(M).le (A.succ k) (suc M a):=by rw [show suc M a=A.succ a from scEq3005 A P a];exact (succ_le_lt A C _ _).mpr hk
    have hh:GlobalRawCode M F N (A.add start (A.add i (A.succ k))) (nv M 4):=(hst (A.succ k) hk1 hk2).2
    rw [←add_assoc A C,(C).addS,←succ_add A C] at hh
    exact (rawIsStroke3093 A P F N (A.add (A.succ t) k) 4 hh).mpr rfl)
  change beta E u v e=A.add (beta E u v (A.succ t)) (A.succ a) at hmid
  exact ⟨hEndN,hEndCount.trans (hmid.trans (congrArg (fun z=>A.add z (A.succ a)) hFirstCount))⟩

-- Chronology of the actual physical opening and successful closing
-- tokens: three native steps and no work-head rewind contribution.
include P in
theorem simpleTokenChrono3093(F N u v t:A.α)(c:Nat)(hc:c=0∨c=1)
    (h:GlobalRawCode M F N t (nv M c))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v):
    parserTime3093 A P u v (A.succ t)=s3 (parserTime3093 A P u v t):=by
  have ht:ltP A t N:=(strictPA3085 A P _ _).mp h.1
  have hn:¬isStroke3093 A P F t:=fun hs=>by have he: c=4:=(rawIsStroke3093 A P F N t c h).mp hs;omega
  unfold parserTime3093
  rw [strokeCountNot3093 A P F N u v t hcount ht hn,tokenAdvance3085 A P]
  simp only [scEq3005 A P,succ_add A C]

-- Literal duration is exactly three sign steps, 3*(a+1) stroke
-- steps, three end steps and a+1 rewind steps (including origin).
include P in
theorem literalChrono3093(F N start L i a pol u v:A.α)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hlit:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol):
    let t:=A.add start i
    let e:=A.add (A.succ t) (A.succ a)
    parserTime3093 A P u v (A.succ e)=A.add (s3 (A.add (s3 (parserTime3093 A P u v t)) (A.mul three (A.succ a)))) (A.succ a):=by
  dsimp only
  obtain ⟨_,hc⟩:=literalCount3093 A P F N start L i a pol u v hcount hlit
  unfold parserTime3093
  rw [hc,tokenAdvance3085 A P,mul_add A C,tokenAdvance3085 A P]
  simp only [scEq3005 A P,succ_add A C,(C).addS]
  -- The two reorderings of the paid prefix count and stroke duration
  -- are just associativity/commutativity of actual internal addition.
  congr 1
  congr 1
  congr 1
  repeat rw [←add_assoc A C]
  rw [add_assoc A C (A.mul three (A.add start i)) (A.mul three (A.succ a)) (beta E u v (A.add start i)),add_comm A C (A.mul three (A.succ a)) (beta E u v (A.add start i)),←add_assoc A C (A.mul three (A.add start i)) (beta E u v (A.add start i)) (A.mul three (A.succ a))]

#print axioms literalCount3093
#print axioms simpleTokenChrono3093
#print axioms literalChrono3093
end ATG.PAResearch.L2781
