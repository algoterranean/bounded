import FullCoverage3133
import FrameShape3021
import ShapeAgreement3173
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3
local notation "q" => num M 66
include P in
theorem sumMono3181(a b c d:A.α)(ha:leP A a b)(hc:leP A c d):leP A (A.add a c) (A.add b d):=by
  have hh:=add_mono_left A C _ _ c ha
  rw [add_comm A C c a,add_comm A C c b] at hh
  exact le_trans A C _ _ _ hh (add_mono_left A C _ _ b hc)
include P in
theorem succMono3181(a z:A.α)(h:leP A a z):leP A (A.succ a) (A.succ z):=by
  obtain ⟨d,hd⟩:=h
  exact ⟨d,by rw [succ_add A C,hd]⟩
include P in
theorem phaseRange3181(p s h row r0 h0 p0:A.α)(base0 d1 d2:Nat)
    (g:phaseGraph3101 A p s h row r0 h0 (num M base0) p0 (num M d1) (num M d2))
    (hb:base0<66)(h1:base0+d1<66)(h2:base0+d2<66):
    p=p0∧ltP A s q∧leP A h (A.add h0 three):=by
  obtain ⟨k,hk,_,hh,hs,hp⟩:=(phaseTag3109 A P _ _ _ _ _ _ _ _ _ _).mp g
  have hs':ltP A s q:=by
    have h:k=0∨k=1∨k=2:=by omega
    rcases h with rfl|rfl|rfl
    · rw [hs];simp only [if_true]
      rw [numSucc2973 A P 65];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    · rw [hs];simp only [Nat.reduceEqDiff,if_false,if_true,←numAdd2973 A P]
      rw [numSucc2973 A P 65];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    · rw [hs];simp only [Nat.reduceEqDiff,if_false,←numAdd2973 A P]
      rw [numSucc2973 A P 65];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  exact ⟨hp,hs',hh.symm ▸ add_mono_left A C _ _ h0 (numMono2965 A P _ _ (by omega))⟩

include P in
theorem literalHeadEnd3181(start i a:A.α):
    A.add (A.add (A.add (A.succ (A.mul three (A.add start i))) three) (A.mul three (A.succ a))) three =
      A.succ (A.mul three (literalNext3109 A start i a)):=by
  rw [literalNextExact3109 A P,(C).mulS,mul_add A C,(C).mulS]
  simp only [succ_add A C,(C).mulS,mul_add A C,add_assoc A C]
  rw [←add_assoc A C three (A.mul three a),add_comm A C three (A.mul three a),add_assoc A C]

#print axioms sumMono3181
#print axioms succMono3181
#print axioms phaseRange3181
#print axioms literalHeadEnd3181
end ATG.PAResearch.L2781
