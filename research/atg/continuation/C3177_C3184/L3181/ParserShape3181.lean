import LiteralRange3181
import DelimRange3181
import FrameLive3181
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
local notation "b" => num M 7
local notation "τ" => parserTime3093 A P

include P in
theorem parserShapeLive3181(F N x u v T origin W row:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W)
    (horigin:leP A (A.mul three N) origin)
    (ht:leP A (A.add origin row) T)
    (hr:ltP A row (A.succ (τ u v N))):
    shapeI2997 M q b (A.mul three N) T (A.add origin row) W∧LiveRow3181 A P (A.mul three N) T (A.add origin row) W:=by
  let n:=A.mul three N
  have hn:leP A n T:=le_trans A C _ _ _ horigin (le_trans A C _ _ _ (add_ge_left A _ _) ht)
  obtain ⟨p,s,h,g⟩:=fullCoverage3133 A P F N x u v row hg hc (lt_le A _ _ hr)
  have fr:=hframe row p s h ht g
  have ranges:leP A p n∧ltP A s q∧leP A h (A.succ n):=by
    rcases g with g|g|g
    · exact literalRange3181 A P F N x u v row p s h hc g
    · obtain ⟨he,hs,hh⟩:=delimRange3181 A P F N x u v row p s h hc g
      exact ⟨he ▸ zero_le A C _,hs,hh⟩
    · obtain ⟨r0,he,first,final,hf,ht,hh,hs,hp⟩:=g
      cases final
      · have hstate:ltP A s q:=by
          rw [hs]
          cases first <;> (rw [numSucc2973 A P 65];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by decide)))
        exact ⟨hp ▸ zero_le A C _,hstate,hh ▸ le_refl A C _⟩
      · have hrow:row=A.succ (τ u v N):=ht.trans (congrArg A.succ he)
        exact False.elim (ATG.PAResearch.L2525.lt_irrefl A C _ (hrow ▸ hr))
  obtain ⟨hp,hs,hh⟩:=ranges
  have hprow:leP A p (A.add origin row):=le_trans A C _ _ _ hp (le_trans A C _ _ _ horigin (add_ge_left A _ _))
  have hpt:leP A p T:=le_trans A C _ _ _ hprow ht
  have hs':leP A s (A.succ q):=lt_le A _ _ (lt_trans A C _ _ _ hs (lt_self_succ A C _))
  exact ⟨frameShape3021 A P q b n T x W h s (A.add origin row) p A.zero hs' hh hprow hpt hn fr,
    frameLive3181 A P n T x W (A.add origin row) h s p A.zero hs hh hpt fr⟩
#print axioms parserShapeLive3181
end ATG.PAResearch.L2781
