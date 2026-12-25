import PaperIInvalidSearchExact
import PaperIHardOutputRecord

namespace PaperI.InvalidSearchTrace
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.TransitionProof PaperI.DynamicProof PaperI.HardNative
set_option maxHeartbeats 1000000

theorem invalidNativeTrace_final {q n T : Nat} {E W F : Bits}
    (h:Eval listModel (dynamicEnv q (width q) n T) (traceStrings E W F) invalidNativeTraceFormula) :
    ¬bitAt W (rowBaseN .search q (width q) n T T+q) ∧
    bitAt W (finalOutLength q (width q) n T 0) := by
  have hs:=(invalidBody_sem q n T E W F).mp h.2
  have hq:q<(wireCodec .search q n T).size:=rowState_bound _ _ _ _ _ (by omega)
  have hL:outBase .search q n T<(wireCodec .search q n T).size:=by
    simpa using rowOutLen_bound q n T 0 (Nat.zero_le _)
  have h1:=hs.2.2.2.2 T le_rfl q hq
  have h2:=hs.2.2.2.2 T le_rfl (outBase .search q n T) hL
  rw [rowBaseN_exact]
  unfold finalOutLength
  rw [rowBaseN_exact,Nat.add_zero]
  constructor
  · intro hb
    have hz:= (simpleWire_bit q n T (q+1) 0 q (by omega) (by omega) hq).mp (h1.mp hb)
    omega
  · apply h2.mpr
    apply (simpleWire_bit q n T (q+1) 0 _ (by omega) (by omega) hL).mpr
    right;right;right;right
    simp [outBase,cellBase,headBase,stateWidth,inWidth,headWidth,cellWidth,tapes]
    omega

#print axioms invalidNativeTrace_final
end PaperI.InvalidSearchTrace
