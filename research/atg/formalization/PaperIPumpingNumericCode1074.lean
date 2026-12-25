import PaperIPumpingPower1072
import PaperIIICNBareMask
namespace ATG.PaperIPumpingNumericCode1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

def PowerTotal (M : Model) (s : SEnv M) : Prop := ∀ i,∃ p,Rel M cnExp s i p

theorem power_monotone {i j p q : M.Num} (hi:M.le i j) (hp:Rel M cnExp s i p) (hq:Rel M cnExp s j q) :
    M.le p q := by
  obtain ⟨v,hv,hgv⟩:=powers_below F HV s cnExp (cn_graphLaws M HV s) j q hq i hi
  exact ((cn_graphLaws M HV s).functional _ _ _ hgv hp) ▸ hv

theorem power_strict {i j p q : M.Num} (hi:strict M i j) (hp:Rel M cnExp s i p) (hq:Rel M cnExp s j q) :
    strict M p q := by
  have hPos:strict M M.zero p:=(cn_graphLaws M HV s).pos _ _ hp
  have hDouble:strict M p (M.add p p) := by
    have H:=add_strict_left F HV s M.zero p p hPos
    rw [F.B3] at H
    exact H
  exact strict_le_trans F HV s _ _ _ hDouble
    (power_monotone F HV s (suc_le_of_strict F _ _ hi) ((cn_graphLaws M HV s).forward _ _ hp) hq)

theorem remainder_self {c p : M.Num} (hc:strict M c p) : RemM M c p c := by
  apply rem_build F HV s _ _ M.zero _
  exact ⟨by rw [F.B5,zero_add F HV s],hc⟩

theorem append_earlier_rem {i j c p q r : M.Num} (hi:strict M j i)
    (hp:Rel M cnExp s i p) (hq:Rel M cnExp s j q) :
    RemM M (M.add c p) q r↔RemM M c q r := by
  have hq2:=cn_image_pow2 F HV s j q hq
  have hp2:=cn_image_pow2 F HV s i p hp
  obtain ⟨d,_,he⟩:=pow2_divides F HV s _ _ hq2 hp2 (power_strict F HV s hi hq hp).1
  rw [←he]
  exact rem_add_multiple_iff F HV s _ _ _ _ hq2.1

theorem append_earlier_bit {i j c p q : M.Num} (hi:strict M j i)
    (hp:Rel M cnExp s i p) (hq:Rel M cnExp s j q) :
    LenBitM M q (M.add c p)↔LenBitM M q c := by
  have H:=lenBit_add_power F HV s q p c (cn_image_pow2 F HV s j q hq)
    (cn_image_pow2 F HV s i p hp) (power_strict F HV s hi hq hp) M.one
  rw [mul_one F HV s] at H
  exact H

theorem append_current_rem {c p : M.Num} (hc:strict M c p) :
    RemM M (M.add c p) p c := by
  apply rem_build F HV s _ _ M.one _
  exact ⟨by rw [mul_one F HV s,add_comm F HV s],hc⟩

theorem append_current_bit {c p : M.Num} (hc:strict M c p) :
    LenBitM M p (M.add c p) :=
  lenBit_at_new F HV s p c (le_strict_trans F HV s _ _ _ (F.B9 _) hc) hc

theorem append_current_bound {c p : M.Num} (hc:strict M c p) :
    strict M (M.add c p) (M.add p p) :=
  by rw [add_comm F HV s c p];exact add_strict_left F HV s _ _ _ hc

theorem no_append_current_bit {c p : M.Num} (hc:strict M c p) : ¬LenBitM M p c :=
  fun h=>hc.2 (F.B7 _ _ hc.1 (lenBit_lt_double F HV s _ _ h))

theorem no_append_bound {c p : M.Num} (hc:strict M c p) : strict M c (M.add p p) :=
  strict_le_trans F HV s _ _ _ hc (F.B8 _ _)

#print axioms power_monotone
#print axioms power_strict
#print axioms remainder_self
#print axioms append_earlier_rem
#print axioms append_earlier_bit
#print axioms append_current_rem
#print axioms append_current_bit
#print axioms append_current_bound
#print axioms no_append_current_bit
#print axioms no_append_bound
end
end ATG.PaperIPumpingNumericCode1074
