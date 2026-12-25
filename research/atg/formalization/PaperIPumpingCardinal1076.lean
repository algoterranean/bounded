import PaperIPumpingPowerPHP1074
import PaperIPumpingRankTable1075
namespace ATG.PaperIPumpingCardinal1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open PaperI.NativeFormula PaperI.DenseRank1075
noncomputable section
set_option maxHeartbeats 1500000

def RectInj (M:Model)(a b:M.Num)(Z:M.Str):Prop :=
  (∀ i,strict M i a→OneHot M b i Z) ∧
  ∀ i j v,strict M i a→strict M j a→strict M v b→
    row M b i v Z→ row M b j v Z→ i=j

def RectBijection (M:Model)(a b:M.Num)(Z:M.Str):Prop :=
  RectInj M a b Z ∧ ∀ v,strict M v b→∃ i,strict M i a∧row M b i v Z

variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss

theorem injection_le (H:PHP M){a b:M.Num}{Z:M.Str}(h:RectInj M a b Z):M.le a b:=by
  by_contra hn
  have hba:strict M b a:=by
    rcases F.B10 a b with h|h
    · exact False.elim (hn h)
    · exact ⟨h,fun he=>hn (he ▸ le_refl F _)⟩
  have H' : ∀ i,M.le i b→OneHot M b i Z:= fun i hi=>h.1 i (le_strict_trans F HV ss _ _ _ hi hba)
  obtain ⟨i,j, v, hi,hj,hij,hv,hiB,hjB⟩:=H b Z H'
  exact hij.2 (h.2 _ _ _ (le_strict_trans F HV ss _ _ _ hi hba) (le_strict_trans F HV ss _ _ _ hj hba) hv hiB hjB)

def transposeFormula : Formula:=(atRow (free 2) (free 1) (free 0) 0) 0

theorem transpose_table (a b:M.Num)(Z:M.Str):
    ∃ Y:M.Str,M.le (M.length Y) (M.mul b a) ∧
      ∀ v i,strict M v b→strict M i a→(row M a v i Y↔row M b i v Z):=by
  obtain ⟨Y,hY,hR⟩:=rect_emit F HV ss b a (fun _=>b) (fun _=>Z) transposeFormula
  exact ⟨Y,hY,fun v i hv hi=>hR v i hv hi⟩

theorem transpose_bijection {a b:M.Num}{Z Y:M.Str}(h:RectBijection M a b Z)
    (hY:∀ v i,strict M v b→strict M i a→(row M a v i Y↔row M b i v Z)):
    RectBijection M b a Y:=by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨i,hi,hI⟩:=h.2 v hv
    exact ⟨i,hi,(hY _ _ hv hi).mpr hI,
      fun j hj hJ=>h.1.2 _ _ _ hj hi hv ((hY _ _ hv hj).mp hJ) hI⟩
  · intro v w i hv hw hi hV hW
    exact oneHot_equal (h.1.1 i hi) hv hw ((hY _ _ hv hi).mp hV) ((hY _ _ hw hi).mp hW)
  · intro i hi
    obtain ⟨v,hv,hV,_⟩:=h.1.1 i hi
    exact ⟨v,hv,(hY _ _ hv hi).mpr hV⟩

theorem bijection_eq (H:PHP M){a b:M.Num}{Z:M.Str}(h:RectBijection M a b Z):a=b:=by
  obtain ⟨Y,_,hY⟩:=transpose_table F HV ss a b Z
  exact F.B7 _ _ (injection_le F HV ss H h.1)
    (injection_le F HV ss H (transpose_bijection F HV ss h hY).1)

#print axioms injection_le
#print axioms transpose_table
#print axioms transpose_bijection
#print axioms bijection_eq
end
end ATG.PaperIPumpingCardinal1076
