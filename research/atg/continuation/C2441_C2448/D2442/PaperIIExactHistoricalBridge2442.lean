import PaperIIExactPCM2442
import PaperIIBinarySourceSharp1071

/-! Explicit bridge of the checked intrinsic sharp syntax to the
original historical predicate Sharp on BForm and finite derivations.
Both formulations use exactly the same closed D_bin. -/
namespace ATG.PaperII.ExactHistoricalBridge2442
open ATG.BinaryPVFOL ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.BinaryPVSharpSearch1071
open ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker PNP.Complexity
noncomputable section
set_option maxRecDepth 10000

theorem intrinsic_sharp_old {n : Nat} (q : Sharp n) :
    ATG.PaperII.BinarySharpSAT1071.Sharp (sharpB q) := by
  induction q with
  | openF p => exact .openF p
  | not p hp => exact .not hp
  | and p q hp hq => exact .and hp hq
  | or p q hp hq => exact .or hp hq
  | imp p q hp hq => exact .imp hp hq
  | someLen t p hp => exact .someLen t hp
  | allLen t p hp => exact .allLen t hp

theorem exact_old_sharp (p : Form 0) :
    SharpExtra p ↔ ATG.PaperII.BinarySharpSAT1071.SharpExtra p := by
  constructor
  · rintro ⟨n,q,rfl⟩
    exact ⟨n,sharpB q,intrinsic_sharp_old q,rfl⟩
  · rintro ⟨n,q,hq,rfl⟩
    obtain ⟨t,rfl⟩:=ATG.PaperII.BinarySourceSharp1071.sharp_surjective hq
    exact ⟨n,t,rfl⟩

theorem D_bin_historical : BinaryTDec = ATG.PaperII.BinarySharpSAT1071.BinaryTDec := rfl

theorem old_derivable_in_true_sharp {p : Form 0}
    (h : ATG.PaperII.BinarySharpSAT1071.SharpProvable p) :
    TrueSharpProvable p := by
  obtain ⟨Γ,hΓ,d⟩:=h
  exact ⟨Γ,fun q hq=>Or.inl ((exact_old_sharp q).mpr (hΓ q hq)),d⟩

theorem old_U1_pcm (pcm : PCM V FP PS H PC) :
    ¬ ATG.PaperII.BinarySharpSAT1071.SharpProvable
      (.not ATG.PaperII.BinarySharpSAT1071.BinaryTDec) :=
  fun h=>ExactPCM2442.U1_pcm pcm (old_derivable_in_true_sharp h)

theorem old_U1_ious (io : IOUS V FP H) :
    ¬ ATG.PaperII.BinarySharpSAT1071.SharpProvable
      (.not ATG.PaperII.BinarySharpSAT1071.BinaryTDec) :=
  fun h=>ExactPCM2442.U1_ious io (old_derivable_in_true_sharp h)

theorem old_I2_pcm (pcm : PCM V FP PS H PC) (hne : PneqNP) :
    ¬ ATG.PaperII.BinarySharpSAT1071.SharpProvable ATG.PaperII.BinarySharpSAT1071.BinaryTDec ∧
    ¬ ATG.PaperII.BinarySharpSAT1071.SharpProvable (.not ATG.PaperII.BinarySharpSAT1071.BinaryTDec) :=
  ⟨fun h=>(ExactPCM2442.I2_pcm pcm hne).1 (old_derivable_in_true_sharp h),old_U1_pcm pcm⟩

theorem old_I2_ious (io : IOUS V FP H) (hne : PneqNP) :
    ¬ ATG.PaperII.BinarySharpSAT1071.SharpProvable ATG.PaperII.BinarySharpSAT1071.BinaryTDec ∧
    ¬ ATG.PaperII.BinarySharpSAT1071.SharpProvable (.not ATG.PaperII.BinarySharpSAT1071.BinaryTDec) :=
  ⟨fun h=>(ExactPCM2442.I2_ious io hne).1 (old_derivable_in_true_sharp h),old_U1_ious io⟩

#print axioms exact_old_sharp
#print axioms D_bin_historical
#print axioms old_U1_pcm
#print axioms old_U1_ious
#print axioms old_I2_pcm
#print axioms old_I2_ious
end
end ATG.PaperII.ExactHistoricalBridge2442
