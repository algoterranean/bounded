import PaperIISevenTrueOpen2418
import PaperIISevenPositiveSlim2418

/-! Verify that the refactoring used by SevenPositiveSlim2418 is an exact
presentation of the historical proof calculus and D_bin, rather than a
new weaker induction theory. -/
namespace ATG.PaperII.SevenSlimBridge2418
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.BinaryPVFOL ATG.BinaryPVSharpSearch1071

theorem sharpB_is_old_sharp {n : Nat} (p : Sharp n) : ATG.PaperII.BinarySharpSAT1071.Sharp (sharpB p) := by
  induction p with
  | openF p => exact .openF p
  | not p hp => exact .not hp
  | and p q hp hq => exact .and hp hq
  | or p q hp hq => exact .or hp hq
  | imp p q hp hq => exact .imp hp hq
  | someLen t p hp => exact .someLen t hp
  | allLen t p hp => exact .allLen t hp

theorem sharp_extra_iff (p : Form 0) : ATG.PaperII.SevenPositiveSlim2418.SharpExtra p ↔ ATG.PaperII.BinarySharpSAT1071.SharpExtra p := by
  constructor
  · rintro ⟨n,q,rfl⟩
    exact ⟨n,sharpB q,sharpB_is_old_sharp q,rfl⟩
  · rintro ⟨n,q,hq,rfl⟩
    obtain ⟨t,rfl⟩ := ATG.PaperII.BinarySourceSharp1071.sharp_surjective hq
    exact ⟨n,t,rfl⟩

theorem true_sharp_extra_iff (p : Form 0) :
    ATG.PaperII.SevenPositiveSlim2418.TrueSharpExtra p ↔ ATG.PaperII.SevenTrueOpen2418.TrueSharpExtra p :=
  or_congr (sharp_extra_iff p) Iff.rfl

theorem provable_iff (p : Form 0) :
    ATG.PaperII.SevenPositiveSlim2418.TrueSharpProvable p ↔ ATG.PaperII.SevenTrueOpen2418.TrueSharpProvable p := by
  constructor
  · rintro ⟨Γ,h,d⟩
    exact ⟨Γ,fun q hq => (true_sharp_extra_iff q).mp (h q hq),d⟩
  · rintro ⟨Γ,h,d⟩
    exact ⟨Γ,fun q hq => (true_sharp_extra_iff q).mpr (h q hq),d⟩

theorem binary_tdec_same : ATG.PaperII.SevenPositiveSlim2418.BinaryTDec = ATG.PaperII.BinarySharpSAT1071.BinaryTDec := rfl

#print axioms provable_iff
#print axioms binary_tdec_same
end ATG.PaperII.SevenSlimBridge2418
