import PaperIIExactStandard2442
import SevenNativeTheory2423

/-! Exact common theory names for the seven-result acceptance file.
The I2/U1 derived syntax and I3/U2 common theory use the same actual
sharp induction instances; standard D equivalence is shared. -/
namespace ATG.SevenAcceptance2447
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.SevenNativeTheory2423 ATG.BinaryPVSharpSearch1071
open ATG.PaperII.ExactSourceTransfer2434
open ATG.PaperII.ExactNegative2442 ATG.PaperII.ExactStandard2442
open PNP.Complexity

theorem sharpB_sound {n : Nat} (q : Sharp n) : SharpB (sharpB q) := by
  induction q with
  | openF p => exact .openF p
  | not p h => exact .not h
  | and p q hp hq => exact .and hp hq
  | or p q hp hq => exact .or hp hq
  | imp p q hp hq => exact .imp hp hq
  | someLen t p h => exact .someLen t h
  | allLen t p h => exact .allLen t h

theorem sharpB_complete {n : Nat} {p : BForm n} (h : SharpB p) :
    ∃ q : Sharp n, sharpB q=p := by
  induction h with
  | openF p => exact ⟨.openF p,rfl⟩
  | not h ih =>
    obtain ⟨q,rfl⟩ := ih
    exact ⟨.not q,rfl⟩
  | and ha hb iha ihb =>
    obtain ⟨a,rfl⟩ := iha
    obtain ⟨b,rfl⟩ := ihb
    exact ⟨.and a b,rfl⟩
  | or ha hb iha ihb =>
    obtain ⟨a,rfl⟩ := iha
    obtain ⟨b,rfl⟩ := ihb
    exact ⟨.or a b,rfl⟩
  | imp ha hb iha ihb =>
    obtain ⟨a,rfl⟩ := iha
    obtain ⟨b,rfl⟩ := ihb
    exact ⟨.imp a b,rfl⟩
  | someLen t h ih =>
    obtain ⟨q,rfl⟩ := ih
    exact ⟨.someLen t q,rfl⟩
  | allLen t h ih =>
    obtain ⟨q,rfl⟩ := ih
    exact ⟨.allLen t q,rfl⟩

theorem sharp_extra_iff (f : Form 0) : SharpExtra f ↔ SharpIND f := by
  constructor
  · rintro ⟨n,q,rfl⟩
    exact ⟨n,sharpB q,sharpB_sound q,rfl⟩
  · rintro ⟨n,p,h,rfl⟩
    obtain ⟨q,rfl⟩ := sharpB_complete h
    exact ⟨n,q,rfl⟩

theorem open_extra_iff (f : Form 0) : TrueOpenExtra f ↔ TrueOpen f := by
  constructor
  · rintro ⟨n,p,h,rfl⟩
    exact ⟨n,p,fun x=>(standard_open p x).mpr (h x),rfl⟩
  · rintro ⟨n,p,h,rfl⟩
    exact ⟨n,p,fun x=>(standard_open p x).mp (h x),rfl⟩

theorem pv_extra_iff (f : Form 0) : TrueSharpExtra f ↔ PVPlusExtra f := by
  unfold TrueSharpExtra PVPlusExtra
  rw [sharp_extra_iff,open_extra_iff,or_comm]

theorem pv_proof_iff (f : Form 0) : TrueSharpProvable f ↔ ProvableWith PVPlusExtra f := by
  constructor
  · rintro ⟨Γ,h,d⟩
    exact ⟨Γ,fun q hq=>(pv_extra_iff q).mp (h q hq),d⟩
  · rintro ⟨Γ,h,d⟩
    exact ⟨Γ,fun q hq=>(pv_extra_iff q).mpr (h q hq),d⟩

theorem negative_PV (hne : PneqNP) : ¬ProvableWith PVPlusExtra BinaryTDec :=
  fun h => standard_Dbin_nonproof hne ((pv_proof_iff _).mpr h)

theorem negative_S2 (hne : PneqNP) : ¬ProvableWith S2PlusExtra BinaryTDec :=
  actual_nonproof_pos s2Plus_standard (standard_Dbin_false hne)

theorem negative_T2 (hne : PneqNP) : ¬ProvableWith T2PlusExtra BinaryTDec :=
  actual_nonproof_pos t2Plus_standard (standard_Dbin_false hne)

theorem barePV_in_plus (f : Form 0) (h : Derives [] f) :
    ProvableWith PVPlusExtra f := ⟨[],fun q hq=>False.elim (List.not_mem_nil hq),h⟩

/-- Exact included bare sharp/sigma and bounded induction presentations. -/
def BarePVExtra := SharpIND
def BareS2Extra (f : Form 0) : Prop := SharpIND f ∨ SigmaPIND f
def BareT2Extra := BoundedIND

theorem barePVExtra_in_plus (f : Form 0) (h : BarePVExtra f) : PVPlusExtra f := Or.inr h
theorem bareS2Extra_in_plus (f : Form 0) (h : BareS2Extra f) : S2PlusExtra f :=
  h.elim (fun h=>Or.inl (Or.inr h)) Or.inr
theorem bareT2Extra_in_plus (f : Form 0) (h : BareT2Extra f) : T2PlusExtra f := Or.inr h

#print axioms sharpB_sound
#print axioms sharpB_complete
#print axioms pv_extra_iff
#print axioms pv_proof_iff
#print axioms negative_PV
#print axioms negative_S2
#print axioms negative_T2
#print axioms barePV_in_plus
#print axioms barePVExtra_in_plus
#print axioms bareS2Extra_in_plus
#print axioms bareT2Extra_in_plus
end ATG.SevenAcceptance2447
