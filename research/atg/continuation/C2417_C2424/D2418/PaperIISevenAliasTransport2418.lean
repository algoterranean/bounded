import PaperIISevenTrueOpen2418
import PaperIIAliasSyntax2418

/-! Exact proof-transport for any expansion by ordinary fixed numerical
function names that each have an actual formed-code realization.
The translated theory permits *all* standard-true alias universal-open
axioms, and the original BinaryTDec sentence is retained unchanged.
No global all-semantic-FP completeness theorem is inserted as an axiom. -/
namespace ATG.PaperII.SevenAliasTransport2418
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVInheritedInduction
open ATG.PaperII.BinarySharpSAT1071 ATG.PaperII.SevenTrueOpen2418
open ATG.PaperII.RealizedOpen2418
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker PNP.Complexity
noncomputable section

/-- All true open axioms of the alias language, after eliminating the
realized names by their actual formed-code representatives. -/
def TrueAliasExtra (L : AliasLanguage) (p : Form 0) : Prop :=
  ∃ (n : Nat) (q : AOpen L n),
    (∀ x : Args n, aliasStandard L x q) ∧
    p = closeAll (embedOpen (translateOpen L q))

theorem true_alias_is_true_open (L : AliasLanguage) {p : Form 0}
    (h : TrueAliasExtra L p) : TrueOpenExtra p := by
  obtain ⟨n,q,hq,rfl⟩ := h
  refine ⟨n,translateOpen L q,?_,rfl⟩
  intro x
  exact (translate_standard_open L q x).mpr (hq x)

/-- Translated first-order provability in the alias expansion, with the
original sharp PV axioms and original formed true-open facts retained. -/
def AliasProvable (L : AliasLanguage) (p : Form 0) : Prop :=
  ∃ Γ : List (Form 0),
    (∀ q ∈ Γ, TrueSharpExtra q ∨ TrueAliasExtra L q) ∧
    Derives Γ p

theorem alias_provable_in_true_sharp (L : AliasLanguage) {p : Form 0}
    (h : AliasProvable L p) : TrueSharpProvable p := by
  obtain ⟨Γ,hΓ,d⟩ := h
  refine ⟨Γ,?_,d⟩
  intro q hq
  exact (hΓ q hq).elim id (fun h => Or.inr (true_alias_is_true_open L h))

theorem true_sharp_provable_in_alias (L : AliasLanguage) {p : Form 0}
    (h : TrueSharpProvable p) : AliasProvable L p := by
  obtain ⟨Γ,hΓ,d⟩ := h
  exact ⟨Γ,fun q hq => Or.inl (hΓ q hq),d⟩

theorem alias_provability_iff (L : AliasLanguage) (p : Form 0) :
    AliasProvable L p ↔ TrueSharpProvable p :=
  ⟨alias_provable_in_true_sharp L,true_sharp_provable_in_alias L⟩

theorem U1_alias_pcm (L : AliasLanguage) (pcm : PCM V FP PS H PC) :
    ¬ AliasProvable L (.not BinaryTDec) :=
  fun h => U1_pcm pcm (alias_provable_in_true_sharp L h)

theorem U1_alias_ious (L : AliasLanguage) (io : IOUS V FP H) :
    ¬ AliasProvable L (.not BinaryTDec) :=
  fun h => U1_ious io (alias_provable_in_true_sharp L h)

theorem I2_alias_pcm (L : AliasLanguage) (pcm : PCM V FP PS H PC) (hne : PneqNP) :
    ¬ AliasProvable L BinaryTDec ∧ ¬ AliasProvable L (.not BinaryTDec) :=
  ⟨fun h => (I2_pcm pcm hne).1 (alias_provable_in_true_sharp L h),U1_alias_pcm L pcm⟩

theorem I2_alias_ious (L : AliasLanguage) (io : IOUS V FP H) (hne : PneqNP) :
    ¬ AliasProvable L BinaryTDec ∧ ¬ AliasProvable L (.not BinaryTDec) :=
  ⟨fun h => (I2_ious io hne).1 (alias_provable_in_true_sharp L h),U1_alias_ious L io⟩

#print axioms true_alias_is_true_open
#print axioms alias_provability_iff
#print axioms U1_alias_pcm
#print axioms U1_alias_ious
#print axioms I2_alias_pcm
#print axioms I2_alias_ious

end
end ATG.PaperII.SevenAliasTransport2418
