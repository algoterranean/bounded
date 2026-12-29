import PaperIIAliasDerives2426
import BinaryPVInheritedInduction

/-! Exact true universal-open axioms and closed alias derivations.
The original extra axiom predicate is a parameter (instantiated by the
historical native sharp/open axioms in the final assembly). -/
namespace ATG.PaperII.AliasTrueOpen2426
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVInheritedInduction
open ATG.PaperII.RealizedOpen2418 ATG.PaperII.SemanticNames2426
open ATG.PaperII.AliasSubstitution2426 ATG.PaperII.AliasDerives2426
noncomputable section

def aEmbedOpen (L : AliasLanguage) {n : Nat} : AOpen L n → AForm L n
  | .falsum => .falsum
  | .eq a b => .eq a b
  | .le a b => .le a b
  | .not p => .not (aEmbedOpen L p)
  | .and p q => .and (aEmbedOpen L p) (aEmbedOpen L q)
  | .or p q => .or (aEmbedOpen L p) (aEmbedOpen L q)
  | .imp p q => .imp (aEmbedOpen L p) (aEmbedOpen L q)

theorem embed_open_translate (L : AliasLanguage) {n : Nat} (p : AOpen L n) :
    translateForm L (aEmbedOpen L p) = embedOpen (translateOpen L p) := by
  induction p <;> simp_all only [translateForm,aEmbedOpen,translateOpen,embedOpen]

def aCloseAll (L : AliasLanguage) : {n : Nat} → AForm L n → AForm L 0
  | 0, p => p
  | n+1, p => aCloseAll L (.all p)

theorem close_all_translate (L : AliasLanguage) :
    {n : Nat} → (p : AForm L n) → translateForm L (aCloseAll L p) = closeAll (translateForm L p)
  | 0, p => rfl
  | n+1, p => close_all_translate L (.all p)

def aTrueOpenExtra (L : AliasLanguage) (p : AForm L 0) : Prop :=
  ∃ (n : Nat) (q : AOpen L n),
    (∀ x : Args n, aliasStandard L x q) ∧ p = aCloseAll L (aEmbedOpen L q)

def formedTrueOpenExtra (p : Form 0) : Prop :=
  ∃ (n : Nat) (q : OpenFormula n),
    (∀ x : Args n, standardEval x q) ∧ p = closeAll (embedOpen q)

theorem true_open_translate (L : AliasLanguage) {p : AForm L 0}
    (h : aTrueOpenExtra L p) : formedTrueOpenExtra (translateForm L p) := by
  obtain ⟨n,q,hq,rfl⟩ := h
  refine ⟨n,translateOpen L q,?_,?_⟩
  · intro x
    exact (translate_standard_open L q x).mpr (hq x)
  · rw [close_all_translate,embed_open_translate]

def aExtra (L : AliasLanguage) (E : Form 0 → Prop) (p : AForm L 0) : Prop :=
  E (translateForm L p) ∨ aTrueOpenExtra L p

def aProvable (L : AliasLanguage) (E : Form 0 → Prop) (p : AForm L 0) : Prop :=
  ∃ Γ : List (AForm L 0), (∀ q ∈ Γ, aExtra L E q) ∧ ADerives L Γ p

def formedProvable (E : Form 0 → Prop) (p : Form 0) : Prop :=
  ∃ Γ : List (Form 0), (∀ q ∈ Γ, E q ∨ formedTrueOpenExtra q) ∧ Derives Γ p

/-- Every bona fide derivation in the alias first-order syntax
eliminates its aliases and true alias-open axioms and becomes a bona fide
derivation of the translated closed sentence in the formed calculus. -/
theorem provable_translate (L : AliasLanguage) (E : Form 0 → Prop)
    {p : AForm L 0} (h : aProvable L E p) :
    formedProvable E (translateForm L p) := by
  obtain ⟨Γ,hΓ,d⟩ := h
  refine ⟨Γ.map (translateForm L),?_,derives_translate L d⟩
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact (hΓ r hr).elim Or.inl (fun h' => Or.inr (true_open_translate L h'))

/-- For ordinary statements in the original formed vocabulary, the
translation is literally the original closed sentence, not a
standard-equivalent surrogate. -/
theorem old_provable_translate (L : AliasLanguage) (E : Form 0 → Prop)
    (p : Form 0) (h : aProvable (mixed L) E (embedOldForm L p)) :
    formedProvable E p := by
  have ht := provable_translate (mixed L) E h
  rwa [embedOldForm_translate] at ht

#print axioms embed_open_translate
#print axioms close_all_translate
#print axioms true_open_translate
#print axioms provable_translate
#print axioms old_provable_translate
end
end ATG.PaperII.AliasTrueOpen2426
