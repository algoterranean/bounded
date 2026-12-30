import Std

namespace Z2779

variable {F W P T : Type}
variable (Val : F → W → Prop) (Proof : F → P → Prop)

def Sat (f : F) := ∃ w, Val f w

def TautNeg (f : F) := ¬ Sat Val f

inductive Signed (Val : F → W → Prop) (Proof : F → P → Prop) (f : F) : Prop where
  | yes : Val f w → Signed Val Proof f
  | no : Proof f p → Signed Val Proof f

def CompleteNeg := ∀ f, ¬ Sat Val f → ∃ p, Proof f p

theorem signed_iff (f : F) :
    Signed Val Proof f ↔ Sat Val f ∨ ∃ p, Proof f p := by
  constructor
  · rintro (h|h)
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr ⟨_,h⟩
  · rintro (⟨w,h⟩|⟨p,h⟩)
    · exact Signed.yes h
    · exact Signed.no h

theorem signed_total_iff :
    (∀ f, Signed Val Proof f) ↔ CompleteNeg Val Proof := by
  constructor
  · intro h f hn
    rcases (signed_iff Val Proof f).mp (h f) with hs | hp
    · exact (hn hs).elim
    · exact hp
  · intro h f
    by_cases hs : Sat Val f
    · exact (signed_iff Val Proof f).mpr (Or.inl hs)
    · exact (signed_iff Val Proof f).mpr (Or.inr (h f hs))

theorem sign_unique (sound : ∀ f p, Proof f p → ¬Sat Val f) (f : F) :
    ¬(Sat Val f ∧ ∃ p, Proof f p) := by
  rintro ⟨hs,p,hp⟩
  exact sound f p hp hs

/-- Actual implementation interfaces: extraction of retained accepted
    certificate, and construction of a timely decision history. -/
theorem decision_domain (good : F → T → Prop)
    (extract : ∀ f t, good f t → Signed Val Proof f)
    (realize : ∀ f, Signed Val Proof f → ∃ t, good f t) (f : F) :
    (∃ t, good f t) ↔ Signed Val Proof f :=
  ⟨fun ⟨t,h⟩ => extract f t h, realize f⟩

theorem decision_total_iff (good : F → T → Prop)
    (extract : ∀ f t, good f t → Signed Val Proof f)
    (realize : ∀ f, Signed Val Proof f → ∃ t, good f t) :
    (∀ f, ∃ t, good f t) ↔ CompleteNeg Val Proof :=
  calc
    (∀ f, ∃ t, good f t) ↔ (∀ f, Signed Val Proof f) :=
      ⟨fun h f => (decision_domain Val Proof good extract realize f).mp (h f),
       fun h f => (decision_domain Val Proof good extract realize f).mpr (h f)⟩
    _ ↔ CompleteNeg Val Proof := signed_total_iff Val Proof

/-- If a represented formula is ambient satisfiable but its witness
    is omitted, no retained sound negative certificate can exist. -/
theorem omitted_obstructs (ambientSat : F → Prop)
    (soundAmbient : ∀ f p, Proof f p → ¬ambientSat f)
    {f : F} (ha : ambientSat f) (ho : ¬Sat Val f) :
    ¬Signed Val Proof f := by
  intro h
  rcases (signed_iff Val Proof f).mp h with hs | ⟨p,hp⟩
  · exact ho hs
  · exact soundAmbient f p hp ha

theorem omitted_blocks_dec (ambientSat : F → Prop)
    (soundAmbient : ∀ f p, Proof f p → ¬ambientSat f)
    (good : F → T → Prop)
    (extract : ∀ f t, good f t → Signed Val Proof f)
    {f : F} (ha : ambientSat f) (ho : ¬Sat Val f) :
    ¬ ∃ t, good f t := by
  rintro ⟨t,ht⟩
  exact omitted_obstructs Val Proof ambientSat soundAmbient ha ho (extract f t ht)

theorem composed_exponent (n K d c : Nat) :
    ((n+2)^(c*K))^d = (n+2)^((c*K)*d) := by
  rw [← Nat.pow_mul]

theorem composed_budget {n K d c actual : Nat}
    (h : actual ≤ ((n+2)^(c*K))^d) :
    actual ≤ (n+2)^(c*K*d) := by
  rwa [composed_exponent] at h

#print axioms signed_iff
#print axioms signed_total_iff
#print axioms sign_unique
#print axioms decision_domain
#print axioms decision_total_iff
#print axioms omitted_obstructs
#print axioms omitted_blocks_dec
#print axioms composed_exponent
#print axioms composed_budget
end Z2779
