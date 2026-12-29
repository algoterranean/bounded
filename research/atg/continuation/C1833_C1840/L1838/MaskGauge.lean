import Std
namespace L1838
def Le (a b : ι → Bool) : Prop := ∀ i, a i = true → b i = true
theorem intervalTrue (C : (ι → Bool) → Bool) (mono : ∀ a b, Le a b → C a = true → C b = true)
    (base mask : ι → Bool) (h : Le base mask) (hb : C base = true) : C mask = true :=
  mono base mask h hb
theorem boundedSelection (base reserve active : ι → Bool)
    (hb : Le base active) (hr : Le reserve active) (t : ι → Bool) (ht : Le t reserve) :
    Le (fun i => base i || t i) active := by
  intro i h
  cases ba : base i <;> cases ti : t i <;> simp_all [Le]
theorem normalization (C : α → Bool) (active : α → Prop) (q : α → β)
    (target : β) (m : α) (hC : C m = true) (ha : active m)
    (normalize : α → α)
    (pres : ∀ x, C x = true → active x → C (normalize x) = true ∧ active (normalize x))
    (gauge : ∀ x, C x = true → active x → q (normalize x) = target) :
    ∃ x, C x = true ∧ active x ∧ q x = target :=
  ⟨normalize m,(pres m hC ha).1,(pres m hC ha).2,gauge m hC ha⟩
theorem exclChoice (x y : Bool) : ((x || y) && (x ^^ y)) = true ↔ x ≠ y := by
  cases x <;> cases y <;> decide
#print axioms intervalTrue
#print axioms boundedSelection
#print axioms normalization
#print axioms exclChoice
end L1838
