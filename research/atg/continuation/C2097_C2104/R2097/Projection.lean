import Std
namespace R2097

theorem compactEquiv {V Y : Type} (valid : V → Prop) (feasible : Y → Prop)
    (obs : V → Y)
    (forward : ∀ v, valid v → feasible (obs v))
    (lift : ∀ y, feasible y → ∃ v, valid v ∧ obs v=y)
    (later : Y → Prop) :
    (∃ v, valid v ∧ later (obs v)) ↔ ∃ y, feasible y ∧ later y := by
  constructor
  · intro ⟨v,hv,hl⟩
    exact ⟨obs v,forward v hv,hl⟩
  · intro ⟨y,hy,hl⟩
    obtain ⟨v,hv,ho⟩ := lift y hy
    exact ⟨v,hv,by rw [ho]; exact hl⟩

theorem observedLift {Y U : Type} (K : Y → Prop) (eqn : Y → U → Prop)
    (h : ∀ y, K y → ∃ u, eqn y u) (y : Y) (hy : K y) :
    ∃ u, eqn y u := h y hy

theorem localDirect {Y : Type} (region clause : Y → Prop)
    (cert : ∀ y, region y → ¬clause y → False) :
    ∀ y, region y → clause y := by
  classical
  intro y hr
  by_cases hc : clause y
  · exact hc
  · exact False.elim (cert y hr hc)

theorem localAntecedent {Y L : Type} (region clause : Y → Prop)
    (lit : L → Y → Prop)
    (cert : ∀ y l, region y → ¬clause y → lit l y → False) :
    ∀ y, region y → (∃ l, lit l y) → clause y := by
  classical
  intro y hr ⟨l,hl⟩
  by_cases hc : clause y
  · exact hc
  · exact False.elim (cert y l hr hc hl)

theorem fullLeaf {Y T : Type} (feasible : Y → Prop) (leaf : T → Y → Prop)
    (goal : Y → Prop)
    (cover : ∀ y, feasible y → ∃ t,leaf t y)
    (cert : ∀ y t, feasible y → leaf t y → goal y) :
    ∀ y, feasible y → goal y := by
  intro y hy
  obtain ⟨t,ht⟩ := cover y hy
  exact cert y t hy ht

theorem transportRefutes {V Y : Type} (valid : V → Prop) (feasible later : Y → Prop)
    (obs : V → Y) (project : ∀ v,valid v → feasible (obs v))
    (transport : ∀ y,feasible y → later y)
    (win : ¬∃ y, feasible y ∧ later y) : ¬∃ v,valid v := by
  intro ⟨v,hv⟩
  exact win ⟨obs v,project v hv,transport (obs v) (project v hv)⟩

theorem xorCancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

#print axioms compactEquiv
#print axioms observedLift
#print axioms localDirect
#print axioms localAntecedent
#print axioms fullLeaf
#print axioms transportRefutes
#print axioms xorCancel
end R2097
