import Std
namespace R1897

theorem weakTokenForbidden {C : Type} (acceptFalse acceptTrue : C → Prop)
    (project : C → C) (truthSafe : ∀ c, ¬acceptTrue c)
    (leak : ∀ c, acceptFalse c → acceptTrue (project c)) : ∀ c, ¬acceptFalse c := by
  intro c hc
  exact truthSafe (project c) (leak c hc)

theorem demandObstruction {C W : Type} (neg : C → Prop) (sat : W → Prop)
    (min : W → C → Prop) (noneNeg : ∀ c, ¬neg c) (noneSat : ∀ w, ¬sat w) :
    ¬((∃ c, neg c) ∨ ∃ w c, sat w ∧ min w c) := by
  intro h
  rcases h with ⟨c,hc⟩ | ⟨w,c,hw,_⟩
  · exact noneNeg c hc
  · exact noneSat w hw

theorem transformObstruction {W X Y : Type} (valid : W → Prop)
    (prot : X → Prop) (conflict : Y → Prop)
    (transform : ∀ w, valid w → (∃ x, prot x) ∨ ∃ y, conflict y)
    (protect : ∀ x, ¬prot x) (safe : ∀ y, ¬conflict y) : ∀ w, ¬valid w := by
  intro w hw
  rcases transform w hw with ⟨x,hx⟩ | ⟨y,hy⟩
  · exact protect x hx
  · exact safe y hy

theorem freshNonceSafe {W R X Y : Type} (valid : W → Prop)
    (prot : X → Prop) (oldBad freshForge : Y → Prop)
    (newNonce : R) (guess : W → R)
    (transform : ∀ w, valid w → (∃ x, prot x) ∨ (∃ y, oldBad y) ∨
      (∃ y, freshForge y) ∨ guess w = newNonce)
    (protect : ∀ x, ¬prot x) (oldSafe : ∀ y, ¬oldBad y)
    (noForge : ∀ y, ¬freshForge y) (noSelf : ∀ w, valid w → guess w ≠ newNonce) :
    ∀ w, ¬valid w := by
  intro w hw
  rcases transform w hw with ⟨x,hx⟩ | ⟨y,hy⟩ | ⟨y,hy⟩ | he
  · exact protect x hx
  · exact oldSafe y hy
  · exact noForge y hy
  · exact noSelf w hw he

#print axioms weakTokenForbidden
#print axioms demandObstruction
#print axioms transformObstruction
#print axioms freshNonceSafe
end R1897
