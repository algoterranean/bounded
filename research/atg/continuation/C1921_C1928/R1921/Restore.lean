import Std
namespace R1921

theorem boundedReflect {X Y : Type} (oldTarget : X → Prop) (newTarget : X → Prop)
    (pick : X → Y → Prop) (reflect : ∀ x, (∃ y, pick x y) → oldTarget x)
    (total : ∀ x, newTarget x → ∃ y, pick x y)
    (x : X) (hnew : newTarget x) : oldTarget x := reflect x (total x hnew)

theorem closureFixed {I W P : Type} (val : I → W → Prop) (marked : P → I → Prop)
    (p : P) (allCandidates : ∀ i w, val i w → ¬marked p i → False) :
    ∀ i, (∃ w, val i w) → marked p i := by
  classical
  intro i h
  obtain ⟨w,hw⟩ := h
  apply Classical.byContradiction
  exact allCandidates i w hw

theorem stablePack {I W P : Type} (val : I → W → Prop) (marked : P → I → Prop)
    (p : P) (row : I → W) (good : ∀ i, marked p i → val i (row i))
    (absent : ∀ i w, ¬marked p i → ¬val i w) :
    ∀ i, marked p i ↔ ∃ w, val i w := by
  intro i
  constructor
  · intro h; exact ⟨row i,good i h⟩
  · intro h
    obtain ⟨w,hw⟩ := h
    classical
    apply Classical.byContradiction
    intro hm
    exact absent i w hm hw

theorem internalCap (n e : Nat) (hn : 2 ≤ n) (he : e ≤ n) :
    n^e ≤ n^n := Nat.pow_le_pow_right (by omega) he

theorem downrankDebt {C W : Type} (validSmall : C → Prop) (validBlock : W → Prop)
    (lift : ∀ c, validSmall c → ∃ w, validBlock w)
    (safeBlock : ∀ w, ¬validBlock w) : ∀ c, ¬validSmall c := by
  intro c hc
  obtain ⟨w,hw⟩ := lift c hc
  exact safeBlock w hw

#print axioms boundedReflect
#print axioms closureFixed
#print axioms stablePack
#print axioms internalCap
#print axioms downrankDebt
end R1921
