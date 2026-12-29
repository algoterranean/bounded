import Std
namespace L1769

theorem extraCannotContaminate (T L l : Nat) (h : L ≤ T) (hd : l < L) : l < T :=
  Nat.lt_of_lt_of_le hd h

theorem manyExtras (T L old : Nat) (h : L ≤ T) (hprev : old ≤ L) (hnew : old > 0) : old ≤ T :=
  Nat.le_trans hprev h

theorem noCollectionAtReadout (T t : Nat) (readout : T < t) (collection : t ≤ T) : False :=
  Nat.not_le_of_gt readout collection

theorem eventualReadoutViolation (L0 T t : Nat) (hc : t ≤ L0) (hT : L0 ≤ T) : ¬ T < t :=
  Nat.not_lt_of_ge (Nat.le_trans hc hT)

theorem pendingDescent (cur l T : Nat) (hd : l < cur) (h : l ≤ T) : l < cur ∧ l ≤ T :=
  ⟨hd,h⟩

theorem injectiveCode {α β : Type} (enc : α → β) (dec : β → α)
    (h : ∀ x, dec (enc x) = x) (a b : α) (eq : enc a = enc b) : a = b := by
  calc
    a = dec (enc a) := (h a).symm
    _ = dec (enc b) := congrArg dec eq
    _ = b := h b

#print axioms extraCannotContaminate
#print axioms manyExtras
#print axioms noCollectionAtReadout
#print axioms eventualReadoutViolation
#print axioms pendingDescent
#print axioms injectiveCode
end L1769
