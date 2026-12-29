import Std
namespace R1993

inductive Answer (W C : Type) where
  | yes : W → Answer W C
  | no : C → Answer W C

theorem acceptedPolarity {W C : Type} (val : W → Prop) (neg : C → Prop)
    (safe : ∀ c, neg c → ∀ w, ¬val w)
    (a : Answer W C)
    (h : match a with | .yes w => val w | .no c => neg c) :
    (match a with | .yes _ => ∃ w,val w | .no _ => ¬∃ w,val w) := by
  cases a with
  | yes w => exact ⟨w,h⟩
  | no c =>
    intro hw
    obtain ⟨w,hv⟩ := hw
    exact safe c h w hv

theorem retrieved {R A : Type} (decode : R → A) (check : A → Prop)
    (r : R) (h : check (decode r))
    (lookup : (∃ r,check (decode r)) → {a // check a}) :
    check (lookup ⟨r,h⟩).val := (lookup ⟨r,h⟩).property

theorem unsafeVirtual {W C R : Type} (val : W → Prop) (neg : C → Prop)
    (decode : R → C) (safe : ∀ c, neg c → ∀ w, ¬val w)
    (r : R) (w : W) (hv : val w) (h : neg (decode r)) : False :=
  safe (decode r) h w hv

theorem rangeCount (count roots : Nat) (h : count ≤ roots) (rootsBound : roots ≤ 2^10) :
    count ≤ 2^10 := Nat.le_trans h rootsBound

theorem unionCount (candidateCount perCandidate total : Nat)
    (h : total ≤ candidateCount*perCandidate) : total ≤ candidateCount*perCandidate := h

theorem freshLiteral (oldMax newLength : Nat) (h : oldMax < newLength)
    (oldLength : Nat) (hold : oldLength ≤ oldMax) : oldLength ≠ newLength := by omega

#print axioms acceptedPolarity
#print axioms retrieved
#print axioms unsafeVirtual
#print axioms rangeCount
#print axioms unionCount
#print axioms freshLiteral
end R1993
