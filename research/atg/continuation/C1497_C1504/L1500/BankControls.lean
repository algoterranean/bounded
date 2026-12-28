import Diagram
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470
namespace Bank1500

def GoodBank {α : Type} (P : Nat → α → Prop) (xs : List α) : Prop :=
  ∀ i, i<xs.length → ∃ a, xs[i]? = some a ∧ P i a

theorem extend_bank {α : Type} (P : Nat → α → Prop) (xs : List α) (a : α)
    (h : GoodBank P xs) (ha : P xs.length a) : GoodBank P (xs++[a]) := by
  intro i hi
  have hi' : i ≤ xs.length := by simp at hi; omega
  by_cases hlt : i<xs.length
  · obtain ⟨v,hv,hp⟩ := h i hlt
    exact ⟨v,by rw [List.getElem?_append_left hlt]; exact hv,hp⟩
  · have hEq : i=xs.length := by omega
    subst i
    exact ⟨a,by simp,ha⟩

def base (j:Nat):Bits := ATG.PaperII.encodeCNF (List.replicate (j+1) [⟨0,true⟩,⟨0,false⟩])
def reply (j:Nat):Reply := choose Hyes (base j) 2 1 [true,true]
def localControl (j:Nat):Bool :=
  Q (markedCode .decision Hyes) 2 (base j) [] (reply j) &&
  Q (markedCode .decision Hyes) 2 (base j) [true,true] (reply j)
#eval (List.range 4).map (fun j => (localControl j, (reply j).packed.length, (reply j).clock.length))
#print axioms extend_bank
end Bank1500
