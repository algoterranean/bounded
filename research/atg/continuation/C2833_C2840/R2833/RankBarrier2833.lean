import PaperII
namespace R2833
open ATG.PaperII

-- Pointwise incidence bound for a hash cell containing k target seeds.
-- A singleton contributes one to the indicator; a non-singleton
-- contributes enough ordered distinct pairs to cover all its hits.
def isOne (k : Nat) : Nat := if k=1 then 1 else 0
theorem hit_pair_bound (k : Nat) :
    k ≤ isOne k + k*(k-1) := by
  by_cases h : k≤1
  · have hh : k=0 ∨ k=1 := by omega
    rcases hh with rfl|rfl <;> decide
  · have hk : 1≤k-1 := by omega
    have hm := Nat.mul_le_mul_left k hk
    simp only [Nat.mul_one] at hm
    exact Nat.le_trans hm (Nat.le_add_left _ _)

theorem sum_hit_pair_bound (ks : List Nat) :
    ks.sum ≤ (ks.map isOne).sum+(ks.map (fun k=>k*(k-1))).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.sum_cons,List.map_cons]
    have h := hit_pair_bound k
    omega

-- Two possible outputs, zero and one hidden Boolean vector, lie on
-- one affine column line over every modulus p≥2, not just F₂.
theorem two_outputs_line {n p : Nat} (hp : 2≤p) (w : Fin n→Nat)
    (hw : ∀ i,w i<2) (b : Bool) :
    ∃ c : Nat, c<p ∧
      ∀ i,(if b then w i else 0)=(c*w i)%p := by
  cases b with
  | false=>exact ⟨0,by omega,by intro; simp⟩
  | true=>
    refine ⟨1,by omega,?_⟩
    intro i
    simp only [if_true,Nat.one_mul]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hw i) hp)).symm

-- Semantic rank gap core: an arbitrary predicate gates all output bits.
-- Satisfiable predicate permits every vector, unsatisfiable permits only zero.
def gated {α β : Type} (P : α→Bool) (zero : β) (x : α) (z : β) :=
    if P x then z else zero
theorem gated_full {α β : Type} (P : α→Bool) (zero : β)
    (h : ∃ x,P x=true) :
    ∀ z : β, ∃ x,gated P zero x z=z := by
  obtain ⟨x,hx⟩:=h
  intro z;exact ⟨x,by simp [gated,hx]⟩
theorem gated_zero {α β : Type} (P : α→Bool) (zero : β)
    (h : ∀ x,P x=false) :
    ∀ x z,gated P zero x z=zero := by
  intro x z;simp [gated,h x]

-- On promised input, an envelope menu containing the genuine marked
-- witness has a verified selectable candidate. Off promise, no false
-- witness passes the actual literal verifier.
def select (F : Word) (menu : List Word) := menu.find? (RawParser.verify F)
theorem select_sound {F menu w} (h : select F menu=some w) :
    RawParser.verify F w=true := List.find?_some h
theorem select_complete (F : Word) (menu : List Word) (w : Word)
    (hm:w∈menu) (hv:RawParser.verify F w=true) :
    ∃ a,select F menu=some a ∧ RawParser.verify F a=true := by
  cases h:select F menu with
  | some a=>exact ⟨a,rfl,select_sound h⟩
  | none=>
    have hn : ∀ a∈menu,RawParser.verify F a=false := by
      simpa [select,List.find?_eq_none] using h
    rw [hn _ hm] at hv
    contradiction
#print axioms hit_pair_bound
#print axioms sum_hit_pair_bound
#print axioms two_outputs_line
#print axioms gated_full
#print axioms gated_zero
#print axioms select_sound
#print axioms select_complete
end R2833
