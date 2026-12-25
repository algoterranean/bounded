import PaperIVCoordinateReduction1087
import PaperIVBalancedTypedCircuit1087

namespace ATG.PaperIVCounting1088
open ATG.PaperIVCoordinate1077 ATG.PaperIVBalanced1078 ATG.PaperIVBalanced1079 SparsePLSPoint
open scoped BigOperators

abbrev Clause (α : Type*) := Fin 3 → α × Bool

def triple {α : Type*} (a b c : α) (i : Fin 3) : α :=
  if i=0 then a else if i=1 then b else c

def ClauseSat {α : Type*} (x : α→Bool) (C : Clause α) : Prop :=
  ∃ i, x (C i).1=(C i).2

theorem tripleSat {α : Type*} (x : α→Bool) (a b c : α×Bool) :
    ClauseSat x (triple a b c) ↔ x a.1=a.2 ∨ x b.1=b.2 ∨ x c.1=c.2 := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> simp [triple] at hi ⊢
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h|h|h)
    · exact ⟨0, by simpa [triple]⟩
    · exact ⟨1, by simpa [triple]⟩
    · exact ⟨2, by simpa [triple]⟩

def taut {α : Type*} (z : α) : Clause α := triple (z,true) (z,false) (z,true)

theorem taut_sat {α : Type*} (x : α→Bool) (z : α) : ClauseSat x (taut z) := by
  rw [taut,tripleSat]
  cases h:x z <;> simp [h]

def pin {α : Type*} (z : α) (b : Bool) : Clause α := triple (z,b) (z,b) (z,b)

theorem pin_sat {α : Type*} (x : α→Bool) (z : α) (b : Bool) :
    ClauseSat x (pin z b) ↔ x z=b := by simp [pin,tripleSat]

def pattern (i : Fin 8) : Bool × Bool × Bool :=
  (decide (i.val%2=1),decide ((i.val/2)%2=1),decide (i.val/4=1))

theorem pattern_surjective (a b c : Bool) :
    ∃ i : Fin 8, pattern i=(a,b,c) := by
  cases a <;> cases b <;> cases c <;> decide

def forbid {α : Type*} (u v z : α) (a b c : Bool) : Clause α :=
  triple (u,!a) (v,!b) (z,!c)

theorem forbid_sat {α : Type*} (x : α→Bool) (u v z : α) (a b c : Bool) :
    ClauseSat x (forbid u v z a b c) ↔ ¬(x u=a ∧ x v=b ∧ x z=c) := by
  rw [forbid,tripleSat]
  cases a <;> cases b <;> cases c <;>
    cases hu : x u <;> cases hv : x v <;> cases hz : x z <;> simp

/-- One concrete three-literal clause per assignment to the three
possibly repeated wire positions. Allowed assignments produce tautologies;
forbidden assignments produce a clause excluding exactly that pattern. -/
def truthClause {α : Type*} (u v z : α) (ok : Bool→Bool→Bool→Bool) (i : Fin 8) : Clause α :=
  let (a,b,c) := pattern i
  if ok a b c then taut z else forbid u v z a b c

theorem truthClause_exact {α : Type*} (x : α→Bool) (u v z : α)
    (ok : Bool→Bool→Bool→Bool) :
    (∀ i, ClauseSat x (truthClause u v z ok i)) ↔ ok (x u) (x v) (x z)=true := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := pattern_surjective (x u) (x v) (x z)
    have hc := h i
    unfold truthClause at hc
    rw [hi] at hc
    by_contra hn
    simp only [Bool.eq_false_iff.mpr hn, Bool.false_eq_true, if_false] at hc
    exact (forbid_sat x _ _ _ _ _ _).mp hc ⟨rfl,rfl,rfl⟩
  · intro h i
    unfold truthClause
    rcases hi:pattern i with ⟨a,b,c⟩
    by_cases hok:ok a b c=true
    · simp [hok,taut_sat]
    · simp only [hok,if_false]
      apply (forbid_sat x _ _ _ _ _ _).mpr
      rintro ⟨hu,hv,hz⟩
      rw [hu,hv,hz] at h
      exact hok h

def gateClause {α : Type*} : GateEquation α → Fin 8 → Clause α
  | .inputGuard a t => truthClause a t a fun u v _ => !u || v
  | .zero z => truthClause z z z fun _ _ c => !c
  | .one z t => truthClause t t z fun u _ c => c==u
  | .copy z u => truthClause u u z fun u _ c => c==u
  | .neg z u t => truthClause u t z fun a b c => c==addF a b
  | .xor z u v => truthClause u v z fun a b c => c==addF a b
  | .and z u v => truthClause u v z fun a b c => c==mulF a b
  | .fixed z u => truthClause u u z fun u _ c => c==u

theorem gateClause_exact {α : Type*} (x : α→Bool) (g : GateEquation α) :
    (∀ i, ClauseSat x (gateClause g i)) ↔ gateCondition x g := by
  cases g <;> simp only [gateClause,truthClause_exact,gateCondition,beq_iff_eq]
  · rename_i a t
    cases ha:x a <;> cases ht:x t <;> simp [ha,ht]
  · rename_i z
    cases hz:x z <;> simp [hz]

theorem mapClause_sat {α β : Type*} (f : α→β) (x : β→Bool) (C : Clause α) :
    ClauseSat x (fun j => (f (C j).1,(C j).2)) ↔ ClauseSat (x∘f) C := Iff.rfl

theorem cnf_clause_tally {n m : Nat} (F : CNF3 n m) (x : Fin n→Bool) (j : Fin m) :
    1≤clauseTally F x j ↔ ClauseSat x (F j) := by
  unfold clauseTally ClauseSat
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have hz : (∑ k : Fin 3, if x (F j k).1 = (F j k).2 then (1:Nat) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [hn k]
    omega
  · rintro ⟨i,hi⟩
    have h : (if x (F j i).1=(F j i).2 then (1:Nat) else 0)≤
      ∑ k : Fin 3, if x (F j k).1=(F j k).2 then 1 else 0 :=
      Finset.single_le_sum (f := fun k : Fin 3 => if x (F j k).1=(F j k).2 then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa [hi] using h

#print axioms tripleSat
#print axioms taut_sat
#print axioms pin_sat
#print axioms pattern_surjective
#print axioms forbid_sat
#print axioms truthClause_exact
#print axioms gateClause_exact
#print axioms mapClause_sat
#print axioms cnf_clause_tally
end ATG.PaperIVCounting1088
