import PaperIVBalancedSize1078

/-! An actual typed literal row generator for the complete normalized
Boolean-circuit homogeneous gate language (shared-anchor input guards,
zero/one/copy/neg/xor/and gate equations, and fixed-output equalities).
Sparsification does not require any separate fanout hypothesis. -/
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint
variable {n m : Nat}

inductive GateEquation (α : Type*)
  | inputGuard (x t : α)
  | zero (z : α)
  | one (z t : α)
  | copy (z u : α)
  | neg (z u t : α)
  | xor (z u v : α)
  | and (z u v : α)
  | fixed (z x : α)
  deriving Repr

def slots3 {α : Type*} (a b c : Option (α×α)) (j : Fin 3) : Option (α×α) :=
  if j=0 then a else if j=1 then b else c

def gateSlots {α : Type*} : GateEquation α → Fin 3 → Option (α×α)
  | .inputGuard x t => slots3 (some (x,x)) (some (x,t)) none
  | .zero z => slots3 (some (z,z)) none none
  | .one z t => slots3 (some (z,z)) (some (t,t)) none
  | .copy z u => slots3 (some (z,z)) (some (u,u)) none
  | .neg z u t => slots3 (some (z,z)) (some (u,u)) (some (t,t))
  | .xor z u v => slots3 (some (z,z)) (some (u,u)) (some (v,v))
  | .and z u v => slots3 (some (z,z)) (some (u,v)) none
  | .fixed z x => slots3 (some (z,z)) (some (x,x)) none

def gateVariableList {α : Type*} : GateEquation α → List α
  | .inputGuard x t => [x,t]
  | .zero z => [z]
  | .one z t => [z,t]
  | .copy z u => [z,u]
  | .neg z u t => [z,u,t]
  | .xor z u v => [z,u,v]
  | .and z u v => [z,u,v]
  | .fixed z x => [z,x]

def gateCondition {α : Type*} (x : α→Bool) : GateEquation α → Prop
  | .inputGuard a t => x t=true ∨ x a=false
  | .zero z => x z=false
  | .one z t => x z=x t
  | .copy z u => x z=x u
  | .neg z u t => x z=addF (x u) (x t)
  | .xor z u v => x z=addF (x u) (x v)
  | .and z u v => x z=mulF (x u) (x v)
  | .fixed z a => x z=x a

theorem gate_eval (g : GateEquation (Fin n)) (x : Fin n→Bool) :
    eval3 (fun j=>qvalue x (gateSlots g j))=false ↔ gateCondition x g := by
  cases g with
  | inputGuard a t => cases ha:x a <;> cases ht:x t <;> simp [gateSlots,slots3,eval3,qvalue,gateCondition,ha,ht,addF,mulF]
  | zero z => cases hz:x z <;> simp [gateSlots,slots3,eval3,qvalue,gateCondition,hz,addF,mulF]
  | one z t => cases hz:x z <;> cases ht:x t <;> simp [gateSlots,slots3,eval3,qvalue,gateCondition,hz,ht,addF,mulF]
  | copy z u => cases hz:x z <;> cases hu:x u <;> simp [gateSlots,slots3,eval3,qvalue,gateCondition,hz,hu,addF,mulF]
  | neg z u t => cases hz:x z <;> cases hu:x u <;> cases ht:x t <;> simp [gateSlots,slots3,eval3,qvalue,gateCondition,hz,hu,ht,addF,mulF]
  | xor z u v => cases hz:x z <;> cases hu:x u <;> cases hv:x v <;> simp [gateSlots,slots3,eval3,qvalue,gateCondition,hz,hu,hv,addF,mulF]
  | and z u v => cases hz:x z <;> cases hu:x u <;> cases hv:x v <;> simp [gateSlots,slots3,eval3,qvalue,gateCondition,hz,hu,hv,addF,mulF]
  | fixed z a => cases hz:x z <;> cases ha:x a <;> simp [gateSlots,slots3,eval3,qvalue,gateCondition,hz,ha,addF,mulF]

theorem gate_endpoint (g : GateEquation (Fin n)) (j : Fin 3) (a b : Fin n)
    (h : gateSlots g j=some (a,b)) :
    a∈gateVariableList g ∧ b∈gateVariableList g := by
  cases g <;> by_cases h0:j=0 <;> by_cases h1:j=1 <;> simp_all [gateSlots,slots3,gateVariableList]
  all_goals obtain ⟨ha,hb⟩:=h; subst_vars; simp_all

theorem gate_size (g : GateEquation (Fin n)) : (gateVariableList g).length≤3 := by
  cases g <;> simp [gateVariableList]

def gateSystem (G : Fin m→GateEquation (Fin n)) : System (Fin n) m :=
  fun r=>gateSlots (G r)

theorem gate_support (G : Fin m→GateEquation (Fin n)) (r : Fin m) :
    (supportList (gateSystem G) r).length≤3 := by
  rw [←List.toFinset_card_of_nodup (support_nodup (gateSystem G) r)]
  have hsub : (supportList (gateSystem G) r).toFinset ⊆ (gateVariableList (G r)).toFinset := by
    intro a ha
    have hm:=List.mem_toFinset.mp ha
    simp only [supportList,List.mem_filter,List.mem_finRange,true_and] at hm
    obtain ⟨j,hj,h⟩:=List.any_eq_true.mp hm
    cases he : gateSlots (G r) j with
    | none => simp [gateSystem,he] at h
    | some e =>
      rcases e with ⟨u,v⟩
      simp [gateSystem,he,touches] at h
      obtain ⟨hu,hv⟩:=gate_endpoint (G r) j u v he
      apply List.mem_toFinset.mpr
      rcases h with h|h
      · exact h ▸ hu
      · exact h ▸ hv
  exact (Finset.card_le_card hsub).trans
    ((List.toFinset_card_le _).trans (gate_size (G r)))

theorem gate_point_iff (G : Fin m→GateEquation (Fin n)) (x : Fin n→Bool) :
    SourcePoint (gateSystem G) x ↔ (∀ r,gateCondition x (G r)) ∧ ∃ a,x a=true := by
  simp only [SourcePoint,srcValue,gateSystem,gate_eval]

theorem gate_coordinate_unique (G : Fin m→GateEquation (Fin n)) (x : Fin n→Bool) :
    ((∀ r,gateCondition x (G r)) ∧ ∃ a,x a=true) ↔
      ∃! W : Var (gateSystem G)→Var (gateSystem G)→Bool,
        CoordinatePoint (canonicalRows (gateSystem G)) W ∧ recoverSource W=x := by
  rw [←gate_point_iff]
  exact canonical_unique _ _

theorem gate_compiler_bounds (G : Fin m→GateEquation (Fin n)) :
    (coordinateList (gateSystem G)).length≤n+3*m ∧
    (canonicalRows (gateSystem G)).length≤4*m ∧
    (∀ v,rowIncidence v (canonicalRows (gateSystem G))≤3) ∧
    (∀ p∈canonicalRows (gateSystem G),p.length≤3 ∧ (rowSupport p).card≤3) := by
  have h:=copies_bound (gateSystem G) (gate_support G)
  constructor
  · rw [coordinateList_size]
    omega
  constructor
  · rw [canonical_row_count]
    omega
  exact canonical_sparsity _ (gate_support G)

end ATG.PaperIVBalanced1078
