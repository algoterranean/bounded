import PaperIVBalancedCircuit1079
import PaperIVBalancedLocalOptimum1078

/-! Global allocation of every comparator/mux output with disjoint tags.
The supplied topological program computes neighbour/current-cost/
candidate-cost wires; all normalization-tail rows are generated here.
No equality witness can spoof the global wire identity. -/
namespace ATG.PaperIVBalanced1079
open PaperIVBalanced1078 SparsePLSPoint

inductive CompareAux
  | notA | eligible | newLess | xorLess | andLess | less | xorAB | eqAB | equal
  deriving DecidableEq

inductive MuxAux
  | notSelect | left | right | out
  deriving DecidableEq

abbrev AllocWire (n k w : Nat) :=
  Wire n k ⊕ (Bool ⊕ ((Fin w × CompareAux) ⊕ (Fin n × MuxAux)))

def auxInit {n k w : Nat} : AllocWire n k w × AllocWire n k w :=
  (.inr (.inl false),.inr (.inl true))

def cmp {n k w : Nat} (i : Fin w) (a : CompareAux) : AllocWire n k w :=
  .inr (.inr (.inl (i,a)))

def mx {n k w : Nat} (i : Fin n) (a : MuxAux) : AllocWire n k w :=
  .inr (.inr (.inr (i,a)))

def mapEquation {α β : Type*} (f : α→β) : GateEquation α→GateEquation β
  | .inputGuard x t=>.inputGuard (f x) (f t)
  | .zero z=>.zero (f z)
  | .one z t=>.one (f z) (f t)
  | .copy z u=>.copy (f z) (f u)
  | .neg z u t=>.neg (f z) (f u) (f t)
  | .xor z u v=>.xor (f z) (f u) (f v)
  | .and z u v=>.and (f z) (f u) (f v)
  | .fixed z a=>.fixed (f z) (f a)

theorem mapEquation_exact {α β : Type*} (f : α→β) (x : β→Bool) (g : GateEquation α) :
    gateCondition x (mapEquation f g) ↔ gateCondition (x∘f) g := by cases g <;> rfl

def compareBlocks {n k w : Nat} (candidateCost currentCost : Fin w→Wire n k) :
    List (CompareBlock (AllocWire n k w)) :=
  List.ofFn (fun i=>({
    a:=.inl (candidateCost i), b:=.inl (currentCost i),
    notA:=cmp i .notA, eligible:=cmp i .eligible, newLess:=cmp i .newLess,
    xorLess:=cmp i .xorLess, andLess:=cmp i .andLess, less:=cmp i .less,
    xorAB:=cmp i .xorAB, eqAB:=cmp i .eqAB, equal:=cmp i .equal }))

def muxBlocks {n k w : Nat} (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) (i : Fin n) : MuxBlock (AllocWire n k w) :=
  { select:=(compareOut auxInit (compareBlocks candidateCost currentCost)).1,
    a:=.inl (candidate i),b:=.inl (input i),
    notSelect:=mx i .notSelect,left:=mx i .left,right:=mx i .right,out:=mx i .out }

def allocatedRows {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) : List (GateEquation (AllocWire n k w)) :=
  (sourceRows G).map (mapEquation Sum.inl) ++
    normalizationTail (.inl chart) auxInit (compareBlocks candidateCost currentCost)
      (List.ofFn (muxBlocks candidate candidateCost currentCost))

theorem allocatedRows_length {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) :
    (allocatedRows G candidate candidateCost currentCost).length=n+k+2+9*w+5*n := by
  simp [allocatedRows,normalizationTail_length,sourceRows_length,compareBlocks]
  omega

theorem allocated_base {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) (x : AllocWire n k w→Bool)
    (h : satisfiesRows x (allocatedRows G candidate candidateCost currentCost)) :
    satisfiesRows (x∘Sum.inl) (sourceRows G) := by
  intro g hg
  exact (mapEquation_exact Sum.inl x g).mp
    (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨g,hg,rfl⟩)))

theorem allocated_tail {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) (x : AllocWire n k w→Bool)
    (h : satisfiesRows x (allocatedRows G candidate candidateCost currentCost)) :
    satisfiesRows x (normalizationTail (.inl chart) auxInit (compareBlocks candidateCost currentCost)
      (List.ofFn (muxBlocks candidate candidateCost currentCost))) := by
  intro g hg
  exact h g (List.mem_append_right _ hg)

def neighbour {n k : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (a : Fin n→Bool) : Fin n→Bool := fun i=>valuation G true a (candidate i)

def costWord {n k w : Nat} (G : Program n k) (cost : Fin w→Wire n k)
    (a : Fin n→Bool) : List Bool := List.ofFn (fun i=>valuation G true a (cost i))

theorem compareBlocks_left {n k w : Nat} (x : AllocWire n k w→Bool)
    (a b : Fin w→Wire n k) :
    (compareBlocks a b).map (fun q=>x q.a)=List.ofFn (fun i=>x (.inl (a i))) := by
  simp [compareBlocks,List.map_ofFn,Function.comp_def]

theorem compareBlocks_right {n k w : Nat} (x : AllocWire n k w→Bool)
    (a b : Fin w→Wire n k) :
    (compareBlocks a b).map (fun q=>x q.b)=List.ofFn (fun i=>x (.inl (b i))) := by
  simp [compareBlocks,List.map_ofFn,Function.comp_def]

/-- Real allocated literal equations yield a genuine local optimum of
the actual base circuit, conditional only on the conventional functional
composition property of candidate-cost wires. -/
theorem allocated_local_optimum {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) (x : AllocWire n k w→Bool)
    (h : satisfiesRows x (allocatedRows G candidate candidateCost currentCost))
    (ht : x (.inl chart)=true)
    (hcomp : ∀ a,costWord G candidateCost a=costWord G currentCost (neighbour G candidate a)) :
    let a : Fin n→Bool := fun j=>x (.inl (input j))
    unsignedValue (costWord G currentCost a)≤
      unsignedValue (costWord G currentCost (neighbour G candidate a)) := by
  let a : Fin n→Bool := fun j=>x (.inl (input j))
  have hbase:=allocated_base G candidate candidateCost currentCost x h
  have he := valuation_unique G (x∘Sum.inl) hbase
  change x (.inl chart)=true at ht
  have he' : (x∘Sum.inl)=valuation G true a := by
    simpa [Function.comp_def,a,ht] using he
  have hx (v : Wire n k) : x (.inl v)=valuation G true a v := congrFun he' v
  apply normalizationTail_local_optimum (neighbour G candidate) (costWord G currentCost) w
    (fun a=>by simp [costWord]) a x (.inl chart) auxInit (compareBlocks candidateCost currentCost)
    (muxBlocks candidate candidateCost currentCost) ht (allocated_tail G candidate candidateCost currentCost x h)
  · rw [compareBlocks_left,←hcomp]
    simp only [costWord,hx]
  · rw [compareBlocks_right]
    simp only [costWord,hx]
  · intro i; rfl
  · intro i; exact hx (candidate i)
  · intro i; rfl

end ATG.PaperIVBalanced1079
