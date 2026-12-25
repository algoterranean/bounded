import PaperIVBalancedCompose1080
import PaperIVBalancedExtension1080
import PaperIVBalancedFinal1078

/-! Complete standard finite PLS local-optimum reduction from two
separate actually typed Boolean circuits N,C. Candidate cost is generated
by a second copy of C whose inputs are the actual N-output wires, not a
semantic composition hypothesis. Every local optimum lifts to a real
nonzero allocated homogeneous solution, and every coordinate-only
point extracts a genuine local optimum. -/
namespace ATG.PaperIVBalanced1080
open PaperIVBalanced1079 PaperIVBalanced1078 PaperIVBalanced1077 SparsePLSPoint

structure LOC (n k l w : Nat) where
  N : Program n k
  C : Program n l
  nout : Fin n→Output n k
  cout : Fin w→Output n l

def LOC.next {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) : Fin n→Bool :=
  fun i=>valuation L.N true s (outputWire (L.nout i))

def LOC.cost {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) : List Bool :=
  List.ofFn (fun i=>valuation L.C true s (outputWire (L.cout i)))

def LOC.optimal {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) : Prop :=
  unsignedValue (L.cost s)≤unsignedValue (L.cost (L.next s))

def LOC.first {n k l w : Nat} (L : LOC n k l w) : Program n (k+l) :=
  appendProgram L.N L.C Sum.inl

def LOC.arg {n k l w : Nat} (L : LOC n k l w) : Fin n→Output n (k+l) :=
  fun i=>oldOutput l (L.nout i)

def LOC.program {n k l w : Nat} (L : LOC n k l w) : Program n (k+l+l) :=
  appendProgram L.first L.C L.arg

def LOC.candidate {n k l w : Nat} (L : LOC n k l w) : Fin n→Wire n (k+l+l) :=
  fun i=>outputWire (oldOutput l (L.arg i))

def LOC.currentCost {n k l w : Nat} (L : LOC n k l w) : Fin w→Wire n (k+l+l) :=
  fun i=>outputWire (oldOutput l (newOutput Sum.inl (L.cout i)))

def LOC.candidateCost {n k l w : Nat} (L : LOC n k l w) : Fin w→Wire n (k+l+l) :=
  fun i=>outputWire (newOutput L.arg (L.cout i))

theorem loc_candidate_exact {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) :
    neighbour L.program L.candidate s=L.next s := by
  funext i
  unfold neighbour LOC.candidate LOC.program LOC.arg LOC.next
  rw [append_output_old]
  exact append_output_old L.N L.C Sum.inl true s (L.nout i)

theorem loc_current_exact {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) :
    costWord L.program L.currentCost s=L.cost s := by
  unfold costWord LOC.currentCost LOC.program LOC.cost
  congr 1
  funext i
  rw [append_output_old]
  exact append_output_new L.N L.C Sum.inl true s (L.cout i)

theorem loc_candidate_cost_exact {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) :
    costWord L.program L.candidateCost s=L.cost (L.next s) := by
  unfold costWord LOC.candidateCost LOC.program LOC.cost
  congr 1
  funext i
  rw [append_output_new]
  have he : (fun j=>valuation L.first true s (outputWire (L.arg j)))=L.next s := by
    funext j
    exact append_output_old L.N L.C Sum.inl true s (L.nout j)
  rw [he]

theorem loc_composition {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) :
    costWord L.program L.candidateCost s=costWord L.program L.currentCost (neighbour L.program L.candidate s) := by
  rw [loc_candidate_cost_exact,loc_current_exact,loc_candidate_exact]

def LOC.system {n k l w : Nat} (L : LOC n k l w) :=
  indexedSystem L.program L.candidate L.candidateCost L.currentCost

def LOC.recover {n k l w : Nat} (L : LOC n k l w)
    (W : Var L.system→Var L.system→Bool) : Fin n→Bool :=
  fun j=>PaperIVBalanced1078.recoverSource W (wireIndex (.inl (input j)))

theorem loc_allocated_extension {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) (hs : L.optimal s) :
    let x:=allocatedVal (valuation L.program true s) L.candidate L.candidateCost L.currentCost
    satisfiesRows x (allocatedRows L.program L.candidate L.candidateCost L.currentCost) ∧
      (∃ v,x v=true) ∧ ∀ j,x (.inl (input j))=s j := by
  apply allocated_extension
  rw [loc_current_exact,loc_candidate_cost_exact]
  exact hs

theorem loc_indexed_extension {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) (hs : L.optimal s) :
    ∃ z : Fin (allocatedWires n (k+l+l) w).length→Bool,
      SourcePoint L.system z ∧ ∀ j,z (wireIndex (.inl (input j)))=s j := by
  let x:=allocatedVal (valuation L.program true s) L.candidate L.candidateCost L.currentCost
  let z:=x∘wireAt
  have hx:=loc_allocated_extension L s hs
  refine ⟨z,?_,?_⟩
  · apply (gate_point_iff _ _).mpr
    refine ⟨?_,?_⟩
    · intro j
      change gateCondition z (mapEquation wireIndex
        ((allocatedRows L.program L.candidate L.candidateCost L.currentCost)[j.val]'j.isLt))
      apply (mapEquation_exact wireIndex z _).mpr
      have hzx : z∘wireIndex=x := by funext v; exact congrArg x (wireAt_index v)
      rw [hzx]
      exact hx.1 _ (List.getElem_mem j.isLt)
    · obtain ⟨v,hv⟩:=hx.2.1
      exact ⟨wireIndex v,by change x (wireAt (wireIndex v))=true; rwa [wireAt_index]⟩
  · intro j
    change x (wireAt (wireIndex (.inl (input j))))=s j
    rw [wireAt_index]
    exact hx.2.2 j

theorem loc_rank_optimal_iff {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) :
    L.optimal s ↔
      ∃ W : Var L.system→Var L.system→Bool,
        CoordinatePoint (PaperIVBalanced1078.canonicalRows L.system) W ∧ L.recover W=s := by
  constructor
  · intro hs
    obtain ⟨z,hz,he⟩:=loc_indexed_extension L s hs
    obtain ⟨W,⟨hW,hrec⟩,_⟩:=(canonical_unique L.system z).mp hz
    refine ⟨W,hW,?_⟩
    funext i
    change PaperIVBalanced1078.recoverSource W (wireIndex (.inl (input i)))=s i
    rw [hrec]
    exact he i
  · rintro ⟨W,hW,hrec⟩
    have h:=global_rank_optimum L.program L.candidate L.candidateCost L.currentCost W hW
      (loc_composition L)
    change unsignedValue (costWord L.program L.currentCost (L.recover W))≤
      unsignedValue (costWord L.program L.currentCost (neighbour L.program L.candidate (L.recover W))) at h
    rw [hrec,loc_current_exact,loc_current_exact,loc_candidate_exact] at h
    exact h

theorem loc_rank_totality {n k l w : Nat} (L : LOC n k l w) :
    ∃ W : Var L.system→Var L.system→Bool,
      CoordinatePoint (PaperIVBalanced1078.canonicalRows L.system) W := by
  obtain ⟨s,hs⟩:=finite_fixed_exists L.next (fun u=>unsignedValue (L.cost u))
  have hopt : L.optimal s := (normalized_fixed_iff L.next (fun u=>unsignedValue (L.cost u)) s).mp hs
  obtain ⟨W,hW,_⟩:=(loc_rank_optimal_iff L s).mp hopt
  exact ⟨W,hW⟩

theorem loc_rank_sparsity {n k l w : Nat} (L : LOC n k l w) :
    (∀ v,rowIncidence v (PaperIVBalanced1078.canonicalRows L.system)≤3) ∧
      ∀ p∈PaperIVBalanced1078.canonicalRows L.system,p.length≤3 ∧ (rowSupport p).card≤3 :=
  global_row_incidence L.program L.candidate L.candidateCost L.currentCost

end ATG.PaperIVBalanced1080
