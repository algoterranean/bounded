import PaperIVBalancedGateFormula1083
import PaperIVBalancedLOC1080

/-! Exact two-operation normalization of the actual allocated LOC gate
language from C1080, including the conditional chart guard. These rows
are subsequently serialized by the uniform bounded-model GateWord
compiler. This is the finite gate normalization interface; it does not
yet construct the nonstandard bounded internal N/C allocation itself. -/
namespace ATG.PaperIVBalanced1083
open PaperIVBalanced1078 PaperIVBalanced1079 PaperIVBalanced1080 SparsePLSPoint

structure BinaryRow (α : Type*) where
  a : α
  b : α
  c : α
  isAnd : Bool

def BinaryRow.accepts {α:Type*} (x:α→Bool) (q:BinaryRow α) : Prop :=
  x q.c = if q.isAnd then mulF (x q.a) (x q.b) else addF (x q.a) (x q.b)

def normalize {α:Type*} (z:α) : GateEquation α→BinaryRow α
 | .inputGuard a t=>⟨a,t,a,true⟩
 | .zero a=>⟨a,a,a,false⟩
 | .one a t=>⟨a,t,z,false⟩
 | .copy a b=>⟨a,b,z,false⟩
 | .neg a b t=>⟨b,t,a,false⟩
 | .xor a b c=>⟨b,c,a,false⟩
 | .and a b c=>⟨b,c,a,true⟩
 | .fixed a b=>⟨a,b,z,false⟩

theorem normalized_binary_exact {α:Type*} (x:α→Bool) (z:α) (hz:x z=false) (g:GateEquation α) :
    (normalize z g).accepts x ↔ gateCondition x g := by
  cases g with
  | inputGuard a t => cases ha:x a <;> cases ht:x t <;> simp [normalize,BinaryRow.accepts,gateCondition,mulF,ha,ht]
  | zero a => cases ha:x a <;> simp [normalize,BinaryRow.accepts,gateCondition,addF,ha]
  | one a t => cases ha:x a <;> cases ht:x t <;> simp [normalize,BinaryRow.accepts,gateCondition,addF,ha,ht,hz]
  | copy a b => cases ha:x a <;> cases hb:x b <;> simp [normalize,BinaryRow.accepts,gateCondition,addF,ha,hb,hz]
  | neg a b t => rfl
  | xor a b c => rfl
  | and a b c => rfl
  | fixed a b => cases ha:x a <;> cases hb:x b <;> simp [normalize,BinaryRow.accepts,gateCondition,addF,ha,hb,hz]

def binaryRows {α:Type*} (z:α) (G:List (GateEquation α)) : List (BinaryRow α) :=
  ⟨z,z,z,false⟩ :: G.map (normalize z)

theorem binary_rows_length {α:Type*} (z:α) (G:List (GateEquation α)) :
    (binaryRows z G).length=G.length+1 := by simp [binaryRows]

theorem binary_rows_exact {α:Type*} (z:α) (G:List (GateEquation α)) (x:α→Bool) :
    (∀ q∈binaryRows z G,q.accepts x) ↔ x z=false ∧ satisfiesRows x G := by
  constructor
  · intro h
    have hz : x z=false := by
      have hh:=h ⟨z,z,z,false⟩ (List.mem_cons_self)
      cases hzz:x z <;> simp_all [BinaryRow.accepts,addF]
    exact ⟨hz,fun g hg=>(normalized_binary_exact x z hz g).mp
      (h (normalize z g) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,hg,rfl⟩)))⟩
  · rintro ⟨hz,h⟩ q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · simp [BinaryRow.accepts,addF,hz]
    · obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hq
      exact (normalized_binary_exact x z hz g).mpr (h g hg)

def locBinaryRows {n k l w:Nat} (L:LOC n k l w) : List (BinaryRow (AllocWire n (k+l+l) w)) :=
  binaryRows (.inr (.inl false)) (allocatedRows L.program L.candidate L.candidateCost L.currentCost)

theorem loc_binary_witness {n k l w : Nat} (L : LOC n k l w) (a:Fin n→Bool) :
    L.optimal a ↔ ∃ x:AllocWire n (k+l+l) w→Bool,
      x (.inl chart)=true ∧ (∀ q∈locBinaryRows L,q.accepts x) ∧ ∀ j,x (.inl (input j))=a j := by
  constructor
  · intro ha
    let x:=allocatedVal (valuation L.program true a) L.candidate L.candidateCost L.currentCost
    have h:=loc_allocated_extension L a ha
    refine ⟨x,rfl,(binary_rows_exact _ _ x).mpr ⟨rfl,h.1⟩,h.2.2⟩
  · rintro ⟨x,ht,hx,ha⟩
    have h := allocated_local_optimum L.program L.candidate L.candidateCost L.currentCost x
      ((binary_rows_exact _ _ x).mp hx).2 ht (loc_composition L)
    change unsignedValue (costWord L.program L.currentCost (fun j=>x (.inl (input j))))≤
      unsignedValue (costWord L.program L.currentCost (neighbour L.program L.candidate (fun j=>x (.inl (input j))))) at h
    rw [show (fun j=>x (.inl (input j)))=a from funext ha,loc_current_exact,loc_current_exact,loc_candidate_exact] at h
    exact h

theorem loc_binary_totality {n k l w : Nat} (L : LOC n k l w) :
    ∃ x:AllocWire n (k+l+l) w→Bool, x (.inl chart)=true ∧ ∀ q∈locBinaryRows L,q.accepts x := by
  obtain ⟨a,ha⟩:=finite_fixed_exists L.next (fun u=>unsignedValue (L.cost u))
  have hopt : L.optimal a := (normalized_fixed_iff L.next (fun u=>unsignedValue (L.cost u)) a).mp ha
  obtain ⟨x,hx,hr,_⟩:=(loc_binary_witness L a).mp hopt
  exact ⟨x,hx,hr⟩

end ATG.PaperIVBalanced1083
