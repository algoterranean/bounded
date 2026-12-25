import PaperIVBalancedChart1079

/-! The global tagged wire allocation has an explicit finite enumeration
and executable index/inverse, so the actual row array is a Fin-indexed
source compatible with the C1078 sparse coordinate compiler. -/
namespace ATG.PaperIVBalanced1079
open PaperIVBalanced1078 PaperIVBalanced1077

def sumList {α β : Type*} (a : List α) (b : List β) : List (α⊕β) :=
  a.map Sum.inl ++ b.map Sum.inr

theorem sumList_nodup {α β : Type*} (a : List α) (b : List β) (ha : a.Nodup) (hb : b.Nodup) :
    (sumList a b).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨ha.map (fun _ _ h=>Sum.inl.inj h),hb.map (fun _ _ h=>Sum.inr.inj h),?_⟩
  intro v hv hw
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hv
  obtain ⟨b,hb,h⟩:=List.mem_map.mp hw
  cases h

theorem sumList_covers {α β : Type*} (a : List α) (b : List β) (ha : ∀ x,x∈a) (hb : ∀ x,x∈b)
    (v : α⊕β) : v∈sumList a b := by
  cases v with
  | inl x=>exact List.mem_append_left _ (List.mem_map.mpr ⟨x,ha x,rfl⟩)
  | inr x=>exact List.mem_append_right _ (List.mem_map.mpr ⟨x,hb x,rfl⟩)

def cmpTags : List CompareAux := [.notA,.eligible,.newLess,.xorLess,.andLess,.less,.xorAB,.eqAB,.equal]
def muxTags : List MuxAux := [.notSelect,.left,.right,.out]

def allocatedWires (n k w : Nat) : List (AllocWire n k w) :=
  sumList (sumList (none::(List.finRange n).map some) (List.finRange k))
    (sumList [false,true] (sumList ((List.finRange w) ×ˢ cmpTags) ((List.finRange n) ×ˢ muxTags)))

theorem allocatedWires_nodup (n k w : Nat) : (allocatedWires n k w).Nodup := by
  apply sumList_nodup
  · apply sumList_nodup
    · exact List.nodup_cons.mpr ⟨by simp,(List.nodup_finRange n).map (fun _ _ h=>Option.some.inj h)⟩
    · exact List.nodup_finRange k
  · apply sumList_nodup _ _ (by decide)
    apply sumList_nodup
    · exact (List.nodup_finRange w).product (by decide : cmpTags.Nodup)
    · exact (List.nodup_finRange n).product (by decide : muxTags.Nodup)

theorem allocatedWires_covers (n k w : Nat) (v : AllocWire n k w) : v∈allocatedWires n k w := by
  apply sumList_covers _ _ _ _ v
  · apply sumList_covers
    · intro x; cases x <;> simp
    · exact List.mem_finRange
  · apply sumList_covers
    · intro b; cases b <;> simp
    · apply sumList_covers
      · rintro ⟨i,t⟩; cases t <;> simp [cmpTags,List.mem_product]
      · rintro ⟨i,t⟩; cases t <;> simp [muxTags,List.mem_product]

theorem allocatedWires_length (n k w : Nat) :
    (allocatedWires n k w).length=1+n+k+2+9*w+4*n := by
  simp [allocatedWires,sumList,List.length_product,cmpTags,muxTags]
  omega

local instance allocBEq (n k w : Nat) : BEq (AllocWire n k w) :=
  ⟨fun a b=>decide (a=b)⟩
local instance allocLawfulBEq (n k w : Nat) : LawfulBEq (AllocWire n k w) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def wireIndex {n k w : Nat} (v : AllocWire n k w) : Fin (allocatedWires n k w).length :=
  ⟨(allocatedWires n k w).idxOf v,List.idxOf_lt_length_iff.mpr (allocatedWires_covers n k w v)⟩

def wireAt {n k w : Nat} (i : Fin (allocatedWires n k w).length) : AllocWire n k w :=
  (allocatedWires n k w)[i.val]'i.isLt

theorem wireAt_index {n k w : Nat} (v : AllocWire n k w) : wireAt (wireIndex v)=v :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (allocatedWires_covers n k w v))

theorem wireIndex_at {n k w : Nat} (i : Fin (allocatedWires n k w).length) :
    wireIndex (wireAt i)=i := by
  apply Fin.ext
  exact (allocatedWires_nodup n k w).idxOf_getElem i.val i.isLt

def indexedRows {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) :
    Fin (allocatedRows G candidate candidateCost currentCost).length→
      GateEquation (Fin (allocatedWires n k w).length) :=
  fun j=>mapEquation wireIndex ((allocatedRows G candidate candidateCost currentCost)[j.val]'j.isLt)

theorem indexed_nonzero_optimum {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k)
    (z : Fin (allocatedWires n k w).length→Bool)
    (hz : SourcePoint (gateSystem (indexedRows G candidate candidateCost currentCost)) z)
    (hcomp : ∀ a,costWord G candidateCost a=costWord G currentCost (neighbour G candidate a)) :
    let a : Fin n→Bool := fun j=>z (wireIndex (.inl (input j)))
    unsignedValue (costWord G currentCost a)≤unsignedValue (costWord G currentCost (neighbour G candidate a)) := by
  have hh:=(gate_point_iff _ _).mp hz
  let x : AllocWire n k w→Bool := z∘wireIndex
  have hs : satisfiesRows x (allocatedRows G candidate candidateCost currentCost) := by
    intro g hg
    obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hg
    have hr:=hh.1 ⟨i,hi⟩
    change gateCondition z (mapEquation wireIndex ((allocatedRows G candidate candidateCost currentCost)[i]'hi)) at hr
    rw [he] at hr
    exact (mapEquation_exact wireIndex z g).mp hr
  have hn : ∃ v,x v=true := by
    obtain ⟨i,hi⟩:=hh.2
    exact ⟨wireAt i,by change z (wireIndex (wireAt i))=true; rw [wireIndex_at]; exact hi⟩
  exact allocated_nonzero_optimum G candidate candidateCost currentCost x hs hn hcomp

end ATG.PaperIVBalanced1079
