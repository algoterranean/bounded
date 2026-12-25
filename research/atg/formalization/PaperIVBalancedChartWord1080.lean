import PaperIVBalancedPacked1080

/-! The actual first coordinate of the final deduplicated layout is the
original chart, not an arbitrary chosen nonzero coordinate. This removes
any additional normalization when serializing the polynomial point into
the literal marked vector representation of C1079. -/
namespace ATG.PaperIVBalanced1080
open PaperIVBalanced1079 PaperIVBalanced1078 PaperIVBalanced1077 SparsePLSPoint

theorem wire_chart_first (n k w : Nat) :
    (wireIndex (.inl (chart : Wire n k)) : Fin (allocatedWires n k w).length).val=0 := by
  unfold wireIndex allocatedWires sumList chart
  rfl

theorem coordinate_root_first {n m : Nat} (R : System (Fin n) m) (hn : 0<n) :
    (coordinateIndex R (.inl ⟨0,hn⟩)).val=0 := by
  cases n with
  | zero=>omega
  | succ n=>
    simp only [coordinateIndex]
    unfold coordinateList rootList
    rw [List.finRange_succ]
    rfl

theorem allocWire_pos (n k w : Nat) : 0<(allocatedWires n k w).length := by
  rw [allocatedWires_length]; omega

theorem coordinateList_pos {n m : Nat} (R : System (Fin n) m) (hn : 0<n) :
    0<(coordinateList R).length := by rw [coordinateList_size]; omega

theorem coordinate_chart_first {n k l w : Nat} (L : LOC n k l w) :
    (coordinateIndex L.system (.inl (wireIndex (.inl chart) :
      Fin (allocatedWires n (k+l+l) w).length))).val=0 := by
  have hpos:=allocWire_pos n (k+l+l) w
  have hidx : wireIndex (.inl chart : AllocWire n (k+l+l) w) =
      (⟨0,hpos⟩ : Fin (allocatedWires n (k+l+l) w).length) := Fin.ext (wire_chart_first n (k+l+l) w)
  rw [hidx]
  exact coordinate_root_first L.system hpos

theorem loc_packed_chart {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) (hs : L.optimal s) :
    ∃ z : Fin (coordinateList L.system).length→Bool, SourcePoint L.packed z ∧
      z ⟨0,coordinateList_pos L.system (allocWire_pos n (k+l+l) w)⟩=true := by
  let x:=allocatedVal (valuation L.program true s) L.candidate L.candidateCost L.currentCost
  let v:=x∘wireAt
  have hx:=loc_allocated_extension L s hs
  have hv : SourcePoint L.system v := by
    apply (gate_point_iff _ _).mpr
    constructor
    · intro j
      change gateCondition v (mapEquation wireIndex
        ((allocatedRows L.program L.candidate L.candidateCost L.currentCost)[j.val]'j.isLt))
      apply (mapEquation_exact wireIndex v _).mpr
      have hvx : v∘wireIndex=x := by funext a; exact congrArg x (wireAt_index a)
      rw [hvx]
      exact hx.1 _ (List.getElem_mem j.isLt)
    · obtain ⟨a,ha⟩:=hx.2.1
      exact ⟨wireIndex a,by change x (wireAt (wireIndex a))=true; rwa [wireAt_index]⟩
  have hp:=pull_literal L.system (List.finRange _) (rootList _) (copies L.system) v hv
  have hsupport:=gate_support (indexedRows L.program L.candidate L.candidateCost L.currentCost)
  let z:=PaperIVBalanced1078.pull v∘coordinateAt L.system
  refine ⟨z,(packed_literal_point L.system hsupport _).mp hp,?_⟩
  have hc : coordinateIndex L.system (.inl (wireIndex (.inl chart)))=
      ⟨0,coordinateList_pos L.system (allocWire_pos n (k+l+l) w)⟩ := Fin.ext (coordinate_chart_first L)
  rw [←hc]
  change PaperIVBalanced1078.pull v (coordinateAt L.system (coordinateIndex L.system (.inl (wireIndex (.inl chart)))))=true
  rw [coordinateAt_index]
  change x (wireAt (wireIndex (.inl chart)))=true
  rw [wireAt_index]
  rfl

end ATG.PaperIVBalanced1080
