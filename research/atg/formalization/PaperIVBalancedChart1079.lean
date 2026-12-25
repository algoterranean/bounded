import PaperIVBalancedAllocation1079

/-! No point at infinity in the actually allocated global normalization
source: if the chart vanishes, all base wires, comparator auxiliary
wires, initial state wires, and mux auxiliary wires vanish. -/
namespace ATG.PaperIVBalanced1079
open PaperIVBalanced1078 SparsePLSPoint

def compareAuxWires {α : Type*} (B : CompareBlock α) : List α :=
  [B.notA,B.eligible,B.newLess,B.xorLess,B.andLess,B.less,B.xorAB,B.eqAB,B.equal]

def muxAuxWires {α : Type*} (B : MuxBlock α) : List α :=
  [B.notSelect,B.left,B.right,B.out]

theorem compareBlock_zero {α : Type*} (x : α→Bool) (t l e : α) (B : CompareBlock α)
    (ht : x t=false) (hl : x l=false) (he : x e=false) (ha : x B.a=false) (hb : x B.b=false)
    (h : satisfiesRows x (compareBlockRows t l e B)) : ∀ v∈compareAuxWires B,x v=false := by
  have h1:=h (.neg B.notA B.a t) (by simp [compareBlockRows])
  have h2:=h (.and B.eligible e B.notA) (by simp [compareBlockRows])
  have h3:=h (.and B.newLess B.eligible B.b) (by simp [compareBlockRows])
  have h4:=h (.xor B.xorLess l B.newLess) (by simp [compareBlockRows])
  have h5:=h (.and B.andLess l B.newLess) (by simp [compareBlockRows])
  have h6:=h (.xor B.less B.xorLess B.andLess) (by simp [compareBlockRows])
  have h7:=h (.xor B.xorAB B.a B.b) (by simp [compareBlockRows])
  have h8:=h (.neg B.eqAB B.xorAB t) (by simp [compareBlockRows])
  have h9:=h (.and B.equal e B.eqAB) (by simp [compareBlockRows])
  simp only [gateCondition] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro v hv
  simp [compareAuxWires] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [h1,h2,h3,h4,h5,h6,h7,h8,h9,ht,hl,he,ha,hb,addF,mulF]

theorem muxBlock_zero {α : Type*} (x : α→Bool) (t : α) (B : MuxBlock α)
    (ht : x t=false) (hs : x B.select=false) (ha : x B.a=false) (hb : x B.b=false)
    (h : satisfiesRows x (muxBlockRows t B)) : ∀ v∈muxAuxWires B,x v=false := by
  have h1:=h (.neg B.notSelect B.select t) (by simp [muxBlockRows])
  have h2:=h (.and B.left B.select B.a) (by simp [muxBlockRows])
  have h3:=h (.and B.right B.notSelect B.b) (by simp [muxBlockRows])
  have h4:=h (.xor B.out B.left B.right) (by simp [muxBlockRows])
  simp only [gateCondition] at h1 h2 h3 h4
  intro v hv
  simp [muxAuxWires] at hv
  rcases hv with rfl|rfl|rfl|rfl <;> simp [h1,h2,h3,h4,ht,hs,ha,hb,addF,mulF]

theorem compareRows_zero {α : Type*} (x : α→Bool) (t : α) (init : α×α) (bs : List (CompareBlock α))
    (ht : x t=false) (hinputs : ∀ B∈bs,x B.a=false ∧ x B.b=false)
    (h : satisfiesRows x (compareRows t init bs)) :
    x init.1=false ∧ x init.2=false ∧ x (compareOut init bs).1=false ∧ x (compareOut init bs).2=false ∧
      ∀ B∈bs,∀ v∈compareAuxWires B,x v=false := by
  induction bs with
  | nil =>
    have h1:=h (.zero init.1) (by simp [compareRows])
    have h2:=h (.one init.2 t) (by simp [compareRows])
    change x init.1=false at h1
    change x init.2=x t at h2
    rw [ht] at h2
    simp [compareOut,h1,h2]
  | cons B bs ih =>
    have htail : satisfiesRows x (compareRows t init bs):=fun r hr=>h r (List.mem_append_left _ hr)
    have hblock : satisfiesRows x (compareBlockRows t (compareOut init bs).1 (compareOut init bs).2 B):=
      fun r hr=>h r (List.mem_append_right _ hr)
    obtain ⟨h1,h2,hl,he,hold⟩:=ih (fun r hr=>hinputs r (List.mem_cons_of_mem _ hr)) htail
    obtain ⟨ha,hb⟩:=hinputs B (by simp)
    have hnew:=compareBlock_zero x t _ _ B ht hl he ha hb hblock
    refine ⟨h1,h2,hnew B.less (by simp [compareAuxWires]),
      hnew B.equal (by simp [compareAuxWires]),?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hnew
    · exact hold b hb

theorem allocated_chart_false_zero {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) (x : AllocWire n k w→Bool)
    (h : satisfiesRows x (allocatedRows G candidate candidateCost currentCost))
    (ht : x (.inl chart)=false) : ∀ v,x v=false := by
  let bs := compareBlocks candidateCost currentCost
  let ms := List.ofFn (muxBlocks candidate candidateCost currentCost)
  have hbase := allocated_base G candidate candidateCost currentCost x h
  have hz : ∀ v : Wire n k,x (.inl v)=false := chart_false_zero G (x∘Sum.inl) hbase ht
  have htail := allocated_tail G candidate candidateCost currentCost x h
  have hb : satisfiesRows x (compareRows (.inl chart) auxInit bs) :=
    fun g hg=>htail g (List.mem_append_left _ hg)
  have hi : ∀ B∈bs,x B.a=false ∧ x B.b=false := by
    intro B hB
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hB
    exact ⟨hz _,hz _⟩
  obtain ⟨hinit1,hinit2,hless,heq,hcompare⟩:=compareRows_zero x (.inl chart) auxInit bs ht hi hb
  have hmux (i : Fin n) : ∀ v∈muxAuxWires (muxBlocks candidate candidateCost currentCost i),x v=false := by
    let B:=muxBlocks candidate candidateCost currentCost i
    have hs : satisfiesRows x (muxBlockRows (.inl chart) B) := by
      intro g hg
      exact htail g (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨B,by simp [B],List.mem_append_left _ hg⟩))
    exact muxBlock_zero x (.inl chart) B ht hless (hz _) (hz _) hs
  intro v
  rcases v with v|b|⟨i,a⟩|⟨i,a⟩
  · exact hz v
  · cases b
    · exact hinit1
    · exact hinit2
  · let B : CompareBlock (AllocWire n k w) := {
      a:=.inl (candidateCost i), b:=.inl (currentCost i), notA:=cmp i .notA,
      eligible:=cmp i .eligible,newLess:=cmp i .newLess,xorLess:=cmp i .xorLess,andLess:=cmp i .andLess,
      less:=cmp i .less,xorAB:=cmp i .xorAB,eqAB:=cmp i .eqAB,equal:=cmp i .equal}
    have hB : B∈bs := List.mem_ofFn.mpr ⟨i,rfl⟩
    apply hcompare B hB
    cases a <;> simp [compareAuxWires,B,cmp]
  · apply hmux i
    cases a <;> simp [muxAuxWires,muxBlocks,mx]

theorem allocated_nonzero_chart {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) (x : AllocWire n k w→Bool)
    (h : satisfiesRows x (allocatedRows G candidate candidateCost currentCost))
    (hn : ∃ v,x v=true) : x (.inl chart)=true := by
  cases ht : x (.inl chart) with
  | true=>rfl
  | false=>obtain ⟨v,hv⟩:=hn; rw [allocated_chart_false_zero G candidate candidateCost currentCost x h ht v] at hv; contradiction

theorem allocated_nonzero_optimum {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (candidateCost currentCost : Fin w→Wire n k) (x : AllocWire n k w→Bool)
    (h : satisfiesRows x (allocatedRows G candidate candidateCost currentCost)) (hn : ∃ v,x v=true)
    (hcomp : ∀ a,costWord G candidateCost a=costWord G currentCost (neighbour G candidate a)) :
    let a : Fin n→Bool := fun j=>x (.inl (input j))
    unsignedValue (costWord G currentCost a)≤unsignedValue (costWord G currentCost (neighbour G candidate a)) :=
  allocated_local_optimum G candidate candidateCost currentCost x h
    (allocated_nonzero_chart G candidate candidateCost currentCost x h hn) hcomp

end ATG.PaperIVBalanced1079
