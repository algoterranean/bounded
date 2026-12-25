import PaperIVBalancedLOC1080

/-! Parsimony of the actual global LOC-to-sparse-rank compiler:
for each designated optimum, all gate, comparator and mux wires are
uniquely fixed by the input; deduplicated copies and matrix factors
then admit exactly one coordinate-only witness. -/
namespace ATG.PaperIVBalanced1080
open PaperIVBalanced1079 PaperIVBalanced1078 PaperIVBalanced1077 SparsePLSPoint

theorem compare_block_unique {α : Type*} (x y : α→Bool) (t l e : α) (B : CompareBlock α)
    (ht : x t=y t) (hl : x l=y l) (he : x e=y e) (ha : x B.a=y B.a) (hb : x B.b=y B.b)
    (hx : satisfiesRows x (compareBlockRows t l e B))
    (hy : satisfiesRows y (compareBlockRows t l e B)) :
    ∀ v∈compareAuxWires B,x v=y v := by
  have h1 (z : α→Bool) (h : satisfiesRows z (compareBlockRows t l e B)) :
      z B.notA=addF (z B.a) (z t) := h (.neg B.notA B.a t) (by simp [compareBlockRows])
  have h2 (z : α→Bool) (h : satisfiesRows z (compareBlockRows t l e B)) :
      z B.eligible=mulF (z e) (z B.notA) := h (.and B.eligible e B.notA) (by simp [compareBlockRows])
  have h3 (z : α→Bool) (h : satisfiesRows z (compareBlockRows t l e B)) :
      z B.newLess=mulF (z B.eligible) (z B.b) := h (.and B.newLess B.eligible B.b) (by simp [compareBlockRows])
  have h4 (z : α→Bool) (h : satisfiesRows z (compareBlockRows t l e B)) :
      z B.xorLess=addF (z l) (z B.newLess) := h (.xor B.xorLess l B.newLess) (by simp [compareBlockRows])
  have h5 (z : α→Bool) (h : satisfiesRows z (compareBlockRows t l e B)) :
      z B.andLess=mulF (z l) (z B.newLess) := h (.and B.andLess l B.newLess) (by simp [compareBlockRows])
  have h6 (z : α→Bool) (h : satisfiesRows z (compareBlockRows t l e B)) :
      z B.less=addF (z B.xorLess) (z B.andLess) := h (.xor B.less B.xorLess B.andLess) (by simp [compareBlockRows])
  have h7 (z : α→Bool) (h : satisfiesRows z (compareBlockRows t l e B)) :
      z B.xorAB=addF (z B.a) (z B.b) := h (.xor B.xorAB B.a B.b) (by simp [compareBlockRows])
  have h8 (z : α→Bool) (h : satisfiesRows z (compareBlockRows t l e B)) :
      z B.eqAB=addF (z B.xorAB) (z t) := h (.neg B.eqAB B.xorAB t) (by simp [compareBlockRows])
  have h9 (z : α→Bool) (h : satisfiesRows z (compareBlockRows t l e B)) :
      z B.equal=mulF (z e) (z B.eqAB) := h (.and B.equal e B.eqAB) (by simp [compareBlockRows])
  intro v hv
  simp [compareAuxWires] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [h1 x hx,h2 x hx,h3 x hx,h4 x hx,h5 x hx,h6 x hx,h7 x hx,h8 x hx,h9 x hx,
      h1 y hy,h2 y hy,h3 y hy,h4 y hy,h5 y hy,h6 y hy,h7 y hy,h8 y hy,h9 y hy,ht,hl,he,ha,hb]

theorem mux_block_unique {α : Type*} (x y : α→Bool) (t : α) (B : MuxBlock α)
    (ht : x t=y t) (hs : x B.select=y B.select) (ha : x B.a=y B.a) (hb : x B.b=y B.b)
    (hx : satisfiesRows x (muxBlockRows t B)) (hy : satisfiesRows y (muxBlockRows t B)) :
    ∀ v∈muxAuxWires B,x v=y v := by
  have h1 (z : α→Bool) (h : satisfiesRows z (muxBlockRows t B)) :
      z B.notSelect=addF (z B.select) (z t) := h (.neg B.notSelect B.select t) (by simp [muxBlockRows])
  have h2 (z : α→Bool) (h : satisfiesRows z (muxBlockRows t B)) :
      z B.left=mulF (z B.select) (z B.a) := h (.and B.left B.select B.a) (by simp [muxBlockRows])
  have h3 (z : α→Bool) (h : satisfiesRows z (muxBlockRows t B)) :
      z B.right=mulF (z B.notSelect) (z B.b) := h (.and B.right B.notSelect B.b) (by simp [muxBlockRows])
  have h4 (z : α→Bool) (h : satisfiesRows z (muxBlockRows t B)) :
      z B.out=addF (z B.left) (z B.right) := h (.xor B.out B.left B.right) (by simp [muxBlockRows])
  intro v hv
  simp [muxAuxWires] at hv
  rcases hv with rfl|rfl|rfl|rfl <;>
    simp only [h1 x hx,h2 x hx,h3 x hx,h4 x hx,h1 y hy,h2 y hy,h3 y hy,h4 y hy,ht,hs,ha,hb]

theorem compare_chain_unique {α : Type*} (x y : α→Bool) (t : α) (init : α×α)
    (bs : List (CompareBlock α)) (ht : x t=y t)
    (hinputs : ∀ B∈bs,x B.a=y B.a ∧ x B.b=y B.b)
    (hx : satisfiesRows x (compareRows t init bs))
    (hy : satisfiesRows y (compareRows t init bs)) :
    x init.1=y init.1 ∧ x init.2=y init.2 ∧
    x (compareOut init bs).1=y (compareOut init bs).1 ∧
    x (compareOut init bs).2=y (compareOut init bs).2 ∧
    ∀ B∈bs,∀ v∈compareAuxWires B,x v=y v := by
  induction bs with
  | nil =>
    have h1 (z : α→Bool) (h : satisfiesRows z (compareRows t init [])) :
      z init.1=false := h (.zero init.1) (by simp [compareRows])
    have h2 (z : α→Bool) (h : satisfiesRows z (compareRows t init [])) :
      z init.2=z t := h (.one init.2 t) (by simp [compareRows])
    simp [compareOut,h1 x hx,h1 y hy,h2 x hx,h2 y hy,ht]
  | cons B bs ih =>
    have hx' : satisfiesRows x (compareRows t init bs) :=
      fun g hg=>hx g (List.mem_append_left _ hg)
    have hy' : satisfiesRows y (compareRows t init bs) :=
      fun g hg=>hy g (List.mem_append_left _ hg)
    have hxb : satisfiesRows x (compareBlockRows t (compareOut init bs).1 (compareOut init bs).2 B) :=
      fun g hg=>hx g (List.mem_append_right _ hg)
    have hyb : satisfiesRows y (compareBlockRows t (compareOut init bs).1 (compareOut init bs).2 B) :=
      fun g hg=>hy g (List.mem_append_right _ hg)
    obtain ⟨h1,h2,hl,he,hs⟩:=ih (fun b hb=>hinputs b (List.mem_cons_of_mem _ hb)) hx' hy'
    obtain ⟨ha,hb⟩:=hinputs B (by simp)
    have hnew:=compare_block_unique x y t _ _ B ht hl he ha hb hxb hyb
    refine ⟨h1,h2,hnew B.less (by simp [compareAuxWires]),
      hnew B.equal (by simp [compareAuxWires]),?_⟩
    intro b hb v hv
    rcases List.mem_cons.mp hb with rfl|hb
    · exact hnew v hv
    · exact hs b hb v hv

theorem allocated_unique {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (a b : Fin w→Wire n k) (x y : AllocWire n k w→Bool)
    (hx : satisfiesRows x (allocatedRows G candidate a b))
    (hy : satisfiesRows y (allocatedRows G candidate a b))
    (hnx : ∃ v,x v=true) (hny : ∃ v,y v=true)
    (hinput : ∀ j,x (.inl (input j))=y (.inl (input j))) : x=y := by
  have htx:=allocated_nonzero_chart G candidate a b x hx hnx
  have hty:=allocated_nonzero_chart G candidate a b y hy hny
  have ht:=htx.trans hty.symm
  have hbaseX:=valuation_unique G (x∘Sum.inl) (allocated_base G candidate a b x hx)
  have hbaseY:=valuation_unique G (y∘Sum.inl) (allocated_base G candidate a b y hy)
  have hbase : ∀ v : Wire n k,x (.inl v)=y (.inl v) := by
    have he : (x∘Sum.inl)=(y∘Sum.inl) := by
      calc
        _=valuation G (x (.inl chart)) (fun j=>x (.inl (input j))) := hbaseX
        _=valuation G (y (.inl chart)) (fun j=>y (.inl (input j))) := by rw [ht,funext hinput]
        _=_:=hbaseY.symm
    exact congrFun he
  have htailX:=allocated_tail G candidate a b x hx
  have htailY:=allocated_tail G candidate a b y hy
  let bs:=compareBlocks a b
  have hcx : satisfiesRows x (compareRows (.inl chart) auxInit bs) :=
    fun g hg=>htailX g (List.mem_append_left _ hg)
  have hcy : satisfiesRows y (compareRows (.inl chart) auxInit bs) :=
    fun g hg=>htailY g (List.mem_append_left _ hg)
  have hci : ∀ B∈bs,x B.a=y B.a ∧ x B.b=y B.b := by
    intro B hB
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hB
    exact ⟨hbase _,hbase _⟩
  obtain ⟨hinit1,hinit2,hless,heq,hcmp⟩:=compare_chain_unique x y (.inl chart) auxInit bs ht hci hcx hcy
  have hmux (i : Fin n) : ∀ v∈muxAuxWires (muxBlocks candidate a b i),x v=y v := by
    let B:=muxBlocks candidate a b i
    have hmx : satisfiesRows x (muxBlockRows (.inl chart) B) := by
      intro g hg
      exact htailX g (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨B,by simp [B],List.mem_append_left _ hg⟩))
    have hmy : satisfiesRows y (muxBlockRows (.inl chart) B) := by
      intro g hg
      exact htailY g (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨B,by simp [B],List.mem_append_left _ hg⟩))
    exact mux_block_unique x y (.inl chart) B ht hless (hbase _) (hbase _) hmx hmy
  funext v
  rcases v with v|b0|⟨i,q⟩|⟨i,q⟩
  · exact hbase v
  · cases b0
    · exact hinit1
    · exact hinit2
  · let B:=blockAt a b i
    have hB : B∈bs := List.mem_ofFn.mpr ⟨i,rfl⟩
    apply hcmp B hB
    cases q <;> simp [compareAuxWires,B,blockAt,PaperIVBalanced1079.cmp]
  · apply hmux i
    cases q <;> simp [muxAuxWires,muxBlocks,mx]

theorem indexed_source_unique {n k l w : Nat} (L : LOC n k l w)
    (z z' : Fin (allocatedWires n (k+l+l) w).length→Bool)
    (hz : SourcePoint L.system z) (hz' : SourcePoint L.system z')
    (hi : ∀ j,z (wireIndex (.inl (input j)))=z' (wireIndex (.inl (input j)))) : z=z' := by
  let x:=z∘wireIndex
  let y:=z'∘wireIndex
  have hx (p : Fin (allocatedWires n (k+l+l) w).length→Bool) (hp : SourcePoint L.system p) :
      satisfiesRows (p∘wireIndex) (allocatedRows L.program L.candidate L.candidateCost L.currentCost) ∧
      ∃ v,p (wireIndex v)=true := by
    have hh:=(gate_point_iff _ _).mp hp
    constructor
    · intro g hg
      obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hg
      have hr:=hh.1 ⟨i,hi⟩
      change gateCondition p (mapEquation wireIndex
        ((allocatedRows L.program L.candidate L.candidateCost L.currentCost)[i]'hi)) at hr
      rw [he] at hr
      exact (mapEquation_exact wireIndex p g).mp hr
    · obtain ⟨i,hi⟩:=hh.2
      exact ⟨wireAt i,by rw [wireIndex_at]; exact hi⟩
  have he:=allocated_unique L.program L.candidate L.candidateCost L.currentCost x y
    (hx z hz).1 (hx z' hz').1 (hx z hz).2 (hx z' hz').2 hi
  funext i
  have hh:=congrFun he (wireAt i)
  simpa [x,y,Function.comp_def,wireIndex_at] using hh

theorem loc_rank_unique_iff {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) :
    L.optimal s ↔
      ∃! W : Var L.system→Var L.system→Bool,
        CoordinatePoint (PaperIVBalanced1078.canonicalRows L.system) W ∧ L.recover W=s := by
  constructor
  · intro hs
    obtain ⟨W,hW,hrec⟩:=(loc_rank_optimal_iff L s).mp hs
    refine ⟨W,⟨hW,hrec⟩,?_⟩
    intro W' h'
    have h1:=canonical_recover L.system W hW
    have h2:=canonical_recover L.system W' h'.1
    have he : PaperIVBalanced1078.recoverSource W'=PaperIVBalanced1078.recoverSource W := by
      apply indexed_source_unique L _ _ h2.1 h1.1
      intro i
      change L.recover W' i=L.recover W i
      rw [h'.2,hrec]
    calc
      W'=outer (PaperIVBalanced1078.pull (PaperIVBalanced1078.recoverSource W')):=h2.2
      _=outer (PaperIVBalanced1078.pull (PaperIVBalanced1078.recoverSource W)):=by rw [he]
      _=W:=h1.2.symm
  · rintro ⟨W,hW,_⟩
    exact (loc_rank_optimal_iff L s).mpr ⟨W,hW⟩

end ATG.PaperIVBalanced1080
