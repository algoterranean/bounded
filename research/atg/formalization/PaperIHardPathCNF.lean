import PaperIHardNativeScale

/-! The actual dense unary-name path CNF of Paper I. Every path variable is
zero-based j*N+v; corresponding unary name is j*N+v+1. The true product
path is the unique satisfying assignment. -/
namespace PaperI.HardNative
open ATG.PaperII ATG.PaperII.RawParser PaperI.Native
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
noncomputable section

def pathIndex (L : Layout) (j v : Nat) := j*L.N+v
def pathWidth (L : Layout) := (L.k+1)*L.N
def pathLit (L : Layout) (j v : Nat) (pos : Bool) : Literal := ⟨pathIndex L j v,pos⟩

def layerCNF (L : Layout) : CNF :=
  (List.range (L.k+1)).map fun j=>(List.range L.N).map fun v=>pathLit L j v true
def exclCNF (L : Layout) : CNF :=
  (List.range (L.k+1)).flatMap fun j=>(List.range L.N).flatMap fun u=>
    ((List.range L.N).filter fun v=>decide (u≠v)).map fun v=>[pathLit L j u false,pathLit L j v false]
def rootCNF (L : Layout) : CNF := [[pathLit L 0 0 true]]
def transCNF (L : Layout) : CNF :=
  (List.range L.k).flatMap fun j=>(List.range L.N).flatMap fun u=>
    (List.range L.N).map fun v=>[pathLit L j u false,pathLit L (j+1) v (decide (L.next j u=v))]
def pathCNF (L : Layout) : CNF := layerCNF L++exclCNF L++rootCNF L++transCNF L

theorem pathIndex_bound (L : Layout) (j v : Nat) (hj : j≤L.k) (hv : v<L.N) :
    pathIndex L j v<pathWidth L := by
  have h:=Nat.mul_le_mul_right L.N (show j+1≤L.k+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  unfold pathIndex pathWidth
  omega

theorem clause_fold_max_le (c : List Literal) (n b : Nat) :
    c.foldl (fun m l=>max m (l.zeroBasedName+1)) n≤b ↔
      n≤b ∧ ∀ l∈c,l.zeroBasedName+1≤b := by
  induction c generalizing n with
  | nil=>simp
  | cons l c ih=>simp [List.foldl_cons,ih,max_le_iff,and_assoc]

theorem formula_fold_max_le (f : CNF) (n b : Nat) :
    f.foldl (fun m c=>max m (clauseWidth c)) n≤b ↔
      n≤b ∧ ∀ c∈f,∀ l∈c,l.zeroBasedName+1≤b := by
  induction f generalizing n with
  | nil=>simp
  | cons c f ih=>
    rw [List.foldl_cons,ih,max_le_iff]
    have hc : clauseWidth c≤b↔∀ l∈c,l.zeroBasedName+1≤b := by
      simp [clauseWidth,clause_fold_max_le]
    rw [hc]
    simp [and_assoc]

theorem formulaWidth_iff (f : CNF) (b : Nat) :
    formulaWidth f≤b↔∀ c∈f,∀ l∈c,l.zeroBasedName+1≤b := by
  simp [formulaWidth,formula_fold_max_le]

theorem pathCNF_name_bound (L : Layout) (H : Fits L) :
    ∀ c∈pathCNF L,∀ l∈c,l.zeroBasedName+1≤pathWidth L := by
  intro c hc l hl
  have hb (j v : Nat) (hj : j≤L.k) (hv : v<L.N) (pos : Bool) :
      (pathLit L j v pos).zeroBasedName+1≤pathWidth L := pathIndex_bound L j v hj hv
  simp only [pathCNF,List.mem_append] at hc
  rcases hc with ((hc|hc)|hc)|hc
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hc
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hl
    exact hb j v (by have:=List.mem_range.mp hj;omega) (List.mem_range.mp hv) true
  · obtain ⟨j,hj,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨u,hu,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc
    have hv':=List.mem_range.mp (List.mem_filter.mp hv).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact hb j u (by have:=List.mem_range.mp hj;omega) (List.mem_range.mp hu) false
    · exact hb j v (by have:=List.mem_range.mp hj;omega) hv' false
  · simp [rootCNF] at hc
    subst c
    simp at hl;subst l
    exact hb 0 0 (Nat.zero_le _) H.npos true
  · obtain ⟨j,hj,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨u,hu,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc
    have hj':=List.mem_range.mp hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · exact hb j u hj'.le (List.mem_range.mp hu) false
    · exact hb (j+1) v (by omega) (List.mem_range.mp hv) _

theorem pathCNF_width (L : Layout) (H : Fits L) : formulaWidth (pathCNF L)=pathWidth L := by
  have hle:formulaWidth (pathCNF L)≤pathWidth L:=(formulaWidth_iff _ _).mpr (pathCNF_name_bound L H)
  have hlow := (formulaWidth_iff (pathCNF L) _).mp (Nat.le_refl _)
  let j:=L.k
  let v:=L.N-1
  let c:=(List.range L.N).map fun x=>pathLit L j x true
  have hc : c∈pathCNF L := by
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by dsimp [j];omega),rfl⟩
  have hv : v<L.N := by dsimp [v];have:=H.npos;omega
  have hl : pathLit L j v true∈c := List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩
  have hb:=hlow c hc _ hl
  change pathIndex L j v+1≤formulaWidth (pathCNF L) at hb
  have he : pathIndex L j v+1=pathWidth L := by
    unfold pathIndex pathWidth j v;rw [Nat.add_mul,Nat.one_mul]
    have :=H.npos;omega
  exact Nat.le_antisymm hle (he ▸ hb)

def pathAssignment (L : Layout) : Bits :=
  List.ofFn (fun i : Fin (pathWidth L)=>decide (i.val%L.N=pathVertex L (i.val/L.N)))
def extractedAssignment (L : Layout) (F W : Bits) (T : Nat) : Bits :=
  List.ofFn (fun i : Fin (pathWidth L)=>pathRead L F W T (i.val/L.N) (i.val%L.N))

theorem pathAssignment_bit (L : Layout) (H : Fits L) (j v : Nat) (hj : j≤L.k) (hv : v<L.N) :
    (pathAssignment L).getD (pathIndex L j v) false=true↔v=pathVertex L j := by
  have hidx:=pathIndex_bound L j v hj hv
  have hd : (j*L.N+v)/L.N=j := by rw [Nat.mul_comm j L.N,Nat.mul_add_div H.npos,Nat.div_eq_of_lt hv,Nat.add_zero]
  have hm : (j*L.N+v)%L.N=v := by rw [Nat.mul_comm j L.N,Nat.mul_add_mod,Nat.mod_eq_of_lt hv]
  simp [pathAssignment,pathIndex,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hidx,
    show j*L.N+v<pathWidth L from hidx,hd,hm]

theorem pathLiteral_true (L : Layout) (H : Fits L) (j v : Nat) (hj : j≤L.k) (hv : v<L.N) (pos : Bool) :
    litTrue (pathAssignment L) (pathLit L j v pos)=true↔
      (v=pathVertex L j ↔ pos=true) := by
  have hidx:=pathIndex_bound L j v hj hv
  have hbit:=pathAssignment_bit L H j v hj hv
  unfold litTrue pathLit
  have hh : pathIndex L j v<(pathAssignment L).length := by simpa [pathAssignment] using hidx
  rw [List.getElem?_eq_getElem hh]
  have he : (pathAssignment L).getD (pathIndex L j v) false=(pathAssignment L)[pathIndex L j v] := by
    simp [List.getD_eq_getElem?_getD,hh]
  rw [he] at hbit
  cases pos <;> cases he' : (pathAssignment L)[pathIndex L j v] <;> simp_all

theorem pathAssignment_verifies (L : Layout) (H : Fits L) :
    semanticVerify (pathCNF L) (pathAssignment L)=true := by
  simp only [semanticVerify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true]
  refine ⟨by simp [pathAssignment,pathCNF_width L H],?_⟩
  intro c hc
  simp only [pathCNF,List.mem_append] at hc
  rcases hc with ((hc|hc)|hc)|hc
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hc
    have hj' : j≤L.k := by have:=List.mem_range.mp hj;omega
    let v:=pathVertex L j
    have hv:=pathVertex_bound L H j hj'
    refine ⟨pathLit L j v true,List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩,?_⟩
    exact (pathLiteral_true L H j v hj' hv true).mpr (by simp [v])
  · obtain ⟨j,hj,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨u,hu,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc
    have hj':j≤L.k := by have:=List.mem_range.mp hj;omega
    have hu':=List.mem_range.mp hu
    have hv':=List.mem_range.mp (List.mem_filter.mp hv).1
    have hne : u≠v := of_decide_eq_true (List.mem_filter.mp hv).2
    by_cases h:u=pathVertex L j
    · have hh:v≠pathVertex L j:=fun he=>hne (h.trans he.symm)
      exact ⟨pathLit L j v false,by simp,(pathLiteral_true L H j v hj' hv' false).mpr (by simp [hh])⟩
    · exact ⟨pathLit L j u false,by simp,(pathLiteral_true L H j u hj' hu' false).mpr (by simp [h])⟩
  · simp [rootCNF] at hc;subst c
    exact ⟨pathLit L 0 0 true,by simp,(pathLiteral_true L H 0 0 (Nat.zero_le _) H.npos true).mpr (by simp [pathVertex])⟩
  · obtain ⟨j,hj,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨u,hu,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc
    have hj':=List.mem_range.mp hj
    have hu':=List.mem_range.mp hu
    have hv':=List.mem_range.mp hv
    by_cases h:u=pathVertex L j
    · subst u
      refine ⟨pathLit L (j+1) v (decide (L.next j (pathVertex L j)=v)),by simp,?_⟩
      exact (pathLiteral_true L H (j+1) v (by omega) hv' _).mpr (by simp [pathVertex,eq_comm])
    · exact ⟨pathLit L j u false,by simp,(pathLiteral_true L H j u hj'.le hu' false).mpr (by simp [h])⟩

theorem extractedAssignment_exact (L : Layout) (H : Fits L) (F W : Bits) (T : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T W=true)
    (hn : L.h<F.length) (hT : L.h+2+L.k≤T) :
    extractedAssignment L F W T=pathAssignment L := by
  unfold extractedAssignment pathAssignment
  congr 1
  funext i
  have hv : i.val%L.N<L.N := Nat.mod_lt _ H.npos
  have hj : i.val/L.N≤L.k := by
    have h:=i.isLt
    change i.val<(L.k+1)*L.N at h
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul H.npos).mpr h)
  apply Bool.eq_iff_iff.mpr
  exact (supplied_path_coordinate L H F W T _ _ hc hn hT hj hv).trans (by simp)

theorem extractedAssignment_verifies (L : Layout) (H : Fits L) (F W : Bits) (T : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T W=true)
    (hn : L.h<F.length) (hT : L.h+2+L.k≤T) :
    verify (encodeCNF (pathCNF L)) (mark (extractedAssignment L F W T))=true := by
  rw [extractedAssignment_exact L H F W T hc hn hT]
  exact (verify_iff _ _).mpr ⟨pathAssignment L,rfl,pathCNF L,rfl,pathAssignment_verifies L H⟩

#print axioms pathIndex_bound
#print axioms clause_fold_max_le
#print axioms formula_fold_max_le
#print axioms formulaWidth_iff
#print axioms pathCNF_name_bound
#print axioms pathCNF_width
#print axioms pathAssignment_bit
#print axioms pathLiteral_true
#print axioms pathAssignment_verifies
#print axioms extractedAssignment_exact
#print axioms extractedAssignment_verifies
end
end PaperI.HardNative
