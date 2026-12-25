import PaperIHardPathCNF

/-! The path CNF forces the whole actual product path, not just one
possible certificate or output bit. -/
namespace PaperI.HardNative
open ATG.PaperII ATG.PaperII.RawParser PaperI.Native
noncomputable section
set_option maxHeartbeats 800000

theorem pathLit_get (L : Layout) (a : Bits) (ha : a.length=pathWidth L)
    (j v : Nat) (hj : j≤L.k) (hv : v<L.N) (p : Bool) :
    litTrue a (pathLit L j v p)=true↔a.getD (pathIndex L j v) false=p := by
  have hidx := pathIndex_bound L j v hj hv
  have hx : pathIndex L j v<a.length := ha.symm ▸ hidx
  simp [litTrue,pathLit,List.getD_eq_getElem?_getD,hx]

theorem pathCNF_root_mem (L : Layout) : [pathLit L 0 0 true]∈pathCNF L := by
  apply List.mem_append_left
  apply List.mem_append_right
  simp [rootCNF]

theorem pathCNF_excl_mem (L : Layout) (j u v : Nat) (hj : j≤L.k) (hu : u<L.N) (hv : v<L.N) (hne : u≠v) :
    [pathLit L j u false,pathLit L j v false]∈pathCNF L := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hu,
      List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨List.mem_range.mpr hv,decide_eq_true hne⟩,rfl⟩⟩⟩

theorem pathCNF_trans_mem (L : Layout) (j u v : Nat) (hj : j<L.k) (hu : u<L.N) (hv : v<L.N) :
    [pathLit L j u false,pathLit L (j+1) v (decide (L.next j u=v))]∈pathCNF L := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,
    List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hu,List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩⟩⟩

theorem pathCNF_forces (L : Layout) (H : Fits L) (a : Bits) (ha : semanticVerify (pathCNF L) a=true) :
    ∀ j≤L.k,∀ v<L.N,a.getD (pathIndex L j v) false=true↔v=pathVertex L j := by
  simp only [semanticVerify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,pathCNF_width L H] at ha
  have hroot:=ha.2 _ (pathCNF_root_mem L)
  have hr : a.getD (pathIndex L 0 0) false=true := by
    obtain ⟨l,hl,ht⟩:=hroot
    simp at hl
    subst l
    exact (pathLit_get L a ha.1 0 0 (Nat.zero_le _) H.npos true).mp ht
  intro j hj
  induction j with
  | zero=>
    intro v hv
    by_cases he:v=0
    · subst v; change a.getD (pathIndex L 0 0) false=true↔(0:Nat)=0; rw [hr];simp
    · have hx:=ha.2 _ (pathCNF_excl_mem L 0 0 v (Nat.zero_le _) H.npos hv (Ne.symm he))
      obtain ⟨l,hl,ht⟩:=hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl
      · have hfalse:=(pathLit_get L a ha.1 0 0 (Nat.zero_le _) H.npos false).mp ht
        change a.getD (pathIndex L 0 0) false=false at hfalse
        rw [hr] at hfalse
        contradiction
      · have hf :=(pathLit_get L a ha.1 0 v (Nat.zero_le _) hv false).mp ht
        change a.getD (pathIndex L 0 v) false=true↔v=0
        rw [hf]
        simp [he]
  | succ j ih=>
    intro v hv
    have hj' : j<L.k := by omega
    let u:=pathVertex L j
    have hu:=pathVertex_bound L H j hj'.le
    have hold : a.getD (pathIndex L j u) false=true := (ih hj'.le u hu).mpr rfl
    obtain ⟨l,hl,ht⟩:=ha.2 _ (pathCNF_trans_mem L j u v hj' hu hv)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl
    · have hfalse := (pathLit_get L a ha.1 j u hj'.le hu false).mp ht
      change a.getD (pathIndex L j u) false=false at hfalse
      rw [hold] at hfalse
      contradiction
    · have hnext := (pathLit_get L a ha.1 (j+1) v hj hv _).mp ht
      rw [hnext]
      simp [u,pathVertex,eq_comm]

theorem pathCNF_unique (L : Layout) (H : Fits L) (a : Bits)
    (ha : semanticVerify (pathCNF L) a=true) : a=pathAssignment L := by
  have hlen : a.length=pathWidth L := by
    have h:=ha
    simp only [semanticVerify,Bool.and_eq_true,beq_iff_eq,pathCNF_width L H] at h
    exact h.1
  apply List.ext_getElem
  · simp [hlen,pathAssignment]
  · intro i hi hi'
    let j:=i/L.N
    let v:=i%L.N
    have hv : v<L.N := Nat.mod_lt _ H.npos
    have hj : j≤L.k := by
      have hh : i<(L.k+1)*L.N := by change i<pathWidth L; rwa [←hlen]
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul H.npos).mpr hh)
    have he : pathIndex L j v=i := by
      unfold pathIndex j v
      rw [Nat.mul_comm]
      exact Nat.div_add_mod i L.N
    have h1 := pathCNF_forces L H a ha j hj v hv
    have h2 := pathAssignment_bit L H j v hj hv
    rw [he] at h1 h2
    simp [List.getD_eq_getElem?_getD,hi,hi'] at h1 h2
    exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)

#print axioms pathLit_get
#print axioms pathCNF_root_mem
#print axioms pathCNF_excl_mem
#print axioms pathCNF_trans_mem
#print axioms pathCNF_forces
#print axioms pathCNF_unique
end
end PaperI.HardNative
