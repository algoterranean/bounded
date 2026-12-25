import PaperIMFVSyntax
import PaperIMFVPerfectHeap

/-! Actual finite raw MFV word, every copied tree node addressed by its
binary heap path. Supplied full evaluation forces all physical node
values, not only the root. -/
namespace PaperI.MFV
open PaperI.Native PaperI.NativeFormula ATG.TwoSorted PaperI.VirtualWordSyntax PaperI.DynamicProof
noncomputable section
set_option maxHeartbeats 1800000

def pathOf (v : Nat) : List Bool :=
  if hv:v≠0 then Classical.choose (heapAddr_exhaust v.log2 v ((Nat.log2_eq_iff hv).mp rfl).1 ((Nat.log2_eq_iff hv).mp rfl).2)
  else []

theorem pathOf_spec (v : Nat) (hv:v≠0) : (pathOf v).length=v.log2∧heapAddr (pathOf v)=v := by
  unfold pathOf
  rw [dif_pos hv]
  exact Classical.choose_spec (heapAddr_exhaust v.log2 v ((Nat.log2_eq_iff hv).mp rfl).1 ((Nat.log2_eq_iff hv).mp rfl).2)

theorem pathOf_addr (p : List Bool) : pathOf (heapAddr p)=p := by
  have hb:=heapAddr_bounds p
  have hv:heapAddr p≠0 := by have := Nat.two_pow_pos p.length;omega
  have hl := (Nat.log2_eq_iff hv).mpr hb
  have hs:=pathOf_spec _ hv
  exact heapAddr_injective_len p.length _ p (hs.1.trans hl) rfl hs.2

def heapLabels {h : Nat} (T : Perfect h) : Bits :=
  List.ofFn fun v : Fin (2^h)=>nodeLabel T (pathOf v.val)
def heapLeaves {h : Nat} (T : Perfect h) : Bits :=
  List.ofFn fun j : Fin (2^h)=>nodeValue T (pathOf (2^h+j.val))
def heapWord {h : Nat} (T : Perfect h) : Bits :=
  mfvWord (2^h) (heapLabels T) (heapLeaves T)

theorem heapWord_valid {h : Nat} (T : Perfect h) : ValidAt (2^h) (heapWord T) := by
  let a:=2^h
  have hG:(heapLabels T).length=a := by simp [heapLabels,a]
  have hI:(heapLeaves T).length=a := by simp [heapLeaves,a]
  have ha:0<a := Nat.two_pow_pos h
  refine ⟨by omega,?_,?_,?_,?_⟩
  · simp [heapWord,mfvWord,mfvRaw,mark,hG,hI,a];omega
  · have hl:(mfvRaw a (heapLabels T) (heapLeaves T)).length=3*a+1 := by simp [mfvRaw,hG,hI];omega
    unfold heapWord mfvWord
    rw [←hl]
    exact (marked_bit_view _ _).mpr (Or.inl rfl)
  · unfold heapWord mfvWord mfvRaw bitAt
    rw [mark_getD_data (by simp [hG,hI,a] <;> omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]
  · intro i hi
    unfold heapWord mfvWord mfvRaw bitAt
    rw [mark_getD_data (by simp [hG,hI,a] <;> omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left,List.getElem?_replicate,hi]

theorem heapWord_gate {h : Nat} (T : Perfect h) (v : Nat) (hv:v<2^h) :
    (heapWord T).getD (2^h+1+v) false=nodeLabel T (pathOf v) := by
  unfold heapWord mfvWord mfvRaw
  rw [mark_getD_data (by simp [heapLabels,heapLeaves];omega)]
  have he:(List.replicate (2^h) true++[false]++heapLabels T++heapLeaves T)=
      (List.replicate (2^h) true++[false])++(heapLabels T++heapLeaves T) := by simp
  rw [he,show 2^h+1+v=(List.replicate (2^h) true++[false]).length+v by simp,append_getD_right]
  rw [append_getD_left _ _ _ (by simpa [heapLabels] using hv)]
  simp [heapLabels,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hv]

theorem heapWord_leaf {h : Nat} (T : Perfect h) (j : Nat) (hj:j<2^h) :
    (heapWord T).getD (2*(2^h)+1+j) false=nodeValue T (pathOf (2^h+j)) := by
  unfold heapWord mfvWord mfvRaw
  rw [mark_getD_data (by simp [heapLabels,heapLeaves];omega)]
  have he:2*(2^h)+1+j=(List.replicate (2^h) true++[false]++heapLabels T).length+j := by simp [heapLabels];omega
  rw [he,append_getD_right]
  simp [heapLeaves,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hj]

theorem supplied_heap_node {h : Nat} (T : Perfect h) (Y : Bits) (hy:HeapEval (2^h) (heapWord T) Y) :
    ∀ {k : Nat} (U : Perfect k) (p : List Bool),p.length+k=h→
      descend T p=some ⟨k,U⟩→(bitAt Y (heapAddr p)↔treeValue U=true) := by
  intro k U
  induction U with
  | leaf v=>
    intro p hp hd
    let x:=heapAddr p-2^h
    have hb:=heapAddr_bounds p
    have hp':p.length=h := by omega
    rw [hp'] at hb
    have hx:x<2^h := by unfold x;rw [pow_succ] at hb;omega
    have he:2^h+x=heapAddr p := by unfold x;omega
    have hleaf:=hy.2.2.1 x hx
    rw [he] at hleaf
    unfold bitAt at hleaf
    rw [heapWord_leaf T x hx,he,pathOf_addr] at hleaf
    unfold nodeValue at hleaf
    rw [hd] at hleaf
    exact hleaf
  | @gate k b L R ihL ihR=>
    intro p hp hd
    have hb:=heapAddr_bounds p
    have hv:heapAddr p<2^h := hb.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hv1:1≤heapAddr p := by have := Nat.two_pow_pos p.length;omega
    have hl:descend T (p++[false])=some ⟨k,L⟩ := by rw [descend_append,hd];simp [descend]
    have hr:descend T (p++[true])=some ⟨k,R⟩ := by rw [descend_append,hd];simp [descend]
    have hL:=ihL (p++[false]) (by simp;omega) hl
    have hR:=ihR (p++[true]) (by simp;omega) hr
    rw [heapAddr_append] at hL hR
    have heq:=hy.2.2.2 _ hv hv1
    unfold bitAt at heq hL hR ⊢
    rw [heapWord_gate T _ hv,pathOf_addr] at heq
    unfold nodeLabel at heq
    rw [hd] at heq
    cases b <;> simp_all [treeValue]

#print axioms pathOf_spec
#print axioms pathOf_addr
#print axioms heapWord_valid
#print axioms heapWord_gate
#print axioms heapWord_leaf
#print axioms supplied_heap_node
end
end PaperI.MFV
