import PaperIMFVIntervalPrefix

/-! A genuine complete finite heap value array. This standard array is
not claimed represented until a bounded constructor is supplied. -/
namespace PaperI.MFV
open ATG.CanonicalStrings ATG.NonstandardStrings PaperI.Native PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def heapArray {h : Nat} (T : Perfect h) : Bits :=
  trim (List.ofFn fun v:Fin (2*2^h)=>nodeValue T (pathOf v.val))

theorem heapArray_bit {h : Nat} (T : Perfect h) (v : Nat) (hv:v<2*2^h) :
    bitAt (heapArray T) v↔nodeValue T (pathOf v)=true := by
  change rawBit v (trim (List.ofFn fun j:Fin (2*2^h)=>nodeValue T (pathOf j.val)))↔_
  rw [trim_bit]
  simp [rawBit,List.getElem?_ofFn,hv]

theorem pathOf_children (v : Nat) (hv:v>0) :
    pathOf (2*v)=pathOf v++[false]∧pathOf (2*v+1)=pathOf v++[true] := by
  have h:=pathOf_spec v (by omega)
  have hf:heapAddr (pathOf v++[false])=2*v := by rw [heapAddr_append,h.2];simp
  have ht:heapAddr (pathOf v++[true])=2*v+1 := by rw [heapAddr_append,h.2];simp
  exact ⟨hf ▸ pathOf_addr _,ht ▸ pathOf_addr _⟩

theorem nodeValue_gate {h : Nat} (T : Perfect h) (p : List Bool) (hp:p.length<h) :
    nodeValue T p=if nodeLabel T p then nodeValue T (p++[false]) && nodeValue T (p++[true])
      else nodeValue T (p++[false]) || nodeValue T (p++[true]) := by
  obtain ⟨U,hU⟩:=descend_height T p hp.le
  have hpos:0<h-p.length := by omega
  generalize he : h-p.length = k at U hU hpos
  cases U with
  | leaf b=>omega
  | @gate k b L R=>
    have hl:descend T (p++[false])=some ⟨k,L⟩ := by rw [descend_append,hU];simp [descend]
    have hr:descend T (p++[true])=some ⟨k,R⟩ := by rw [descend_append,hU];simp [descend]
    unfold nodeValue nodeLabel
    rw [hU,hl,hr]
    rfl

theorem heapArray_valid {h : Nat} (T : Perfect h) : HeapEval (2^h) (heapWord T) (heapArray T) := by
  refine ⟨heapWord_valid T,?_,?_,?_⟩
  · exact (trim_length _).trans (by simp)
  · intro j hj
    rw [heapArray_bit T _ (by omega)]
    unfold bitAt
    rw [heapWord_leaf T j hj]
  · intro v hv hv1
    have hv2:2*v<2*2^h := by omega
    have hv3:2*v+1<2*2^h := by omega
    rw [heapArray_bit T v (by omega),heapArray_bit T _ hv2,heapArray_bit T _ hv3]
    have hpath:=pathOf_spec v (by omega)
    have hp:(pathOf v).length<h := by
      have hb:=heapAddr_bounds (pathOf v)
      rw [hpath.2] at hb
      by_contra! hn
      have he:=Nat.pow_le_pow_right (by decide : 0<2) hn
      omega
    have hh:=nodeValue_gate T (pathOf v) hp
    obtain ⟨hl,hr⟩:=pathOf_children v (by omega)
    rw [hl,hr,hh]
    unfold bitAt
    rw [heapWord_gate T v hv]
    cases hLabel:nodeLabel T (pathOf v) <;> simp [hLabel]

theorem heapArray_forces_root {h : Nat} (T : Perfect h) :
    bitAt (heapArray T) 1↔treeValue T=true := by
  have hb:1<2*2^h := by have := Nat.two_pow_pos h;omega
  rw [heapArray_bit T _ hb,show (1:Nat)=heapAddr [] from rfl,pathOf_addr]
  unfold nodeValue
  cases T <;> rfl

#print axioms heapArray_bit
#print axioms pathOf_children
#print axioms nodeValue_gate
#print axioms heapArray_valid
#print axioms heapArray_forces_root
end
end PaperI.MFV
