import PaperIMFVNativeCode

/-! Genuine physical queue tape with erased blank prefix, contiguous
unconsumed value digits, and untouched blank suffix. Every pop and
append is a single native-cell write at the physical address. -/
namespace PaperI.MFV.NativeSolver
open PaperI.Native PaperI.NativeSATTape
open ATG.PaperII.PCMDecisionTwin
open ATG.PaperII.PCMRight (set_same)
noncomputable section
set_option maxHeartbeats 1500000

def queueTape (T k : Nat) (xs : Bits) : List Nat :=
  List.replicate k 0++xs.map digit++List.replicate (T+1-(k+xs.length)) 0

theorem queueTape_length (T k : Nat) (xs : Bits) (h:k+xs.length≤T+1) :
    (queueTape T k xs).length=T+1 := by simp [queueTape];omega

theorem queueTape_good (T k : Nat) (xs : Bits) (i : Nat) :
    (queueTape T k xs).getD i 0<3 := by
  unfold queueTape
  have H:∀ x∈List.replicate k 0++xs.map digit++List.replicate (T+1-(k+xs.length)) 0,x<3 := by
    intro x hx
    simp only [List.mem_append,List.mem_replicate,List.mem_map] at hx
    rcases hx with (h|⟨z,_,rfl⟩)|h
    · omega
    · cases z <;> decide
    · omega
  rw [List.getD_eq_getElem?_getD]
  cases he: (List.replicate k 0++List.map digit xs++List.replicate (T+1-(k+xs.length)) 0)[i]? with
  | none=>decide
  | some x=>exact H x (List.mem_of_getElem? he)

theorem queueTape_before (T k : Nat) (xs : Bits) (i : Nat) (hi:i<k) :
    (queueTape T k xs).getD i 0=0 := by
  unfold queueTape
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left,hi]

theorem queueTape_bit (T k : Nat) (xs : Bits) (i : Nat) (hi:i<xs.length) :
    (queueTape T k xs).getD (k+i) 0=digit (xs.getD i false) := by
  unfold queueTape
  have hleft:k+i<(List.replicate k 0++List.map digit xs).length := by simp;omega
  rw [PaperI.DynamicProof.append_getD_left _ _ _ hleft,
    show k+i=(List.replicate k 0).length+i by simp,PaperI.DynamicProof.append_getD_right]
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,hi,List.getElem?_eq_getElem hi]

theorem queueTape_after (T k : Nat) (xs : Bits) (i : Nat) (hi:k+xs.length ≤ i) :
    (queueTape T k xs).getD i 0=0 := by
  unfold queueTape
  have he:i=(List.replicate k 0++List.map digit xs).length+(i-(k+xs.length)) := by simp;omega
  rw [he,PaperI.DynamicProof.append_getD_right]
  simp [List.getD_eq_getElem?_getD]

theorem queueTape_pop (T k : Nat) (b : Bool) (xs : Bits) :
    (queueTape T k (b::xs)).set k 0=queueTape T (k+1) xs := by
  unfold queueTape
  simp only [List.map_cons,List.length_cons]
  rw [List.append_assoc,List.set_append_right _ _ (by simp)]
  simp only [List.length_replicate,Nat.sub_self,List.set_cons_zero]
  rw [show List.replicate (k+1) 0=List.replicate k 0++[0] by simp [List.replicate_succ'],List.append_assoc]
  simp [Nat.add_assoc,Nat.add_comm];omega

theorem queueTape_append (T k : Nat) (xs : Bits) (b : Bool) (h:k+xs.length≤T) :
    (queueTape T k xs).set (k+xs.length) (digit b)=queueTape T k (xs++[b]) := by
  unfold queueTape
  have he:k+xs.length=(List.replicate k 0++List.map digit xs).length := by simp
  rw [he,List.set_append_right _ _ (by omega),Nat.sub_self]
  have hlen:T+1-(k+xs.length)=1+(T-(k+xs.length)) := by omega
  rw [←he,hlen,show 1+(T-(k+xs.length))=(T-(k+xs.length))+1 by omega,List.replicate_succ,List.set_cons_zero]
  simp only [List.map_append,List.map_cons,List.map_nil,List.length_append,List.length_singleton]
  have hlen':T+1-(k+(xs.length+1))=T-(k+xs.length) := by omega
  rw [hlen']
  simp [List.append_assoc]

#print axioms queueTape_length
#print axioms queueTape_good
#print axioms queueTape_before
#print axioms queueTape_bit
#print axioms queueTape_after
#print axioms queueTape_pop
#print axioms queueTape_append
end
end PaperI.MFV.NativeSolver
