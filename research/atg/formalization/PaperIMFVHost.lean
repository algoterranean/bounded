import PaperIMFVResidueTree
import PaperIMFVHeapWord

/-! Actual disjoint host slots, including constant-one and zero padding.
The evaluation array exposes each prefix residue in a physical heap node. -/
namespace PaperI.MFV
open PaperI.Native PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 1800000

def hostTree {k : Nat} (s : Nat→Perfect k) : (g : Nat)→Nat→Perfect (k+g)
  | 0,i=>s i
  | g+1,i=>.gate false (hostTree s g i) (hostTree s g (i+2^g))

theorem heapAddr_cons (b : Bool) (p : List Bool) :
    heapAddr (b::p)=heapAddr p+(if b then 2 else 1)*2^p.length := by
  induction p using List.reverseRecOn with
  | nil=>cases b <;> decide
  | append_singleton p c ih=>
    rw [show b::(p++[c])=(b::p)++[c] from rfl,heapAddr_append,heapAddr_append,ih]
    simp only [List.length_append,List.length_singleton,pow_succ]
    ring

theorem hostTree_descend {k : Nat} (s : Nat→Perfect k) (g i : Nat) (p : List Bool) (hp:p.length=g) :
    descend (hostTree s g i) p=some ⟨k,s (i+heapAddr p-2^g)⟩ := by
  induction p generalizing g i with
  | nil=>
    simp at hp
    subst g
    simp [hostTree,descend,heapAddr]
  | cons b p ih=>
    have he:g=p.length+1 := by simp at hp;omega
    rw [he,heapAddr_cons]
    cases b
    · change descend (hostTree s p.length i) p=some ⟨k,s (i+(heapAddr p+1*2^p.length)-2^(p.length+1))⟩
      rw [ih p.length i rfl]
      apply congrArg (fun v : Nat=>some (⟨k,s v⟩ : Sigma Perfect))
      rw [pow_succ,Nat.one_mul]
      have hb:=heapAddr_bounds p
      omega
    · change descend (hostTree s p.length (i+2^p.length)) p=some ⟨k,s (i+(heapAddr p+2*2^p.length)-2^(p.length+1))⟩
      rw [ih p.length (i+2^p.length) rfl]
      apply congrArg (fun v : Nat=>some (⟨k,s v⟩ : Sigma Perfect))
      rw [pow_succ]
      have hb:=heapAddr_bounds p
      omega

def residueSlots (q : Nat) (X : Bits) (t h : Nat) (i : Nat) : Perfect (3*h) :=
  if i<(t+1)*q then residueTree q X (i/q) h 0 (i%q)
  else uniform (3*h) (decide (i=(t+1)*q))

def mfvHost (q : Nat) (X : Bits) (t h g : Nat) : Perfect (3*h+g) :=
  hostTree (residueSlots q X t h) g 0

theorem residue_slot_address (q : Nat) (X : Bits) (t h g j k : Nat)
    (hq:0<q) (hj:j≤t) (hk:k<q) (hg:(t+1)*q<2^g) :
    ∃ p : List Bool,p.length=g ∧ heapAddr p=2^g+j*q+k ∧
      descend (mfvHost q X t h g) p=some ⟨3*h,residueTree q X j h 0 k⟩ := by
  have hs:j*q+k<(t+1)*q := by
    calc
      j*q+k<j*q+q := by omega
      _=(j+1)*q := by ring
      _≤(t+1)*q := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨p,hp,ha⟩:=heapAddr_exhaust g (2^g+j*q+k) (by omega) (by rw [pow_succ];omega)
  refine ⟨p,hp,ha,?_⟩
  unfold mfvHost
  rw [hostTree_descend _ _ _ _ hp,ha]
  have he:0+(2^g+j*q+k)-2^g=j*q+k := by omega
  rw [he]
  unfold residueSlots
  rw [if_pos hs]
  rw [Nat.mul_comm j q,Nat.mul_add_div hq,Nat.div_eq_of_lt hk,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]

theorem host_residue_extraction (q : Nat) (hq:q=2∨q=3) (X : Bits) (t h g : Nat)
    (hg:(t+1)*q<2^g) (Y : Bits)
    (hY:HeapEval (2^(3*h+g)) (heapWord (mfvHost q X t h g)) Y)
    (j k : Nat) (hj:j≤t) (hk:k<q) :
    bitAt Y (2^g+j*q+k)↔intervalSum X j h 0%q=k := by
  obtain ⟨p,hp,ha,hd⟩:=residue_slot_address q X t h g j k (by omega) hj hk hg
  have he:=supplied_heap_node (mfvHost q X t h g) Y hY (residueTree q X j h 0 k) p (by omega) hd
  rw [ha] at he
  exact he.trans (residueTree_value q hq X j h 0 k hk)

theorem host_leaf_count (h g : Nat) :
    2^(3*h+g)=2^g*(2^h)^3 := by
  rw [pow_add,show 3*h=h*3 by omega,pow_mul,Nat.mul_comm]

#print axioms heapAddr_cons
#print axioms hostTree_descend
#print axioms residue_slot_address
#print axioms host_residue_extraction
#print axioms host_leaf_count
end
end PaperI.MFV
