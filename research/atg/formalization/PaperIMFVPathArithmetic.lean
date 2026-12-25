import PaperIMFVLookupFormula
import PaperIMFVMetadataPack

/-! Numeric interpretation of every actual heap path. Leading one is
retained; suffix quotient extracts the prefix, and base-eight digits
read the three literal levels of a residue block. -/
namespace PaperI.MFV
noncomputable section
set_option maxHeartbeats 1800000

def pathNumber (p : List Bool) : Nat := heapAddr p-2^p.length

theorem heapAddr_append_paths (p r : List Bool) :
    heapAddr (p++r)=heapAddr p*2^r.length+pathNumber r := by
  induction r using List.reverseRecOn with
  | nil=>simp [heapAddr,pathNumber]
  | append_singleton r b ih=>
    rw [←List.append_assoc,heapAddr_append,ih]
    have hb:=heapAddr_bounds r
    have hb':2^r.length≤heapAddr r := hb.1
    have hnum: pathNumber (r++[b])=2*pathNumber r+(if b then 1 else 0) := by
      unfold pathNumber
      rw [heapAddr_append]
      simp only [List.length_append,List.length_singleton,pow_succ]
      omega
    rw [hnum]
    simp only [List.length_append,List.length_singleton,pow_succ]
    ring

theorem pathNumber_bound (p : List Bool) : pathNumber p<2^p.length := by
  have h:=heapAddr_bounds p
  rw [pow_succ] at h
  unfold pathNumber
  omega

theorem heapAddr_quotient (p r : List Bool) :
    heapAddr (p++r)/2^r.length=heapAddr p := by
  rw [heapAddr_append_paths,Nat.mul_comm (heapAddr p),Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (pathNumber_bound r),Nat.add_zero]

theorem heapAddr_remainder (p r : List Bool) :
    heapAddr (p++r)%2^r.length=pathNumber r := by
  rw [heapAddr_append_paths,Nat.mul_comm (heapAddr p),Nat.mul_add_mod,
    Nat.mod_eq_of_lt (pathNumber_bound r)]

theorem heapAddr_take (p : List Bool) (i : Nat) (hi:i≤p.length) :
    heapAddr p/2^(p.length-i)=heapAddr (p.take i) := by
  have h:=heapAddr_quotient (p.take i) (p.drop i)
  simpa using h

theorem heapAddr_lowDigit (p : List Bool) (a b c : Bool) :
    heapAddr (p++[a,b,c])%8=2*branchNum a b+(if c then 1 else 0) := by
  rw [show (8:Nat)=2^([a,b,c]:List Bool).length by simp,heapAddr_remainder]
  cases a <;> cases b <;> cases c <;> decide

theorem heapAddr_block (p r : List Bool) (a b c : Bool) :
    heapAddr (p++[a,b,c]++r)/2^r.length%8=2*branchNum a b+(if c then 1 else 0) := by
  rw [heapAddr_quotient,heapAddr_lowDigit]

theorem heapAddr_two (p : List Bool) (a b : Bool) :
    heapAddr (p++[a,b])%4=branchNum a b := by
  rw [show (4:Nat)=2^([a,b]:List Bool).length by simp,heapAddr_remainder]
  cases a <;> cases b <;> decide

theorem pathOf_prefix_number (v i : Nat) (hv:v≠0) (hi:i≤v.log2) :
    heapAddr ((pathOf v).take i)=v/2^(v.log2-i) := by
  have hs:=pathOf_spec v hv
  have h:=heapAddr_take (pathOf v) i (by rw [hs.1];exact hi)
  rwa [hs.1,hs.2,eq_comm] at h

#print axioms heapAddr_append_paths
#print axioms pathNumber_bound
#print axioms heapAddr_quotient
#print axioms heapAddr_remainder
#print axioms heapAddr_take
#print axioms heapAddr_lowDigit
#print axioms heapAddr_block
#print axioms heapAddr_two
#print axioms pathOf_prefix_number
end
end PaperI.MFV
