-- Reconstructed component source; not replayed after reset.
import Std
set_option autoImplicit false
namespace R1253
def tritWeight (t : Nat) : Nat := if t=0 then 0 else 1
def rowWeight (cells : List Nat) : Nat := 7 + (cells.map tritWeight).sum
theorem row_update (old other new : Nat) :
    (7+other+old)+new = (7+other+new)+old := by omega
theorem feedback_correction (p base target : Nat) (hp : 0<p) (ht : target<p) :
    ∃ r, r<p ∧ (base+r)%p=target := by
  let a := base%p
  have ha : a<p := Nat.mod_lt _ hp
  by_cases h : a≤target
  · refine ⟨target-a,by omega,?_⟩
    rw [Nat.add_mod]
    have hr : (target-a)%p=target-a := Nat.mod_eq_of_lt (by omega)
    rw [hr]
    have hh : base%p+(target-a)=target := by omega
    rw [hh,Nat.mod_eq_of_lt ht]
  · refine ⟨p+target-a,by omega,?_⟩
    rw [Nat.add_mod]
    have hr : (p+target-a)%p=p+target-a := Nat.mod_eq_of_lt (by omega)
    rw [hr]
    have hh : base%p+(p+target-a)=p+target := by omega
    rw [hh,Nat.add_mod]
    simp [Nat.mod_eq_of_lt ht]
theorem correction_rows (p base target : Nat) (hp : 0<p) (ht : target<p) :
    ∃ r, r≤p-1 ∧ r+1≤p ∧ (base+r)%p=target := by
  obtain ⟨r,hr,he⟩ := feedback_correction p base target hp ht
  exact ⟨r,by omega,by omega,he⟩
theorem packed_exceeds_write_budget (tau : Nat) :
    5*(tau+1) < 15*(tau+1)*(tau+1) := by
  have h : tau+1 ≤ (tau+1)*(tau+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_assoc]
  omega
theorem old_clock_exceeds_write_budget (degree tau : Nat) (hd : 4≤degree) :
    5*(tau+1) < (degree+1)*(tau+1)+1 := by
  have h : 5*(tau+1) ≤ (degree+1)*(tau+1) :=
    Nat.mul_le_mul_right (tau+1) (by omega)
  omega
end R1253
