import Std
namespace ATG.Tower3243

def tower : Nat→Nat→Nat
  | 0,n => n
  | h+1,n => 2^tower h n

theorem tower_mono (h:Nat){x y:Nat}(hle:x≤y) :
    tower h x≤tower h y := by
  induction h with
  | zero => exact hle
  | succ h ih =>
    simp only [tower]
    exact Nat.pow_le_pow_right (by decide) ih

theorem tower_next (h n:Nat) : tower h (2^n)=tower (h+1) n := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [tower,ih]

theorem tower_paid (h L g r:Nat) (hg:g≤2^L) (hr:r≤tower (h+1) g) :
    r≤2^(tower (h+1) L) := by
  have h1 : tower h g≤tower (h+1) L := by
    rw [←tower_next]
    exact tower_mono h hg
  exact Nat.le_trans hr (Nat.pow_le_pow_right (by decide) h1)

#print axioms tower_mono
#print axioms tower_next
#print axioms tower_paid
end ATG.Tower3243
