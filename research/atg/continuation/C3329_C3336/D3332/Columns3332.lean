import Std
namespace ATG.Columns3332

def mark (col track:Nat):Nat := 1+15*col+3*track+2

theorem marker_right (col track:Nat): mark (col+1) track=mark col track+15 := by
  simp [mark,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem marker_left (col track:Nat)(h:0<col):
    mark (col-1) track+15=mark col track := by unfold mark; omega

theorem clamp_crosses (track:Nat)(h:track<5): mark 0 track<16 ∧ mark 0 track>0 := by unfold mark; omega

theorem right_paid (col tracks:Nat)(h:col<tracks):col+1<tracks+1 := by omega

theorem marker_unique (c d i j:Nat)(hi:i<5)(hj:j<5)
    (h:mark c i=mark d j): c=d ∧ i=j := by unfold mark at h; omega

theorem adjacent_symbol_offsets (col track:Nat):
    mark col track-2=1+15*col+3*track ∧ mark col track-1=2+15*col+3*track := by
  unfold mark; omega

theorem elapsed_quadratic (t:Nat)(xs:List Nat)(h:xs.length≤t)
    (hb:∀ x∈xs,x≤1000*(t+1)):
    xs.sum+100≤1000*(t+2)*(t+2) := by
  let cost := 1000*(t+1)
  have hs:∀ ys:List Nat,(∀ x∈ys,x≤cost)→ys.sum≤ys.length*cost := by
    intro ys; induction ys with
    | nil => simp
    | cons a as ih =>
      intro hy
      have ha:=hy a (by simp)
      have hb':=ih (fun x hx=>hy x (by simp [hx]))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (as.length*cost) cost]
      exact Nat.add_le_add ha hb'
  have hh:xs.sum≤t*cost := Nat.le_trans (hs xs hb) (Nat.mul_le_mul_right _ h)
  have hc:100≤cost := by dsimp [cost]; omega
  have h1:xs.sum+100≤(t+1)*cost := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add hh hc
  have h2:(t+1)*cost≤(t+2)*(1000*(t+2)) :=
    Nat.mul_le_mul (by omega) (by dsimp [cost]; omega)
  have h3:(t+2)*(1000*(t+2))=1000*(t+2)*(t+2) := by rw [←Nat.mul_assoc,Nat.mul_comm (t+2) 1000]
  rw [←h3]
  exact Nat.le_trans h1 h2

#print axioms marker_right
#print axioms marker_left
#print axioms clamp_crosses
#print axioms right_paid
#print axioms marker_unique
#print axioms adjacent_symbol_offsets
#print axioms elapsed_quadratic
end ATG.Columns3332
