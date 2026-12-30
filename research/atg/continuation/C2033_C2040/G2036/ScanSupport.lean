import FormedReceipt
namespace ATG.G2036
open ATG.BinaryPVFormation
noncomputable section

def scanAndStep (height f : Nat→Nat) (x : Args 2) : Nat := x 0 * f (height (x 1))
def scanAnd (height f : Nat→Nat) (y : Nat) : Nat :=
 recValue (fun _ : Args 0=>1) (scanAndStep height f) (scanAndStep height f)
    (fun _ : Args 1=>1) Fin.elim0 y

theorem cap_one_exact (a : Nat) : capValue a 1=1 ↔ a=1 := by
 unfold capValue
 split <;> omega

theorem mul_one_iff (a b : Nat) : a*b=1 ↔ a=1 ∧ b=1 := by
 constructor
 · intro h
   have ha : 0<a := by cases a <;> simp_all
   have hb : 0<b := by cases b <;> simp_all
   have h1 := Nat.le_mul_of_pos_right a hb
   have h2 := Nat.le_mul_of_pos_left b ha
   omega
 · rintro ⟨rfl,rfl⟩;rfl

-- The arithmetic theorem applies uniformly to each actual paid one-bit
-- flag-scan once its local step's defining equation is established.
theorem scanAnd_one (height f : Nat→Nat) (h0 : height 0=0)
 (hs : ∀ y, y≠0 → height y=height (y/2)+1) (y : Nat) :
 scanAnd height f y=1 ↔ ∀ i<height y, f i=1 := by
 induction y using Nat.strongRecOn with
 | ind y ih =>
   by_cases hy : y=0
   · subst y
     simp [scanAnd,recValue,capValue,h0]
   · have hlt : y/2<y := by omega
     have hrec := ih (y/2) hlt
     have hstep : scanAnd height f y=capValue (scanAnd height f (y/2) * f (height (y/2))) 1 := by
       unfold scanAnd
       rw [recValue,dif_neg hy,ite_self]
       rfl
     rw [hstep,cap_one_exact, mul_one_iff, hrec, hs y hy]
     constructor
     · rintro ⟨hprev,hnew⟩ i hi
       by_cases hi' : i<height (y/2)
       · exact hprev i hi'
       · have he : i=height (y/2) := by omega
         simpa [he] using hnew
     · intro h
       exact ⟨fun i hi=>h i (by omega),h _ (by omega)⟩

#print axioms cap_one_exact
#print axioms mul_one_iff
#print axioms scanAnd_one
end
end ATG.G2036
