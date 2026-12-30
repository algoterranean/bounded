import Std
namespace ROOT2247
theorem xor_involution (b e : Bool) : ((b ^^ e) ^^ e) = b := by
 cases b <;> cases e <;> decide
theorem align_orientation (b c : Bool) : (b ^^ (b ^^ c)) = c := by
 cases b <;> cases c <;> decide
theorem paired_index {k : Nat} (orientation desired : Fin k → Bool) :
 (fun i => orientation i ^^ (orientation i ^^ desired i)) = desired := by
 funext i
 exact align_orientation (orientation i) (desired i)
theorem pad_identity {I V : Type} (p q : I → V) (π : I → I)
 (h : ∀ i,q (π i)=p i) (i : I) : q (π i)=p i := h i
theorem actual_response {I V R P : Type} (p q : I → V) (π : I → I)
 (accept : R → V → P → Prop) (h : ∀ i,q (π i)=p i)
 (r : R) (i : I) (w : P) (hw : accept r (p i) w) :
 accept r (q (π i)) w := by rw [h]; exact hw
theorem actual_separator {B S : Type} (extract : B → S) (transport : S → B → B)
 (legal : B → Prop) (h : ∀ s b, legal b → legal (transport s b) ∧ extract (transport s b)=s)
 (b : B) (s : S) (hb : legal b) :
 ∃ b',legal b' ∧ extract b'=s := ⟨transport s b,h s b hb⟩
theorem equal_fiber_mass (good hits n : Nat) (h : good=hits) :
 good*n=hits*n := by rw [h]
theorem depth_error (ep ev d eta beta gamma : Nat)
 (hp : ep ≤ d*(eta+beta+gamma)) (hv : ev ≤ ep+eta+beta+gamma) :
 ev ≤ (d+1)*(eta+beta+gamma) := by
 rw [Nat.add_mul]
 simp
 omega
#print axioms xor_involution
#print axioms align_orientation
#print axioms paired_index
#print axioms pad_identity
#print axioms actual_response
#print axioms actual_separator
#print axioms equal_fiber_mass
#print axioms depth_error
end ROOT2247
