import PaperIPMMSeparationBound

/-! Exact uniform probability measure on the genuine full-graph /
restriction incidence relation. The final inequality is the finite
encoding-decoding counting step, parameterized by the actual as-yet
unproved combinatorial decoder bound. No switching assertion is assumed
or inserted as an axiom. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {N k l : Nat}


def restrictionFromPair (x : Graph N k × Choice N l) : Restriction N k l := restrictGraph x.1 x.2

theorem restrictionPair_surj : Function.Surjective (@restrictionFromPair N k l) := by
  intro R
  let P : FreeGraph R := fun j=>Fintype.equivOfCardEq (by rw [free_card,free_card])
  let G : Graph N k:=fill R P
  let S : Choice N l:=fromRestriction G ⟨R,fill_fixed R P⟩
  exact ⟨(G,S),restriction_ext _ _ G (restrictGraph_compatible G S) (fill_fixed R P) (funext (live_recover G ⟨R,fill_fixed R P⟩))⟩

instance : Fintype (Restriction N k l) := Fintype.ofSurjective _ restrictionPair_surj

def incidenceEquiv : (Σ G : Graph N k,CompatibleRestrictions G l) ≃ (Σ R : Restriction N k l,Completion R) where
  toFun x:=⟨x.2.val,⟨x.1,x.2.property⟩⟩
  invFun x:=⟨x.2.val,⟨x.1,x.2.property⟩⟩
  left_inv x:=rfl
  right_inv x:=rfl

theorem incidence_count : Fintype.card (Restriction N k l)*l.factorial^k=N.factorial^k*N.choose l := by
  have h:=Fintype.card_congr (@incidenceEquiv N k l)
  rw [Fintype.card_sigma,Fintype.card_sigma] at h
  simp only [completion_count,compatible_restriction_count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  simpa [graph_count,Fintype.card_perm] using h.symm

variable (bad : Restriction N k l→Prop) (encoded : Graph N k→Restriction N k l→Prop)

def BadR := {R : Restriction N k l // bad R}
def EncOverR (R : BadR bad) := {G : Graph N k // encoded G R.val}
def EncOverG (G : Graph N k) := {R : Restriction N k l // bad R ∧ encoded G R}
instance : Fintype (BadR bad) := by unfold BadR;infer_instance
instance (R : BadR bad) : Fintype (EncOverR bad encoded R) := by unfold EncOverR;infer_instance
instance (G : Graph N k) : Fintype (EncOverG bad encoded G) := by unfold EncOverG;infer_instance

def encodingEquiv : (Σ R : BadR bad,EncOverR bad encoded R) ≃ (Σ G : Graph N k,EncOverG bad encoded G) where
  toFun x:=⟨x.2.val,⟨x.1.val,x.1.property,x.2.property⟩⟩
  invFun x:=⟨⟨x.2.val,x.2.property.1⟩,⟨x.1,x.2.property.2⟩⟩
  left_inv x:=rfl
  right_inv x:=rfl

theorem encoding_double_count (B D : Nat)
    (hlo : ∀ R : BadR bad,l.factorial^k≤B*Fintype.card (EncOverR bad encoded R))
    (hhi : ∀ G : Graph N k,Fintype.card (EncOverG bad encoded G)≤D) :
    Fintype.card (BadR bad)*N.choose l≤Fintype.card (Restriction N k l)*B*D := by
  have he:=Fintype.card_congr (encodingEquiv bad encoded)
  rw [Fintype.card_sigma,Fintype.card_sigma] at he
  have h1 := Finset.sum_le_sum (fun R (_ : R∈Finset.univ)=>hlo R)
  have h2 := Finset.sum_le_sum (fun G (_ : G∈Finset.univ)=>hhi G)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at h1 h2
  rw [he] at h1
  have h3 := h1.trans (Nat.mul_le_mul_left B h2)
  have h4 := Nat.mul_le_mul_right (Fintype.card (Restriction N k l)) h3
  rw [graph_count] at h4
  change Fintype.card (BadR bad)*l.factorial^k*Fintype.card (Restriction N k l)≤B*(N.factorial^k*D)*Fintype.card (Restriction N k l) at h4
  have hi : Fintype.card (Restriction N k l)*l.factorial^k=N.factorial^k*N.choose l := incidence_count
  have h5 : (Fintype.card (BadR bad)*N.choose l)*N.factorial^k≤
      (Fintype.card (Restriction N k l)*B*D)*N.factorial^k := by
    calc
      _ = Fintype.card (BadR bad)*(Fintype.card (Restriction N k l)*l.factorial^k) := by rw [hi];ring
      _ ≤ (B*(N.factorial^k*D))*Fintype.card (Restriction N k l) := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h4
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h5 (Nat.pow_pos (Nat.factorial_pos _))

#print axioms restrictionPair_surj
#print axioms incidence_count
#print axioms encoding_double_count
end
end PaperI.PMM
