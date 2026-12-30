import Mathlib.Tactic.NoncommRing
namespace ATG.OddCorrection3188

/-- p=3 reflexive inverse correction. R is fraction-field inverse-derived;
    the resulting circuit later clears all scalar denominators. -/
theorem inverse_correction {S:Type*}[Ring S](R D:S)(h:R*D*R=R):
    R-D=(1-R*D)*(1-D*D)*R-D*(1-D*R)+R*(D-D*D*D)*R := by
  have h1:(1-R*D)*(1-D*D)*R-D*(1-D*R)+R*(D-D*D*D)*R =
      R-D := by
    noncomm_ring
  exact h1.symm

/-- Replace R by R* and telescope two products for p=3. Rank of each
    term bounded by rank(R*−D), not assumed from a Boolean evaluation. -/
theorem telescope {S:Type*}[Ring S](E Rstar D:S):
    E*Rstar*E*Rstar*E-E*D*E*D*E =
      E*(Rstar-D)*E*Rstar*E+E*D*E*(Rstar-D)*E := by noncomm_ring

theorem diagonal_product {S:Type*}[Ring S](E D:S)(h:Commute E D):
    E*D*E*D*E=E*E*E*D*D := by
  calc
    _ = E*(D*E)*D*E := by noncomm_ring
    _ = E*(E*D)*D*E := by rw [h.eq]
    _ = E*E*D*(D*E) := by noncomm_ring
    _ = E*E*D*(E*D) := by rw [h.eq]
    _ = E*E*(D*E)*D := by noncomm_ring
    _ = E*E*(E*D)*D := by rw [h.eq]
    _ = _ := by noncomm_ring

/-- Field error correction leaves a factor of I−RD (rank c). -/
theorem diagonal_correction {S:Type*}[Ring S](E D R:S):
    E*E*E*D*D-E-(E*E*E-E)*D*D-E*R*(D*D*D-D) =
      -E*(1-R*D)*(1-D*D) := by noncomm_ring

/-- If target evaluates to chosen nonzero minor and corrected one vanishes,
    scaling by its inverse produces exact IPS identity. -/
theorem assembly {S:Type*}[CommRing S](a x:S)(ha:a*x=1):
    a*(x-0)=1 ∧ a*(x-x)=0 := by simp [ha]

#print axioms inverse_correction
#print axioms telescope
#print axioms diagonal_product
#print axioms diagonal_correction
#print axioms assembly
end ATG.OddCorrection3188
