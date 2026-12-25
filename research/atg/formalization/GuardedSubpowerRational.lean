import GuardedSubpowerScope
import GuardedPureGuard
import PaperIIIGenericScanGrant

/-! Paper I Rev941's proper rational fixed-machine trace grants are
included in the full subpower source, via exact natural bitlength bounds. -/
namespace ATG.GuardedSubpowerDiagonal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardStrings
open PaperI.Native PaperI.NativeFormula PaperI.AdviceTheory PaperI.AdviceGrant
open ATGPaperIIITrace ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIIGenericScanGrant
open ATG.GuardedResourcePrograms
noncomputable section
set_option maxHeartbeats 500000

theorem rational_guard_eventual_power (a d : Nat) (had : a<d) (k : Nat) :
    ∃ u₀, ∀ u ≥ u₀, ∀ (r : Nat), Guard a d r u → r ^ k ≤ u := by
  by_cases hk:k=0
  · subst k;exact ⟨1,fun u hu r _=>by simpa using hu⟩
  let M:=(2*k)^d
  refine ⟨2^(M+1),fun u hu r hg=>?_⟩
  have hc : M+2≤bitlen u := bitlen_ge_of_pow_le hu
  have hup : 0<u := (by positivity : 0<2^(M+1)).trans_le hu
  by_cases hr:r=0
  · simp [hr,zero_pow hk]
  let b:=bitlen r
  let c:=bitlen u
  have hb : b^d≤c^a := hg.2
  have hcpos : 0<c := by dsimp [c];omega
  have hscale : 2*k*b≤c := by
    by_contra! h
    have hpow : c^d≤M*c^a := by
      calc
        _≤(2*k*b)^d := Nat.pow_le_pow_left h.le _
        _=M*b^d := by dsimp [M];rw [mul_pow]
        _≤M*c^a := Nat.mul_le_mul_left _ hb
    have heq : c^d=c^(d-a)*c^a := by rw [←pow_add];congr 1;omega
    rw [heq] at hpow
    have hcancel := Nat.le_of_mul_le_mul_right hpow (Nat.pow_pos hcpos)
    have hca : c≤c^(d-a) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hcpos (show 1≤d-a by omega)
    have hh : c≤M := hca.trans hcancel
    dsimp [c] at hh
    omega
  have hsc : 2*(k*b)≤c := by simpa only [Nat.mul_assoc] using hscale
  have hkexp : k*b+1≤c := by dsimp [c] at *;omega
  have hrr : r^k≤2^(k*b) := by
    calc
      _≤(2^b)^k := Nat.pow_le_pow_left (bitlen_bracket (Nat.pos_of_ne_zero hr)).1.le _
      _=2^(k*b) := by rw [←pow_mul,Nat.mul_comm]
  have hs : 2^(k*b+1)≤2*u := (Nat.pow_le_pow_right (by decide) hkexp).trans (bitlen_bracket hup).2
  rw [pow_succ] at hs
  exact hrr.trans (by omega)

def rationalEnvelope (a d u : Nat) : Nat := by
  classical exact Nat.findGreatest (fun r=>Guard a d r u) u

theorem rationalEnvelope_bounds (a d r u : Nat) (hg : Guard a d r u) :
    r≤rationalEnvelope a d u := by
  classical
  unfold rationalEnvelope
  exact Nat.le_findGreatest hg.1 hg

theorem rationalEnvelope_subpower (a d : Nat) (had : a<d) :
    StandardSubpower (rationalEnvelope a d) := by
  intro k
  obtain ⟨a₀,ha⟩:=rational_guard_eventual_power a d had k
  refine ⟨a₀,fun u hu=>ha u hu _ ?_⟩
  classical
  unfold rationalEnvelope
  have hz : Guard a d 0 u := by
    refine ⟨Nat.zero_le _,?_⟩
    have hd : d≠0 := by omega
    simp [bitlen,zero_pow hd]
  exact Nat.findGreatest_spec (P := fun r=>Guard a d r u) (Nat.zero_le u) hz

theorem rational_guard_in_full_source (a d : Nat) (had : a<d) :
    subpowerGuards (pureGuard cnExp a d) := by
  obtain ⟨k,hk⟩:=ATG.TwoSorted.ChoiceHull.formula_has_scope (pureGuard cnExp a d)
  refine guard_of_request_bound _ (k+2) 1 (by omega) (by omega)
    (ATG.TwoSorted.ChoiceHull.formula_scope_mono _ (by omega) (by omega) hk)
    (rationalEnvelope a d) (rationalEnvelope_subpower a d had) ?_
  intro n s hg
  exact rationalEnvelope_bounds a d (n 0) (n 1) ((pureGuard_standard_exact a d n s).mp hg).2.1

theorem full_source_contains_rational_grant (p a d : Nat) (had : a<d) (E : Bits) (C : Code)
    (hp : parseMarked .search E=some C) :
    theory p subpowerGuards (literalGrant a d E C) := by
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pureGuard cnExp a d,E,C,rational_guard_in_full_source a d had,hp,rfl⟩)))

#print axioms rational_guard_eventual_power
#print axioms rationalEnvelope_bounds
#print axioms rationalEnvelope_subpower
#print axioms rational_guard_in_full_source
#print axioms full_source_contains_rational_grant
end
end ATG.GuardedSubpowerDiagonal
