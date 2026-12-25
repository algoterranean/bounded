import GuardedAmbientModel
import PaperIIICNExponentStd

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.NonstandardStrings ATG.CanonicalStrings ATG.BoundedSelectorEval
open ATG.CoordinateResourcePrograms ATGPaperIIITrace ATGPaperIIIPureBitLength
open ATGPaperIIICNExponent ATGPaperIIICNExponentStd ATGPaperIIIV0Arith
open PaperI.NativeFormula
noncomputable section

theorem bracket_standard_exact (y h : Nat) (s : SEnv listModel) :
    Bracket listModel cnExp s y h ↔ h=bitlen y := by
  change (∃ v : Nat,v≤y+y+1 ∧ Rel listModel cnExp s h v ∧ (y≤v ∧ y≠v) ∧
    (h=0 ∨ ∃ k≤h,∃ u≤y,k+1=h ∧ Rel listModel cnExp s k u)) ↔ _
  simp only [cnExp_standard_exact]
  constructor
  · rintro ⟨v,hv,hve,hy,hrest⟩
    subst v
    have hup := bitlen_le_of_lt_pow (show y<2^h by omega)
    have hlo : h≤bitlen y := by
      rcases hrest with hh|⟨k,hk,u,hu,he,hpow⟩
      · omega
      · have hlow := bitlen_ge_of_pow_le (show 2^k≤y by omega)
        omega
    omega
  · rintro rfl
    by_cases hy : y=0
    · subst y
      exact ⟨1,by decide,rfl,by decide,Or.inl rfl⟩
    · have hpos : 0<y := Nat.pos_of_ne_zero hy
      have hbr := bitlen_bracket hpos
      have hh : 0<bitlen y := bitlen_positive hpos
      have hstep : bitlen y-1+1=bitlen y := by omega
      have hv : 2^(bitlen y)≤y+y+1 := by have := hbr.2; omega
      have hp : 2^(bitlen y-1)≤y := by
        have hpow := hbr.2
        nth_rw 1 [←hstep] at hpow
        rw [pow_succ] at hpow
        omega
      exact ⟨2^(bitlen y),hv,rfl,by omega,Or.inr ⟨bitlen y-1,by omega,2^(bitlen y-1),hp,hstep,rfl⟩⟩

theorem pureGuard_standard_exact (p d : Nat) (n : Nat→Nat) (s : SEnv listModel) :
    Eval listModel n s (pureGuard cnExp p d) ↔
      0<n 1 ∧ Guard p d (n 0) (n 1) ∧ n 2=bitlen (n 0) ∧ n 3=bitlen (n 1) := by
  change (n 0≤n 1 ∧ (0≤n 1 ∧ 0≠n 1) ∧
    (show Nat from evalTerm listModel n s (ATGPaperIIIBitGuard.powTerm (.var 2) d))≤
      (show Nat from evalTerm listModel n s (ATGPaperIIIBitGuard.powTerm (.var 3) p)) ∧
    Eval listModel n s (pureAt cnExp 0 2) ∧ Eval listModel n s (pureAt cnExp 1 3)) ↔ _
  rw [ATGPaperIIIBitGuard.powTerm_eval,ATGPaperIIIBitGuard.powTerm_eval,
    pureAt_eval,pureAt_eval,bracket_standard_exact,bracket_standard_exact]
  change (n 0≤n 1 ∧ (0≤n 1 ∧ 0≠n 1) ∧ n 2^d≤n 3^p ∧
    n 2=bitlen (n 0) ∧ n 3=bitlen (n 1)) ↔ _
  constructor
  · rintro ⟨hr,hx,hpow,h₂,h₃⟩
    exact ⟨by omega,⟨hr,by rwa [h₂,h₃] at hpow⟩,h₂,h₃⟩
  · rintro ⟨hx,⟨hr,hpow⟩,h₂,h₃⟩
    exact ⟨hr,⟨by omega,by omega⟩,by rwa [h₂,h₃],h₂,h₃⟩

def bitlenTerm (y : GProgram) : GProgram :=
  .select (.add (.var 0) .one) (pureAt cnExp 1 0) (.consN y .nilN) .nilS

theorem bitlenTerm_pure (y : GProgram) (hy : Pure y) : Pure (bitlenTerm y) := ⟨⟨hy,trivial⟩,trivial⟩

theorem bitlenTerm_run (m : Nat) (H : Nat→Nat) (n : Nat) (X : List Bool) (y : GProgram) :
    getN (run m H n X (bitlenTerm y))=bitlen (getN (run m H n X y)) := by
  let v := getN (run m H n X y)
  let N : Nat→Nat := fun j=>([v] : List Nat).getD j 0
  let s : Nat→List Bool := fun _=>[]
  change select (.add (.var 0) .one) (pureAt cnExp 1 0) N s = bitlen v
  have hExists : Eval raw N s (.someLE (.add (.var 0) .one) (pureAt cnExp 1 0)) := by
    change ∃ u,u≤v+1 ∧ Eval listModel (push u N) s (pureAt cnExp 1 0)
    refine ⟨bitlen v,?_,?_⟩
    · unfold bitlen
      split <;> have := Nat.log2_le_self v <;> omega
    · rw [pureAt_eval,bracket_standard_exact]
      rfl
  have hc := select_correct _ _ _ _ hExists
  change Eval listModel (push (select (.add (.var 0) .one) (pureAt cnExp 1 0) N s) N) s _ at hc
  rw [pureAt_eval,bracket_standard_exact] at hc
  exact hc

theorem targetTerm_pure (B L q : Nat) : Pure (targetTerm B L q) := by
  exact ⟨⟨trivial,trivial⟩,trivial⟩

end
end ATG.GuardedResourcePrograms
