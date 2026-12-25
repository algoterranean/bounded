import GuardedUpperChain
import PaperIIIDeductiveLattice

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.CanonicalStrings ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace ATG.GuardedRationalScales
open Filter PaperI.NativeFormula
noncomputable section

def TrueFact (f : FullFormula) : Prop :=
  ∃ φ : Formula,f=.bounded φ ∧ ∀ n : NEnv listModel,∀ s : SEnv listModel,Eval listModel n s φ

def lowerTheory (p a d : Nat) (f : FullFormula) : Prop :=
  V0.Axiom f ∨ TrueFact f ∨ ∃ k : Nat, f=guardedNativeGrant a d (p^(k+1))

theorem guard_truth_mono {a d b e : Nat} (hd : 0<d) (hle : a*e≤b*d)
    (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (.implies (pureGuard cnExp a d) (pureGuard cnExp b e)) := by
  intro h
  obtain ⟨hx,hg,h₂,h₃⟩ := (pureGuard_standard_exact a d _ _).mp h
  exact (pureGuard_standard_exact b e _ _).mpr ⟨hx,guard_monotone hx hd hle hg,h₂,h₃⟩

theorem lower_deductive_mono (p : Nat) {a d b e : Nat}
    (hd : 0<d) (hle : a*e≤b*d) (f : FullFormula)
    (h : Provable (lowerTheory p a d) f) :
    Provable (lowerTheory p b e) f := by
  apply derives_replace _ h
  intro z hz
  rcases hz with hV|hT|⟨k,rfl⟩
  · exact .axiomOf (Or.inl hV)
  · exact .axiomOf (Or.inr (Or.inl hT))
  · let T := lowerTheory p b e
    let g := pureGuard cnExp a d
    let g' := pureGuard cnExp b e
    have hax : Derives T [] (.bounded (.implies g g')) :=
      .axiomOf (Or.inr (Or.inl ⟨_,rfl,guard_truth_mono hd hle⟩))
    have hbig : Derives T [.bounded g] (guardedNativeGrant b e (p^(k+1))) :=
      .axiomOf (Or.inr (Or.inr ⟨k,rfl⟩))
    have hleft : Derives T [.bounded g] (expand g) :=
      .boundedUnfold (.hyp (by simp))
    have himp : Derives T [.bounded g] (.implies (expand g) (expand g')) :=
      .boundedUnfold (.weakening (by simp) hax)
    have hright : Derives T [.bounded g] (.bounded g') :=
      .boundedFold (.impE himp hleft)
    exact .impI (.impE hbig hright)

/-- Strict deductive order of the literal lower half with optional true bounded
facts: actual source hull, all separately fixed prime powers, distinct
larger rational grant. Positive proper indices. -/
theorem lower_strict_prime (p : Nat) [Fact p.Prime]
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    (∀ f, Provable (lowerTheory p a d) f → Provable (lowerTheory p b e) f) ∧
    ¬Provable (lowerTheory p a d) (guardedNativeGrant b e p) ∧
    Provable (lowerTheory p b e) (guardedNativeGrant b e p) := by
  have hp := (Fact.out : p.Prime).pos
  let A₀:=3*a*e
  let A:=2*a*e+b*d
  let B:=a*e+2*b*d
  let L:=3*d*e
  obtain ⟨hA₀,hA₀A,hAB,hBL,hscale,hBR⟩:=triple_ratio_scales ha hd he hab hb
  have hL : 0<L := by omega
  have had : a≤d := by
    have hm := Nat.mul_lt_mul_of_pos_right hb hd
    by_contra! hbad
    have h := Nat.mul_le_mul_right e (Nat.le_of_lt hbad)
    have h' : d*e≤a*e := by simpa [Nat.mul_comm] using h
    have hm' : b*d<d*e := by simpa [Nat.mul_comm] using hm
    omega
  obtain ⟨_,hguard,X,hX,_,hfail⟩:=concrete_pure_rational_guarded_seed p 2 ha hd he hab hb
  let G : GuardedSeed := ⟨2,fun i=>2^((i+1)^L),hostCap A L,X,hX,false⟩
  have hcap : AffineCapAdequate G a d 24 :=
    rational_affine_cap G a d A₀ A L 24 hd had hscale hA₀A hL (fun _=>rfl) rfl
  have hmodel : Satisfies (hull G) (lowerTheory p a d) := by
    intro f hf n s
    rcases hf with hV|⟨φ,rfl,ht⟩|⟨k,rfl⟩
    · exact actual_satisfies_V0 G _ hV n s
    · exact actual_trueBounded G φ ht n s
    · intro hg
      exact (nativeOnly_iff _ (actual_satisfies_V0 G) _ (Nat.pow_pos hp) n s).mpr
        (actual_guardedModGrant G a d _ (Nat.pow_pos hp) hcap n s hg)
  have homit := actual_omit_guardedModGrant G b e B L p hp hL (fun _=>rfl) hguard
    (fun t ht=>hfail t (ht rfl))
  refine ⟨lower_deductive_mono p hd hab.le,?_,?_⟩
  · apply countermodel_nonproof _ hmodel (targetEnv G B L p) (fun _=>inputStr G)
    intro h
    apply homit
    intro hg
    exact (nativeOnly_iff _ (actual_satisfies_V0 G) p hp _ _).mp (h hg)
  · exact .axiomOf (Or.inr (Or.inr ⟨0,by simp⟩))

#print axioms lower_deductive_mono
#print axioms lower_strict_prime
end
end ATG.GuardedResourcePrograms
