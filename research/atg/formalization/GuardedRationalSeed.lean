import GuardedPortfolioSeed
import GuardedSourceSlack

namespace ATG.GuardedResourcePrograms
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.CoordinateResourcePrograms ATGPaperIIIModSyntax ATGPaperIIIModTheory
open ATGPaperIIITrace ATG.GuardedRationalScales
noncomputable section

def hostCap (A L n : Nat) : Nat := by
  classical
  exact if h : ∃ t : Nat,n=2^(t^L) then 2^((Nat.find h)^A) else 0

theorem hostCap_at {A L t : Nat} (hL : 0<L) :
    hostCap A L (2^(t^L))=2^(t^A) := by
  classical
  unfold hostCap
  have he : ∃ s : Nat,2^(t^L)=2^(s^L) := ⟨t,rfl⟩
  rw [dif_pos he]
  have hs := Nat.find_spec he
  have hh := Nat.pow_right_injective (by decide : 2≤2) hs
  have hf : Nat.find he=t := ((Nat.pow_left_inj hL.ne').1 hh).symm
  rw [hf]

/-- The same cap works for every fixed polynomial-degree source host; the
threshold may depend on that degree. All actual legal source native prefix
operations fit this cap eventually, and larger target guards admit the
full hard Boolean input at the same host. -/
theorem concrete_rational_guarded_seed (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    let A := 2*a*e+b*d
    let B := a*e+2*b*d
    let L := 3*d*e
    let H := hostCap A L
    (∀ D,∀ᶠ i in (U : Filter Nat),∀ r x,
      x≤(2^((i+1)^L)+2)^D → Guard a d r x → r≤H (2^((i+1)^L))) ∧
    (∀ᶠ i in (U : Filter Nat),Guard b e (2^((i+1)^B)+q) (2^((i+1)^L))) ∧
    ∃ X : Nat→List Bool,
      (∀ i,(X i).length≤2^((i+1)^L)+2) ∧
      (∀ᶠ i in (U : Filter Nat),(X i).length=2^((i+1)^B)+q) ∧
      ∀ g : GProgram,∀ᶠ i in (U : Filter Nat),
        ¬ ModLocal q (2^((i+1)^B)+q) (trim (X i))
          (getS (run p H (2^((i+1)^L)) (X i) g)) := by
  dsimp only
  let A₀:=3*a*e
  let A:=2*a*e+b*d
  let B:=a*e+2*b*d
  let L:=3*d*e
  obtain ⟨hA₀,hA₀A,hAB,hBL,hscale,hBR⟩ := triple_ratio_scales ha hd he hab hb
  have hA : 1≤A := by dsimp [A,A₀] at *; omega
  have hLL : 0<L := by dsimp [L,B] at *; omega
  have had : a≤d := by
    have hh := Nat.mul_lt_mul_of_pos_right hb hd
    by_contra! hbad
    have hmul := Nat.mul_le_mul_right e (Nat.le_of_lt hbad)
    have hmul' : d*e≤a*e := by simpa [Nat.mul_comm] using hmul
    have hh' : b*d<d*e := by simpa [Nat.mul_comm] using hh
    omega
  refine ⟨?_,?_,?_⟩
  · intro D
    apply (eventually_above (2*D+1)).mono
    intro i hi r x hx hg
    rw [hostCap_at hLL]
    exact eventual_source_guard_cap hd had hscale hA₀A (i+1) (by omega) r x hx hg
  · apply (eventually_above (max (max 2 (q+1)) (2^e))).mono
    intro i hi
    exact target_guard (b:=b) (e:=e) (B:=B) (L:=L) (t:=i+1) (q:=q)
      (by omega) hBL hBR (by omega) (by omega) (by omega)
  · exact guarded_common_seed p q hpq 1 A B L hA hAB hBL (hostCap A L)
      (fun t ht=>by rw [hostCap_at hLL,one_mul])

#print axioms hostCap_at
#print axioms concrete_rational_guarded_seed
end
end ATG.GuardedResourcePrograms
