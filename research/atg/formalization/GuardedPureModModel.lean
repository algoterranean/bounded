import GuardedPureModProgram
import GuardedPureGuard
import GuardedElapsedSlack

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.CanonicalStrings ATG.CoordinateResourcePrograms
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace
open ATGPaperIIIModSyntax ATGPaperIIIModTheory ATG.GuardedPureMod
noncomputable section

variable (G : GuardedSeed)

/-- The actual literal source guarded-modular axiom, in the original
    old language with explicit pure bitlength graph. -/
def guardedModGrant (a d q : Nat) : FullFormula :=
  .implies (.bounded (pureGuard cnExp a d)) (MOD q)

def AffineCapAdequate (a d C : Nat) : Prop :=
  ∀ r x : GProgram,∀ᶠ i in (U : Filter Nat),
    Guard a d (nr G r i) (nr G x i) → C*nr G r i+1≤G.cap (G.host i)

theorem actual_guardedModGrant (a d q : Nat) (hq : 0<q)
    (hcap : AffineCapAdequate G a d 24)
    (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Holds (hull G) n s (guardedModGrant a d q) := by
  intro ha
  let nr' : NR := fun j=>nr G (nName G (n j))
  let sr' : SR := fun j=>sr G (sName G (s j))
  have hn : Nrep nr'=(emb G).nImage n := by funext j; exact nName_den G (n j)
  have hs : Srep sr'=(emb G).sImage s := by funext j; exact sName_den G (s j)
  have ha' := (actual_absolute G _ _ _).mp ha
  rw [←hn,←hs,bounded_los] at ha'
  let w := pureModProgram q (nName G (n 0)) (sName G (s 0))
  let z := namedStr G w (fun h=>pureModProgram_pure q _ _ (nName_allowed G (n 0) h)
    (sName_allowed G (s 0) h))
  refine ⟨z,?_⟩
  apply (actual_absolute G _ _ _).mpr
  have hs' : Srep (push (sr G w) sr')=(emb G).sImage (push z s) := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact sName_den G (s j)
  rw [←hn,←hs',bounded_los]
  apply (ha'.and (hcap (nName G (n 0)) (nName G (n 1)))).mono
  intro i hi
  have hg := ((pureGuard_standard_exact a d _ _).mp hi.1).2.1
  have hc := hi.2 hg
  apply (matrix_semantics q hq _ _).mpr
  change ModLocal q (nr G (nName G (n 0)) i) (sr G (sName G (s 0)) i) (sr G w i)
  exact pureModProgram_correct G.m q G.cap (G.host i) (G.input i) _ _ hq (by
    change 24*getN (run G.m G.cap (G.host i) (G.input i) (nName G (n 0)))+1≤_ at hc
    simpa [Nat.add_comm] using hc)

/-- Closure for all separately fixed affine source clock overheads. -/
theorem rational_affine_cap (a d A₀ A L C : Nat)
    (hd : 0<d) (had : a≤d) (hscale : A₀*d=L*a) (hslack : A₀<A) (hL : 0<L)
    (hhost : ∀ i,G.host i=2^((i+1)^L))
    (hcap : G.cap=hostCap A L) : AffineCapAdequate G a d C := by
  intro r x
  obtain ⟨D,hD⟩ := all_host_bound G x
  apply (eventually_above (2*D+C+2)).mono
  intro i hi hg
  have hx : nr G x i≤(G.host i+2)^D := bound_getN (hD i)
  rw [hhost] at hx
  rw [hcap,hhost,hostCap_at hL]
  exact ATG.GuardedRationalScales.eventual_source_guard_affine_cap
    (C:=C) hd had hscale hslack (i+1) (by omega) _ _ hx hg

#print axioms actual_guardedModGrant
#print axioms rational_affine_cap
end
end ATG.GuardedResourcePrograms
