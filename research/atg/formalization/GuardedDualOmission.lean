import GuardedDualSourceModel
import GuardedClosedAntichain
import TV0ClosedSemanticInterval
import PaperIIICNClosedGuard

/-! Exact one-model joint-omission bridge for Paper III Rev941.
The premisses require actual simultaneous eventual failure of every
program in the one dual grammar, for each of two named input blocks.
They are NOT implied by separate countermodels. -/
namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.CanonicalStrings ATG.CoordinateResourcePrograms
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace
open ATGPaperIIIModTheory ATGPaperIIIModSyntax ATGPaperIIINativeOnly ATGPaperIIICNClosedGuard ATGPaperIIICNBareNative
open PaperI.NativeFormula
open ATG.GuardedResourcePrograms (pureGuard_standard_exact guardedNativeGrant twoPrimeCut rate universalClose universalClose_elim closedSeed_satisfies closedTwoPrime)
noncomputable section

variable (G : DualSeed)

/-- Metadata is itself named by the same recursive grammar, so the
witness omission cannot hide an unnamed size or external coordinate. -/
def targetNames (r h : DProgram) : Nat→DProgram
  | 0=>r
  | 1=>h
  | _=>.zero

def targetEnv (r h : DProgram) : NEnv (hull G) :=
  fun j=>namedNum G (targetNames r h j) trivial

/-- The actual two-number pure guard is true at the named target
environment whenever its standard coordinate guards hold U-large.
Bit-length witnesses are bounded-number witnesses, not strings. -/
theorem target_guard_holds (a d : Nat) (r h x : DProgram)
    (hg : ∀ᶠ i in (U : Filter Nat), 0<nr G h i ∧ Guard a d (nr G r i) (nr G h i)) :
    Eval (hull G) (targetEnv G r h) (fun _=>namedStr G x trivial) (closedPureGuard a d) := by
  apply (actual_absolute G _ _ _).mpr
  let nr' : NR := fun j=>nr G (targetNames r h j)
  let sr' : SR := fun _ i=>sr G x i
  have hn : Nrep nr'=(emb G).nImage (targetEnv G r h) := rfl
  have hs : Srep sr'=(emb G).sImage (fun _=>namedStr G x trivial) := rfl
  rw [←hn,←hs,bounded_los]
  apply hg.mono
  intro i hi
  apply (closedPureGuard_eval listModel (natAt nr' i) (strAt sr' i) a d).mpr
  have hbr (v : Nat) : bitlen v≤v+1 := by
    unfold bitlen
    split <;> have hh:=Nat.log2_le_self v <;> omega
  refine ⟨bitlen (nr G r i),hbr _,bitlen (nr G h i),hbr _,?_⟩
  apply (pureGuard_standard_exact a d _ _).mpr
  exact ⟨hi.1,hi.2,rfl,rfl⟩

theorem actual_target_no_MOD (m : Nat) (hm : 0<m) (r h x : DProgram)
    (hfail : ∀ w : DProgram,∀ᶠ i in (U : Filter Nat),
      ¬ModLocal m (nr G r i) (sr G x i) (sr G w i)) :
    ¬Holds (hull G) (targetEnv G r h) (fun _=>namedStr G x trivial) (MOD m) := by
  intro hz
  obtain ⟨Z,hZ⟩ := hz
  let w := sName G Z
  let nr' : NR := fun j=>nr G (targetNames r h j)
  let sr' : SR := fun _ i=>sr G x i
  have hn : Nrep nr'=(emb G).nImage (targetEnv G r h) := rfl
  have hs : Srep (push (sr G w) sr')=(emb G).sImage (push Z (fun _=>namedStr G x trivial)) := by
    funext j
    cases j with
    | zero=>exact sName_den G Z
    | succ j=>rfl
  have hZ' := (actual_absolute G _ _ _).mp hZ
  rw [←hn,←hs,bounded_los] at hZ'
  have hc := hZ'.mono (fun i hi=>(matrix_semantics m hm _ _).mp hi)
  exact (Ultrafilter.eventually_not (f:=U)).mp (hfail w) hc

/-- Actual old-language, universally closed guarded grant fails in this
one dual model, if the same named input has no represented residue
witness at any program name. -/
theorem actual_omit_closed_grant (m a d : Nat) (hm : 0<m) (r h x : DProgram)
    (hg : ∀ᶠ i in (U : Filter Nat),0<nr G h i ∧ Guard a d (nr G r i) (nr G h i))
    (hfail : ∀ w : DProgram,∀ᶠ i in (U : Filter Nat),
      ¬ModLocal m (nr G r i) (sr G x i) (sr G w i))
    (n : NEnv (hull G)) (s : SEnv (hull G)) :
    ¬Holds (hull G) n s (universalClose (guardedNativeGrant a d m)) := by
  intro H
  have hall : ∀ n' s',Holds (hull G) n' s' (pureNativeH m a d) :=
    fun n' s'=>universalClose_elim _ _ n n' s s' H
  have hc := (closedNativeH_iff_pureNativeH _ (actual_satisfies_V0 G) m a d hm).mpr hall
  have hv := hc (targetEnv G r h) (fun _=>namedStr G x trivial) (target_guard_holds G a d r h x hg)
  exact actual_target_no_MOD G m hm r h x hfail
    ((nativeOnly_iff _ (actual_satisfies_V0 G) m hm _ _).mp hv)

/-- The precise sufficient common-model theorem. There are two actual
independent input slices of the same carrier, and both omissions refer
to the same program space, same seed, same hull. Cap adequacy makes the
whole source theory true. The hypothesis of simultaneous eventual
avoidance is deliberately retained; separate models cannot satisfy it. -/
theorem actual_joint_closed_nonproof (s t b : ℝ) (hp : 0<G.P.p) (hq : 0<G.P.q)
    (hP : ∀ a d : Nat,0<a → 0<d → a<d → rate a d<s → CapAdequate G G.P.capP a d)
    (hQ : ∀ a d : Nat,0<a → 0<d → a<d → rate a d<t → CapAdequate G G.P.capQ a d)
    (hB : ∀ a d : Nat,0<a → 0<d → a<d → rate a d<b → CapAdequate G G.P.capNative a d)
    (a d c e : Nat)
    (hgp : ∀ᶠ i in (U : Filter Nat),0<nr G .base i ∧ Guard a d (nr G .leftSize i) (nr G .base i))
    (hgq : ∀ᶠ i in (U : Filter Nat),0<nr G .base i ∧ Guard c e (nr G .rightSize i) (nr G .base i))
    (hfailp : ∀ w : DProgram,∀ᶠ i in (U : Filter Nat),
      ¬ModLocal G.P.p (nr G .leftSize i) (sr G .leftInput i) (sr G w i))
    (hfailq : ∀ w : DProgram,∀ᶠ i in (U : Filter Nat),
      ¬ModLocal G.P.q (nr G .rightSize i) (sr G .rightInput i) (sr G w i)) :
    ¬Provable (closedTwoPrime G.P.p G.P.q s t b)
      (.or (universalClose (guardedNativeGrant a d G.P.p))
        (universalClose (guardedNativeGrant c e G.P.q))) := by
  have HM := closedSeed_satisfies _ _ (actual_twoPrimeCut G s t b hp hq hP hQ hB)
  let n : NEnv (hull G) := fun _=>(hull G).zero
  let ss : SEnv (hull G) := fun _=>defaultStr G
  apply countermodel_nonproof _ HM n ss
  intro H
  rcases H with H|H
  · exact actual_omit_closed_grant G G.P.p a d hp .leftSize .base .leftInput hgp hfailp n ss H
  · exact actual_omit_closed_grant G G.P.q c e hq .rightSize .base .rightInput hgq hfailq n ss H

#print axioms target_guard_holds
#print axioms actual_target_no_MOD
#print axioms actual_omit_closed_grant
#print axioms actual_joint_closed_nonproof
end
end ATG.GuardedDualPrograms
