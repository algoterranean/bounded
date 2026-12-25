import GuardedDualAmbientModel
import GuardedLiteralPrefixModel
import GuardedUpperChain
import GuardedTwoPrimeCuts
import PaperIIICNBareNative

namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.CanonicalStrings ATG.CoordinateResourcePrograms ATG.GuardedGateCompiler
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace
open ATGPaperIIIModTheory ATGPaperIIIModSyntax ATGPaperIIINativeOnly ATGPaperIIICNBareNative
open ATG.GuardedResourcePrograms (pureGuard_standard_exact fixedPrefixGrant fixedPrefixAnte fixedPrefixCheck ante_standard fixedPrefixCheck_standard guardedNativeGrant twoPrimeCut rate)
noncomputable section

variable (G : DualSeed)

def CapAdequate (K : Nat→Nat) (a d : Nat) : Prop :=
  ∀ r x : DProgram, ∀ᶠ i in (U : Filter Nat), Guard a d (nr G r i) (nr G x i) →
    nr G r i≤K (G.host i)

def prefixCode (second : Bool) (r x : DProgram) : DProgram :=
  if second then .secondPrefix r x else .firstPrefix r x

def prefixMod (second : Bool) : Nat := if second then G.P.q else G.P.p
def prefixCap (second : Bool) : Nat→Nat := if second then G.P.capQ else G.P.capP

theorem prefixCode_run (second : Bool) (r x : DProgram) (i : Nat) :
    sr G (prefixCode second r x) i =
      gatedPrimeWord (prefixMod G second) (prefixCap G second (G.host i))
        (nr G r i) (sr G x i) := by cases second <;> rfl

/-- Actual single prime guarded MOD grant in the genuine dual generated
model. The caps govern semantics, not a promised gate-only restriction. -/
theorem actual_guarded_prime (second : Bool) (hm : 0<prefixMod G second) (a d : Nat)
    (hcap : CapAdequate G (prefixCap G second) a d)
    (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Holds (hull G) n s (guardedNativeGrant a d (prefixMod G second)) := by
  intro ha
  apply (nativeOnly_iff _ (actual_satisfies_V0 G) _ hm _ _).mpr
  let nr' : NR := fun j=>nr G (nName G (n j))
  let sr' : SR := fun j=>sr G (sName G (s j))
  have hn : Nrep nr'=(emb G).nImage n := by funext j; exact nName_den G (n j)
  have hs : Srep sr'=(emb G).sImage s := by funext j; exact sName_den G (s j)
  have ha' := (actual_absolute G _ _ _).mp ha
  rw [←hn,←hs,bounded_los] at ha'
  let w := prefixCode second (nName G (n 0)) (sName G (s 0))
  let z := namedStr G w trivial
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
  apply (matrix_semantics (prefixMod G second) hm _ _).mpr
  change ModLocal (prefixMod G second) (nr G (nName G (n 0)) i) (sr G (sName G (s 0)) i) (sr G w i)
  have hw := prefixCode_run G second (nName G (n 0)) (sName G (s 0)) i
  rw [show sr G w i=_ from hw]
  rw [gatedPrimeWord,if_pos hc]
  exact (modFormula_semantics _ _ _ _ hm).mp (primeWord_correct _ _ _ hm)

theorem actual_guarded_primePower (second : Bool) (hm : 0<prefixMod G second) (a d k : Nat)
    (hcap : CapAdequate G (prefixCap G second) a d) :
    ∀ n : NEnv (hull G),∀ s : SEnv (hull G),
      Holds (hull G) n s (guardedNativeGrant a d ((prefixMod G second)^(k+1))) := by
  exact (pureNative_power (hull G) (actual_satisfies_V0 G) (prefixMod G second) k a d hm).mpr
    (actual_guarded_prime G second hm a d hcap)

theorem actual_fixedPrefixGrant (a d : Nat) (hcap : CapAdequate G (G.P.capNative) a d)
    (E : Bits) (C : Code) (hE : parseMarked .search E=some C)
    (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Holds (hull G) n s (fixedPrefixGrant a d E C) := by
  intro ha
  let nr' : NR := fun j=>nr G (nName G (n j))
  let sr' : SR := fun j=>sr G (sName G (s j))
  have hn : Nrep nr'=(emb G).nImage n := by funext j; exact nName_den G (n j)
  have hs : Srep sr'=(emb G).sImage s := by funext j; exact sName_den G (s j)
  have ha' := (actual_absolute G _ _ _).mp ha
  rw [←hn,←hs,bounded_los] at ha'
  let w := DProgram.nativePrefix E (nName G (n 0)) (sName G (s 0))
  let z := namedStr G w trivial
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
  obtain ⟨hg,hcode,raw,hF,hraw⟩ := ante_standard _ _ _ _ _ hi.1
  have hc : nr G (nName G (n 0)) i≤G.P.capNative (G.host i) := hi.2 hg
  have hzero : strAt (push (sr G w) sr') i 0=sr G w i := rfl
  have hone : strAt (push (sr G w) sr') i 1=mark raw := hF
  have htwo : strAt (push (sr G w) sr') i 2=E := hcode
  apply (fixedPrefixCheck_standard hE _ _ raw htwo hone hraw.symm).2
  change checkPackedTrace .search E (mark raw) (nr G (nName G (n 0)) i) (sr G w i)=true
  have hF' : sr G (sName G (s 0)) i=mark raw := hF
  have he := guardedWord_correct hc hE (show unmark (sr G (sName G (s 0)) i)=some raw by rw [hF'];exact unmark_mark _)
  change checkPackedTrace .search E (mark raw) (nr G (nName G (n 0)) i) (guardedWord E (G.P.capNative (G.host i)) (nr G (nName G (n 0)) i) (sr G (sName G (s 0)) i))=true
  nth_rw 1 [←hF']
  exact he


/-- The whole mixed real-cut axiom scheme holds in this *one* dual
generated model under cap adequacy on each corresponding axis. This
lemma does not assert existence of simultaneously hard inputs. -/
theorem actual_twoPrimeCut (s t b : ℝ) (hp : 0<G.P.p) (hq : 0<G.P.q)
    (hP : ∀ a d : Nat,0<a → 0<d → a<d → rate a d<s → CapAdequate G G.P.capP a d)
    (hQ : ∀ a d : Nat,0<a → 0<d → a<d → rate a d<t → CapAdequate G G.P.capQ a d)
    (hB : ∀ a d : Nat,0<a → 0<d → a<d → rate a d<b → CapAdequate G G.P.capNative a d) :
    Satisfies (hull G) (twoPrimeCut G.P.p G.P.q s t b) := by
  intro z hz n ss
  rcases hz with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hE,rfl⟩
  · exact actual_satisfies_V0 G _ hv n ss
  · exact actual_guarded_primePower G false hp a d k (hP a d ha hd had hr) n ss
  · exact actual_guarded_primePower G true hq a d k (hQ a d ha hd had hr) n ss
  · exact actual_fixedPrefixGrant G a d (hB a d ha hd had hr) E C hE n ss

#print axioms prefixCode_run
#print axioms actual_guarded_prime
#print axioms actual_guarded_primePower
#print axioms actual_fixedPrefixGrant
#print axioms actual_twoPrimeCut
end
end ATG.GuardedDualPrograms
