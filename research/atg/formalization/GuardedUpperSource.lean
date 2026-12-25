import GuardedLiteralPrefixModel
import GuardedPureModModel
import PrimePowerHullIndependence

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.StandardV0 Filter
open ATGPaperIIIModTheory ATGPaperIIIModEntail ATGPaperIIINativeOnly
open PaperI.Native PaperI.NativeFormula ATG.GuardedPrefixTruthTable
noncomputable section

theorem actual_trueBounded (G : GuardedSeed) : TrueBounded (hull G) := by
  intro p hp n s
  apply (actual_absolute G p n s).mpr
  let nr' : NR := fun j=>nr G (nName G (n j))
  let sr' : SR := fun j=>sr G (sName G (s j))
  have hn : Nrep nr'=(emb G).nImage n := by funext j; exact nName_den G (n j)
  have hs : Srep sr'=(emb G).sImage s := by funext j; exact sName_den G (s j)
  rw [←hn,←hs,bounded_los]
  exact Filter.Eventually.of_forall (fun i=>hp (natAt nr' i) (strAt sr' i))

/-- The literal source includes all fixed native search-machine prefix grants
at the smaller pure numerical guard; optional true universal bounded facts
and every fixed positive power of the complete prime anchor. -/
def upperSource (p a d : Nat) (f : FullFormula) : Prop :=
  V0.Axiom f ∨ (∃ φ : Formula,f=.bounded φ ∧ ∀ n : NEnv listModel,∀ s : SEnv listModel,Eval listModel n s φ) ∨
  (∃ e : Nat,f=nativeOnly (p^(e+1))) ∨
  (∃ E C,parseMarked .search E=some C ∧ f=fixedPrefixGrant a d E C)

theorem actual_upper_source (G : GuardedSeed) (hmod : G.allowMod=true) (hm : 0<G.m)
    (a d : Nat) (hcap : CapAdequate G a d) :
    Satisfies (hull G) (upperSource G.m a d) := by
  intro f hf n s
  rcases hf with h|⟨φ,rfl,ht⟩|⟨e,rfl⟩|⟨E,C,hE,rfl⟩
  · exact actual_satisfies_V0 G _ h n s
  · exact actual_trueBounded G φ ht n s
  · have h := (ATGPaperIIIV0Mod.primePower_guarded_iff_V0 (hull G) (fun _=>True)
        G.m e hm (actual_satisfies_V0 G)).mpr (fun n _ s=>actual_MOD G hmod hm n s)
    exact (nativeOnly_iff _ (actual_satisfies_V0 G) _ (Nat.pow_pos hm) n s).mpr (h n trivial s)
  · exact actual_fixedPrefixGrant G a d hcap E C hE n s

theorem std_fixedPrefixGrant (a d : Nat) (E : Bits) (C : Code) (hE : parseMarked .search E=some C)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s (fixedPrefixGrant a d E C) := by
  intro ha
  let ns := stdInclusion.nImage n
  let ss := stdInclusion.sImage s
  have ha' := (std_absoluteness _ n s).mp ha
  obtain ⟨hg,hcode,raw,hF,hraw⟩ := ante_standard _ _ _ ns ss ha'
  let W := actualWord .search C raw (ns 0)
  have hw : Canon W := Or.inr (by simp [W,actualWord,packTrace,mark])
  let z : stdCanonical.Str := ⟨W,hw⟩
  refine ⟨z,?_⟩
  apply (std_absoluteness _ n (push z s)).mpr
  have hs₂ : (stdInclusion.sImage (push z s)) 2=E := hcode
  have hs₁ : (stdInclusion.sImage (push z s)) 1=mark raw := hF
  apply (fixedPrefixCheck_standard hE _ _ raw hs₂ hs₁ hraw.symm).2
  exact actualWord_checks (F:=raw) (ns 0) hE

theorem standard_upper_source (p a d : Nat) (hp : 0<p) :
    Satisfies stdCanonical (upperSource p a d) := by
  intro f hf n s
  rcases hf with h|⟨φ,rfl,ht⟩|⟨e,rfl⟩|⟨E,C,hE,rfl⟩
  · exact std_satisfies_V0 _ h n s
  · exact (std_absoluteness φ n s).mpr (ht _ _)
  · exact (nativeOnly_iff _ std_satisfies_V0 _ (Nat.pow_pos hp) n s).mpr
      (std_MOD_holds _ (Nat.pow_pos hp) n s)
  · exact std_fixedPrefixGrant a d E C hE n s

theorem std_guardedNative (b e q : Nat) (hq : 0<q) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s (.implies (.bounded (ATGPaperIIIPureBitLength.pureGuard
      ATGPaperIIICNExponent.cnExp b e)) (nativeOnly q)) := by
  intro _
  exact (nativeOnly_iff _ std_satisfies_V0 q hq n s).mpr (std_MOD_holds q hq n s)

#print axioms actual_upper_source
#print axioms standard_upper_source
end
end ATG.GuardedResourcePrograms
