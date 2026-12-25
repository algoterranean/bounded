import GuardedAdviceModel
import PaperILiveProof

/-! True universal bounded old-language matrices descend to the actual
advice-program hull. Fixed legal source prefixes are also represented
when their requested time is eventually within the actual cap. -/
namespace ATG.GuardedAdviceUniversal
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.StandardV0 ATG.CoordinateResourcePrograms
open ATGPaperIIIModTheory
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.LiveProof PaperI.TransitionProof
noncomputable section

theorem true_universal_bounded (G : AdviceSeed) (p : Formula)
    (hp : UniversalTruth stdCanonical p) : UniversalTruth (hull G) p := by
  intro n s
  apply (actual_absolute G p n s).mpr
  let nr' : NR := fun j=>nr G (nName G (n j))
  let sr' : SR := fun j=>sr G (sName G (s j))
  have hn : Nrep nr'=(emb G).nImage n := by funext j;exact nName_den G (n j)
  have hs : Srep sr'=(emb G).sImage s := by funext j;exact sName_den G (s j)
  rw [←hn,←hs,bounded_los]
  apply Filter.Eventually.of_forall
  intro i
  let u : SEnv stdCanonical := fun j=>⟨sr' j i,sr_canon G (sName G (s j)) i⟩
  exact (std_absoluteness p (natAt nr' i) u).mp (hp _ _)

theorem actual_native_prefix_within_cap (G : AdviceSeed) (E : Bits) (C : Code)
    (hp : parseMarked .search E=some C) (r f : AProgram)
    (hcap : ∀ᶠ i in (U : Filter Nat),nr G r i≤G.cap (G.host i))
    (hf : ∀ᶠ i in (U : Filter Nat), ∃ raw : Bits,sr G f i=mark raw) :
    ∃ w : AProgram,∀ᶠ i in (U : Filter Nat),
      checkPackedTrace .search E (sr G f i) (nr G r i) (sr G w i)=true := by
  refine ⟨.nativePrefix E r f,?_⟩
  apply (hcap.and hf).mono
  intro i hi
  obtain ⟨raw,hraw⟩ := hi.2
  have hu : unmark (sr G f i)=some raw := by rw [hraw];exact unmark_mark _
  change checkPackedTrace .search E (sr G f i) (nr G r i)
    (ATG.GuardedGateCompiler.guardedWord E (G.cap (G.host i)) (nr G r i) (sr G f i))=true
  have he := ATG.GuardedGateCompiler.guardedWord_correct hi.1 hp hu
  exact he

#print axioms true_universal_bounded
#print axioms actual_native_prefix_within_cap
end
end ATG.GuardedAdviceUniversal
