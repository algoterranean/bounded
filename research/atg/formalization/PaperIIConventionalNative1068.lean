import PaperIConventionalNPComplete
import PaperIIStandardNativeDecision
/-! The actual conventional PNP.PneqNP implies the negative standard
native SAT endpoint of Paper II, rather than adding a second
computational interpretation hypothesis. The two independently
defined native clock formulations coincide on real first-terminal
records, including malformed input words. -/
namespace ATG.PaperII.ConventionalNative1068
open PaperI.Native Loader CanonicalRecords SaturatedSourceHull DynamicLCC
open StandardNativeDecision
open PaperI.RawSearchDecisionCompiler PaperI.HardNative PaperI.StandardClocked
open PNP.Complexity
set_option maxHeartbeats 1000000

theorem native_clocked_equiv_poly : NativeClockedSAT ↔ NativePolySAT := by
  constructor
  · rintro ⟨A,d,hA,hd,h⟩
    refine ⟨markedCode .decision A,A,d,hd,serialize_exact _ _ hA,?_⟩
    intro F
    obtain ⟨t,b,hfirst,hstate,hv⟩:=h F
    have hvd:=verdict_from_first A d F t b hA hd hfirst hstate
    have ht:=(term_clock_exact A F d t (records A F t)).mp hvd.1
    exact ⟨t,records A F t,b,ht.2.2,ht.2.1,hstate,hv⟩
  · rintro ⟨E,A,d,hd,hE,h⟩
    have hA:Legal .decision A:=PCMFullDecode.parsed_legal hE
    refine ⟨A,d,hA,hd,?_⟩
    intro F
    obtain ⟨t,cs,b,ht,hfirst,hstate,hv⟩:=h F
    obtain ⟨W,hT⟩:=(term_clock_exact A F d t cs).mpr ⟨hd,hfirst,ht⟩
    have hc:=records_exact A F d t cs W hT
    subst cs
    have hV:NativeVerdict A d F t (traceWord A F t) (clockWord (F.length+2) t d) b:=
      ⟨⟨W,hT⟩,traceWord_valid _ _ _ hA,clockWord_valid _ _ _ (by omega) hfirst.2.1 ht,hstate⟩
    have he:=first_from_verdict A d F t _ _ b hA hV
    exact ⟨t,b,he.1,he.2,hv⟩

theorem conventional_PneqNP_implies_no_native_clocked (hne:PneqNP): ¬NativeClockedSAT := by
  intro h
  exact PaperI.ConventionalSourceMachine.conventional_PneqNP_implies_native_clock_separation hne
    (native_polySAT_equiv_clockSAT.mp (native_clocked_equiv_poly.mp h))

#print axioms native_clocked_equiv_poly
#print axioms conventional_PneqNP_implies_no_native_clocked
end ATG.PaperII.ConventionalNative1068
