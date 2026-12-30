import FormedRoster
import RuntimeCoverage
import PaperIIForwardActual2442

/-! Actual unary-seed adapter and literal clocked roster descriptor.
The native WRep convention adds one output marker; the ConePack roster
already has its own marker, so strip its final marker before WRep
adds it back. This prevents a spurious field/frame at the decoder. -/
namespace ATG.PaperII.NativeRoster2450
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.CanonicalStrings
open ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMRecordCompose
open ATG.PaperII.PCMWordCompFull ATG.PaperII.ConePack
open ATG.PaperII.ForwardStages2442 ATG.PaperII.ForwardActual2442
open ATG.PaperII.BatchRuntime2443
open PaperI.Native Filter
open PCMEnum (Routine routineAt wordCode encodeRoutine routineAt_surjective)
open PCMClocked (searchValue)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem seed_decode_replicate (m : Nat) :
    decodeBits (List.replicate m true)=seed m := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [List.replicate_succ,decodeBits,ih]
    unfold seed
    rw [Nat.pow_succ]
    have h:=Nat.two_pow_pos m
    simp
    omega

theorem seed_bits_replicate (m : Nat) :
    (seed m).bits=List.replicate m true := by
  rw [←seed_decode_replicate m]
  exact decode_canon_bits _ (replicate_true_canon m)

/-- A genuine fixed native framing of the raw unary seed. -/
def seedAdapter : Word→Word := packFields [id]

theorem seedAdapter_rep : WRep seedAdapter := by
  apply packFields_rep
  intro f hf
  have he : f=id := by simpa using hf
  rw [he]
  exact PCMIdentity.identity_rep

theorem seedAdapter_exact (m : Nat) :
    seedAdapter (List.replicate m true)=inputCode (fun _ : Fin 1=>seed m) := by
  change encode [List.replicate m true]=encode [(seed m).bits]
  rw [seed_bits_replicate]

/-- The archive native descriptor exists for every fixed formed unary
function, and it executes on the actual unary marked seed. -/
theorem formed_unary_native (c : Code 1) :
    ∃ r : Routine, ∀ m,
      searchValue r (sourceSeed m)=mark ((evalCode c (fun _=>seed m)).bits) := by
  obtain ⟨f,hf,he⟩:=nativeCodeRealizer_actual c
  obtain ⟨r,hr⟩:=wordComp f seedAdapter hf seedAdapter_rep
  refine ⟨r,fun m=>?_⟩
  unfold sourceSeed
  rw [hr]
  change mark (f (seedAdapter (List.replicate m true))) = _
  rw [seedAdapter_exact,he]

/-- The roster's own final marker must be the native output marker,
not an additional trailing marker after the roster. -/
theorem encode_is_marked (L : List Word) :
    ∃ w, ConePack.encode L=mark w := by
  cases L with
  | nil=>exact ⟨[],rfl⟩
  | cons a L=>
    exact ⟨List.replicate a.length true++[false]++a++ConePack.encode L,rfl⟩

theorem strip_restore_encode (L : List Word) :
    mark (strip (ConePack.encode L))=ConePack.encode L := by
  obtain ⟨w,h⟩:=encode_is_marked L
  rw [h]
  simp [strip,unmark_mark]

/-- Direct fixed native descriptor whose actual output equals the
literal Z2443 complete guarded roster serialization at every seed. -/
theorem native_roster_routine (r : FlatRecipe) :
    ∃ g : Routine, ∀ m,
      searchValue g (sourceSeed m)=ConePack.encode (framedRoster r m) := by
  obtain ⟨c,hc⟩:=flat_formed_roster r
  obtain ⟨f,hf,he⟩:=nativeCodeRealizer_actual c
  have hf' := wordComp f seedAdapter hf seedAdapter_rep
  obtain ⟨g,hg⟩:=wordComp strip (fun w=>f (seedAdapter w)) PCMStrip.strip_rep hf'
  refine ⟨g,fun m=>?_⟩
  unfold sourceSeed
  rw [hg]
  change mark (strip (f (seedAdapter (List.replicate m true)))) = _
  rw [seedAdapter_exact,he,hc,strip_restore_encode]

/-- No assumed roster-enumeration premise for a fixed legal formed recipe. -/
theorem exact_roster_descriptor (r : FlatRecipe) :
    ∃ i : Nat, ∀ m, generator i m=framedRoster r m := by
  obtain ⟨g,hg⟩:=native_roster_routine r
  refine ⟨wordCode (encodeRoutine g),fun m=>?_⟩
  rw [generator_source,hg,ConePack.decode_complete]
  rfl

/-- Normalization required by the safety audit: arbitrary descriptors
may produce malformed word frames, but guarded formed rosters are
unchanged by legal filtering. -/
def legalGenerator (i m : Nat) : List Word :=
  (generator i m).filter (fun w=>(RawParser.parse w).isSome)

theorem exact_legal_roster_descriptor (r : FlatRecipe) :
    ∃ i : Nat, ∀ m, legalGenerator i m=framedRoster r m := by
  obtain ⟨i,hi⟩:=exact_roster_descriptor r
  refine ⟨i,fun m=>?_⟩
  rw [legalGenerator,hi]
  apply List.filter_eq_self.mpr
  exact framedRoster_legal r m

/-- A literal legal query represented in the numeric-advice hull has a
fixed clocked descriptor roster covering it U-largely, with actual
legal filtering. The descriptor is independent of the coordinate. -/
theorem represented_legal_query_coverage (U : Ultrafilter Nat) (F : Seq)
    (hF : represented U F)
    (hlegal : ∀ᶠ m in (U : Filter Nat),(RawParser.parse (F m).bits).isSome=true) :
    ∃ i : Nat, ∀ᶠ m in (U : Filter Nat),(F m).bits∈legalGenerator i m := by
  obtain ⟨r,c,hc,hd,hl,hm⟩:=formed_roster_for_query U F hF hlegal
  obtain ⟨i,hi⟩:=exact_legal_roster_descriptor r
  exact ⟨i,hm.mono (fun m h=>by rwa [hi])⟩

#print axioms seed_bits_replicate
#print axioms seedAdapter_rep
#print axioms seedAdapter_exact
#print axioms formed_unary_native
#print axioms native_roster_routine
#print axioms exact_roster_descriptor
#print axioms exact_legal_roster_descriptor
#print axioms represented_legal_query_coverage
end
end ATG.PaperII.NativeRoster2450
