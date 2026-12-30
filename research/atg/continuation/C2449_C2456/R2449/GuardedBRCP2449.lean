import RuntimeVerdict
import PaperIIProducerBasic

namespace ATG.PaperII.BatchRuntime2449
open BatchModel (Raw Pack Row Checker ValidPack BRCP InfiniteOn SuccessClosure Region)
open BatchRuntime2443 (generator generator_source concretePack nativeChecker sourceSeed)
open PaperI.Native (mark)
open PCMEnum (Routine wordCode encodeRoutine)
open PCMClocked (searchValue)

-- A real, constant native routine emits a roster containing the malformed
-- empty raw word. Hence BRCP on the *unguarded* enumeration is impossible.
theorem malformed_generator : ∃ i, ∀ m, generator i m = [[]] := by
  have hword : mark [false,true] = ConePack.encode [[]] := by decide
  obtain ⟨g,hg⟩ := ProducerBasic.const_rep [false,true]
  refine ⟨wordCode (encodeRoutine g),?_⟩
  intro m
  rw [generator_source]
  unfold sourceSeed
  rw [hg,hword,ConePack.decode_complete]
  rfl

theorem malformed_no_pack (R : Checker) (m : Nat) (p : Pack) :
    ¬ ValidPack R m [[]] p := by
  intro h
  have hm : ([] : Raw) ∈ p.rows.map Row.raw := by rw [h.1]; simp
  obtain ⟨row,hr,he⟩ := List.mem_map.mp hm
  have hl := h.2.1 row hr
  rw [he] at hl
  contradiction

theorem unguarded_brcp_impossible (r : Routine) (PSet : (Nat → Prop) → Prop)
    (initial : Region PSet)
    (br : BRCP (nativeChecker r) generator concretePack PSet) : False := by
  obtain ⟨i,hi⟩ := malformed_generator
  obtain ⟨j,hj⟩ := br i initial.pred initial.feasible initial.infinite
  obtain ⟨m,_,hm⟩ := hj 0
  rw [hi] at hm
  exact malformed_no_pack _ _ _ hm.2

-- The guard is external to the native roster generator descriptor;
-- it never edits legal literal raw words.
def legalGenerator (i m : Nat) : List Raw :=
  (generator i m).filter (fun F => (RawParser.parse F).isSome)

theorem legalGenerator_legal (i m : Nat) (F : Raw) (h : F ∈ legalGenerator i m) :
    (RawParser.parse F).isSome = true :=
  (List.mem_filter.mp h).2

theorem legalGenerator_preserves (i m : Nat) (F : Raw)
    (h : F ∈ generator i m) (hl : (RawParser.parse F).isSome = true) :
    F ∈ legalGenerator i m := List.mem_filter.mpr ⟨h,hl⟩

theorem legalGenerator_exact (i m : Nat)
    (h : ∀ F ∈ generator i m, (RawParser.parse F).isSome = true) :
    legalGenerator i m = generator i m := by
  unfold legalGenerator
  exact List.filter_eq_self.mpr h

-- Build exactly finite success intersections; no extra closure premise.
def finiteRegion (r : Routine) (ps : List (Nat × Nat)) (m : Nat) : Prop :=
  ∀ ij ∈ ps, ValidPack (nativeChecker r) m
    (legalGenerator ij.1 m) (concretePack ij.2 m)

def feasible (r : Routine) (S : Nat → Prop) : Prop :=
  ∃ ps, ∀ m, S m ↔ finiteRegion r ps m

theorem finiteRegion_cons (r : Routine) (ij : Nat × Nat) (ps : List (Nat × Nat)) (m : Nat) :
    finiteRegion r (ij::ps) m ↔
      finiteRegion r ps m ∧ ValidPack (nativeChecker r) m
        (legalGenerator ij.1 m) (concretePack ij.2 m) := by
  constructor
  · intro h
    exact ⟨fun p hp=>h p (List.mem_cons_of_mem _ hp),h ij (by simp)⟩
  · rintro ⟨hp,hi⟩ p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact hi
    · exact hp p hm

theorem finiteSuccessClosure (r : Routine) :
    SuccessClosure (nativeChecker r) legalGenerator concretePack (feasible r) := by
  intro i j S hS
  obtain ⟨ps,hps⟩ := hS
  refine ⟨(i,j)::ps,fun m=>?_⟩
  simpa only [finiteRegion_cons,hps]

def finiteInitial (r : Routine) : Region (feasible r) where
  pred := fun _=>True
  feasible := ⟨[],fun _=>by simp [finiteRegion]⟩
  infinite := fun n=>⟨n+1,by omega,trivial⟩

-- A corrected sufficient premise is BRCP for these explicitly
-- finite guarded success intersections. Does not assert that premise.
theorem guarded_ultrafilter (r : Routine)
    (br : BRCP (nativeChecker r) legalGenerator concretePack (feasible r)) :
    ∃ U : Ultrafilter Nat,
      BatchModel.Unbounded (PCMFiniteModel.asLarge U) ∧
      ∀ i, ∃ j, (PCMFiniteModel.asLarge U).mem
        (fun m=>ValidPack (nativeChecker r) m (legalGenerator i m) (concretePack j m)) := by
  obtain ⟨U,hu,hp⟩ := BatchModel.batch_ultrafilter _ _ _ _ br
    (finiteSuccessClosure r) (finiteInitial r)
  exact ⟨U,hu,fun i=>⟨_,hp i⟩⟩

#print axioms malformed_generator
#print axioms malformed_no_pack
#print axioms unguarded_brcp_impossible
#print axioms legalGenerator_legal
#print axioms legalGenerator_preserves
#print axioms legalGenerator_exact
#print axioms finiteRegion_cons
#print axioms finiteSuccessClosure
#print axioms guarded_ultrafilter
end ATG.PaperII.BatchRuntime2449
