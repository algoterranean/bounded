import GuardedBRCP2449
import PaperIISourceNativeBounded
import PaperIIPCMVerifyFull
import PaperIIPCMRecordCompose

set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.BatchNativeConflict2449
open BatchModel (Raw Checker Recipe triples conflict val GlobalSafety)
open BatchRuntime2443 (nativeChecker sourceSeed)
open PaperI.Native (mark unmark_mark)
open PCMEnum (Routine wordCode encodeRoutine routineAt_surjective)
open PCMClocked (searchValue)
open PCMKernelClosure
open PCMRecordFields (nth nth_rep nth_encode)
open PCMRecordCompose (packFields packFields_rep)
open SourceNativeBounded (boundedMask boundedMask_exact boundedLeast boundedLeast_rep)
open PCMIndexFull (lookup lookup_rep lookup_encoded)

def tripleWord (t : Raw × Raw × Raw) : Raw := ConePack.encode [t.1,t.2.1,t.2.2]

def rowAt (w : Raw) : Raw := lookup (pairRaw (left w) (right (right w)))
theorem rowAt_rep : WRep rowAt :=
  PCMWordCompFull.wordComp lookup (fun w=>pairRaw (left w) (right (right w))) lookup_rep
    (PCMPairFull.pair _ _ PCMLeft.left_rep
      (PCMWordCompFull.wordComp right right PCMRight.right_rep PCMRight.right_rep))

def formAt (w : Raw) : Raw := nth 0 (rowAt w)
def certAt (w : Raw) : Raw := nth 1 (rowAt w)
def witnessAt (w : Raw) : Raw := nth 2 (rowAt w)

theorem formAt_rep : WRep formAt := PCMWordCompFull.wordComp (nth 0) rowAt (nth_rep 0) rowAt_rep
theorem certAt_rep : WRep certAt := PCMWordCompFull.wordComp (nth 1) rowAt (nth_rep 1) rowAt_rep
theorem witnessAt_rep : WRep witnessAt := PCMWordCompFull.wordComp (nth 2) rowAt (nth_rep 2) rowAt_rep

def seedAt (w : Raw) : Raw := mark (left (right w))
theorem seedAt_rep : WRep seedAt :=
  PCMWordCompFull.wordComp mark (fun w=>left (right w)) PCMMarker.marker_rep
    (PCMWordCompFull.wordComp left right PCMLeft.left_rep PCMRight.right_rep)

def checkerInput (w : Raw) : Raw := strip (packFields [seedAt,formAt,certAt] w)
theorem checkerInput_rep : WRep checkerInput := by
  apply PCMWordCompFull.wordComp strip (packFields [seedAt,formAt,certAt]) PCMStrip.strip_rep
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact seedAt_rep
  · exact formAt_rep
  · exact certAt_rep

def verifyInput (w : Raw) : Raw := pairRaw (formAt w) (witnessAt w)
theorem verifyInput_rep : WRep verifyInput := PCMPairFull.pair _ _ formAt_rep witnessAt_rep

def test (r : Routine) (w : Raw) : Bool :=
  decisionRaw r (checkerInput w) && verifyPair (verifyInput w)

theorem test_rep (r : Routine) : BRep (test r) :=
  PCMConjunctionFull.conjunction _ _
    (PCMBooleanComp.boolComp (decisionRaw r) checkerInput (decisionRaw_rep r) checkerInput_rep)
    (PCMBooleanComp.boolComp verifyPair verifyInput PCMVerifyFull.verify verifyInput_rep)

def cap (x : Raw) : Raw := PCMListCountFull.listLength (right x)
theorem cap_rep : WRep cap :=
  PCMWordCompFull.wordComp PCMListCountFull.listLength right PCMListCountFull.count_rep PCMRight.right_rep

def firstIndex (r : Routine) (x : Raw) : Raw := boundedLeast (test r) cap id x

def firstWitness (r : Routine) (x : Raw) : Raw := witnessAt (pairRaw (firstIndex r x) x)

theorem firstWitness_rep (r : Routine) : WRep (firstWitness r) :=
  PCMWordCompFull.wordComp witnessAt (fun x=>pairRaw (firstIndex r x) x) witnessAt_rep
    (PCMPairFull.pair _ _ (boundedLeast_rep _ _ _ (test_rep r) cap_rep PCMIdentity.identity_rep)
      PCMIdentity.identity_rep)

def selectionInput (m : Nat) (ts : List (Raw × Raw × Raw)) : Raw :=
  pairRaw (List.replicate m true) (ConePack.encode (ts.map tripleWord))

def addressedInput (m i : Nat) (ts : List (Raw × Raw × Raw)) : Raw :=
  pairRaw (List.replicate i true) (selectionInput m ts)

theorem rowAt_exact (m i : Nat) (ts : List (Raw × Raw × Raw)) (hi : i < ts.length) :
    rowAt (addressedInput m i ts) = tripleWord ts[i] := by
  unfold rowAt addressedInput selectionInput
  rw [left_pair,right_pair,right_pair,lookup_encoded]
  simp [hi,List.getElem?_map]

theorem test_exact (r : Routine) (m i : Nat) (ts : List (Raw × Raw × Raw))
    (hi : i < ts.length) :
    test r (addressedInput m i ts) = conflict (nativeChecker r) m ts[i] := by
  unfold test checkerInput verifyInput seedAt formAt certAt witnessAt
  rw [rowAt_exact m i ts hi]
  simp only [tripleWord]
  have h0 : nth 0 (ConePack.encode [ts[i].1,ts[i].2.1,ts[i].2.2]) = ts[i].1 := by
    rw [nth_encode]; rfl; simp
  have h1 : nth 1 (ConePack.encode [ts[i].1,ts[i].2.1,ts[i].2.2]) = ts[i].2.1 := by
    rw [nth_encode]; rfl; simp
  have h2 : nth 2 (ConePack.encode [ts[i].1,ts[i].2.1,ts[i].2.2]) = ts[i].2.2 := by
    rw [nth_encode]; rfl; simp
  simp only [h0,h1,h2,verifyPair,left_pair,right_pair,conflict,val]
  unfold packFields
  simp only [List.map_cons,List.map_nil,rowAt_exact m i ts hi,tripleWord,h0,h1]
  unfold addressedInput selectionInput
  rw [right_pair,left_pair]
  unfold decisionRaw nativeChecker sourceSeed
  rw [ConePack.encode,←mark_pairRaw]
  simp [strip,unmark_mark]

theorem cap_exact (m : Nat) (ts : List (Raw × Raw × Raw)) :
    (cap (selectionInput m ts)).length = ts.length := by
  simp [cap,selectionInput,PCMListCountFull.listLength,right_pair,ConePack.decode_complete]

theorem index_exact (r : Routine) (m : Nat) (ts : List (Raw × Raw × Raw)) :
    (firstIndex r (selectionInput m ts)).length =
      ts.findIdx (conflict (nativeChecker r) m) := by
  unfold firstIndex SourceNativeBounded.boundedLeast
  rw [List.length_replicate,boundedMask_exact,cap_exact]
  have hmap : (List.range ts.length).map
      (fun i=>test r (pairRaw (List.replicate i true) (id (selectionInput m ts)))) =
      ts.map (conflict (nativeChecker r) m) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range,id_eq]
      exact test_exact r m i ts (by simpa using hi)
  rw [hmap]
  simp

theorem native_conflict_found (r : Routine) (m : Nat) (ts : List (Raw × Raw × Raw))
    (h : ∃ t∈ts, conflict (nativeChecker r) m t = true) :
    ∃ F C, nativeChecker r m F C = true ∧
      val F (firstWitness r (selectionInput m ts)) = true := by
  let k := ts.findIdx (conflict (nativeChecker r) m)
  have hk : k < ts.length := List.findIdx_lt_length.mpr h
  let t := ts[k]
  have hc : conflict (nativeChecker r) m t = true := List.findIdx_getElem
  have hi : (firstIndex r (selectionInput m ts)).length = k := index_exact r m ts
  have hw : firstWitness r (selectionInput m ts) = t.2.2 := by
    unfold firstWitness witnessAt rowAt
    rw [left_pair,right_pair]
    rw [selectionInput,right_pair,lookup_encoded]
    change nth 2 (((ts.map tripleWord)[(firstIndex r (selectionInput m ts)).length]?).getD []) = _
    rw [hi]
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,
      Option.map_some,Option.getD_some,tripleWord,t]
    rw [nth_encode]; rfl; simp
  have hcv : nativeChecker r m t.1 t.2.1 = true ∧ val t.1 t.2.2 = true := by simpa only [conflict,Bool.and_eq_true] using hc
  exact ⟨t.1,t.2.1,hcv.1,by rw [hw];exact hcv.2⟩

-- Any actual unary producer of the serialized tuple roster yields one
-- physical ordinary witness producer, independently of its roster ordering.
theorem native_roster_eventual_safe (r : Routine)
    (safe : GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (ts : Nat → List (Raw × Raw × Raw)) (f : Raw → Raw)
    (hf : WRep f)
    (he : ∀ m, f (List.replicate m true) = selectionInput m (ts m)) :
    ∃ N, ∀ m ≥ N, ∀ t ∈ ts m, conflict (nativeChecker r) m t ≠ true := by
  let g := fun w => strip (firstWitness r (f w))
  have hg : WRep g :=
    PCMWordCompFull.wordComp strip (fun w=>firstWitness r (f w)) PCMStrip.strip_rep
      (PCMWordCompFull.wordComp (firstWitness r) f (firstWitness_rep r) hf)
  obtain ⟨j,hj⟩ := FP_of_WRep hg
  obtain ⟨N,hN⟩ := safe j
  refine ⟨N,?_⟩
  intro m hm t ht hc
  obtain ⟨F,C,hR,hV⟩ := native_conflict_found r m (ts m) ⟨t,ht,hc⟩
  obtain ⟨w,hw,_⟩ := (RawParser.verify_iff _ _).mp hV
  have hmark : mark (strip (firstWitness r (selectionInput m (ts m)))) =
      firstWitness r (selectionInput m (ts m)) := by
    rw [←hw]
    change mark (strip (mark w)) = mark w
    simp [strip,unmark_mark]
  apply hN m hm F C hR
  rw [hj]
  change val F (mark (strip (firstWitness r (f (List.replicate m true))))) = true
  rw [he,hmark]
  exact hV

def CoversTriples (recipes : Nat → Recipe Raw) : Prop :=
  ∀ i j k, ∃ ts : Nat → List (Raw × Raw × Raw), ∃ f : Raw → Raw,
    WRep f ∧ (∀ m, f (List.replicate m true) = selectionInput m (ts m)) ∧
    ∀ m t, t ∈ triples (recipes i) (recipes j) (recipes k) m → t ∈ ts m

-- SearchClosure no longer occurs as a logical hypothesis. It is enough
-- to compile actual complete triple rosters (over-admission is harmless).
theorem native_bounded_advice_safe (r : Routine)
    (safe : GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (recipes : Nat → Recipe Raw) (coverage : CoversTriples recipes)
    (i j k : Nat) :
    ∃ N, ∀ m ≥ N, ∀ a b d,
      BatchModel.admissible m (recipes i).exponents a →
      BatchModel.admissible m (recipes j).exponents b →
      BatchModel.admissible m (recipes k).exponents d →
      nativeChecker r m ((recipes i).eval m a) ((recipes j).eval m b) = true →
      val ((recipes i).eval m a) ((recipes k).eval m d) ≠ true := by
  obtain ⟨ts,f,hf,he,hm⟩ := coverage i j k
  obtain ⟨N,hN⟩ := native_roster_eventual_safe r safe ts f hf he
  refine ⟨N,?_⟩
  intro m hN' a b d ha hb hd hR hV
  have ht := BatchModel.triple_mem (recipes i) (recipes j) (recipes k) m a b d ha hb hd
  exact hN m hN' _ (hm m _ ht) (by simp [conflict,hR,hV])

theorem native_represented_safety (r : Routine) (recipes : Nat → Recipe Raw)
    (safe : GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (coverage : CoversTriples recipes) (U : Large Nat) (uu : BatchModel.Unbounded U)
    (F C W : Nat → Raw) (rF : BatchModel.Rep U recipes F) (rC : BatchModel.Rep U recipes C)
    (rW : BatchModel.Rep U recipes W)
    (hR : U.mem (fun m => nativeChecker r m (F m) (C m) = true)) :
    ¬ U.mem (fun m => val (F m) (W m) = true) := by
  obtain ⟨i,a,ha,heF⟩:=rF
  obtain ⟨j,b,hb,heC⟩:=rC
  obtain ⟨k,d,hd,heW⟩:=rW
  obtain ⟨N,hN⟩:=native_bounded_advice_safe r safe recipes coverage i j k
  intro hV
  have hall := U.inter (U.inter (U.inter heF heC) heW) (U.inter (uu N) (U.inter hR hV))
  apply U.proper
  apply U.mono _ hall
  intro m hm
  have hF:=hm.1.1.1
  have hC:=hm.1.1.2
  have hW:=hm.1.2
  have hneg:=hN m hm.2.1 (a m) (b m) (d m) (ha m) (hb m) (hd m)
      (by simpa only [←hF,←hC] using hm.2.2.1)
  exact hneg (by simpa only [←hF,←hW] using hm.2.2.2)

#print axioms native_represented_safety
#print axioms native_roster_eventual_safe
#print axioms native_bounded_advice_safe
#print axioms firstWitness_rep
#print axioms test_exact
#print axioms index_exact
#print axioms native_conflict_found
end ATG.PaperII.BatchNativeConflict2449
