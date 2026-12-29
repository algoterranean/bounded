import ConcreteSearch2449

/-! A raw receipt need not be a canonical binary word. Decode the outer
marker in each actual roster triple before native checker/Val, keeping the
literal receipt including all trailing zero bits. -/
namespace ATG.PaperII.MarkedSafety2457
open BatchModel (Raw GlobalSafety Recipe Rep val)
open BatchRuntime2443 (nativeChecker sourceSeed)
open BatchNativeConflict2449 (rowAt formAt certAt witnessAt seedAt cap selectionInput addressedInput
  rowAt_rep formAt_rep certAt_rep witnessAt_rep seedAt_rep cap_rep rowAt_exact cap_exact tripleWord)
open PaperI.Native (mark unmark_mark)
open PCMEnum (Routine)
open PCMKernelClosure
open PCMRecordCompose (packFields packFields_rep)
open PCMRecordFields (nth nth_encode)
open SourceNativeBounded (boundedLeast boundedLeast_rep boundedMask_exact)
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def decodedTriple (t:Raw×Raw×Raw):Raw×Raw×Raw:=(strip t.1,strip t.2.1,strip t.2.2)

def test (r:Routine)(w:Raw):Bool:=
  decisionRaw r (strip (packFields [seedAt,fun w=>strip (formAt w),fun w=>strip (certAt w)] w)) &&
    verifyPair (pairRaw (strip (formAt w)) (strip (witnessAt w)))

theorem test_rep (r:Routine):BRep (test r):=by
  have hF:=PCMWordCompFull.wordComp strip formAt PCMStrip.strip_rep formAt_rep
  have hC:=PCMWordCompFull.wordComp strip certAt PCMStrip.strip_rep certAt_rep
  have hW:=PCMWordCompFull.wordComp strip witnessAt PCMStrip.strip_rep witnessAt_rep
  have hp : WRep (packFields [seedAt,fun w=>strip (formAt w),fun w=>strip (certAt w)]) := by
    apply packFields_rep
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact seedAt_rep
    · exact hF
    · exact hC
  have hcp:=PCMWordCompFull.wordComp strip _ PCMStrip.strip_rep hp
  exact PCMConjunctionFull.conjunction _ _
    (PCMBooleanComp.boolComp _ _ (decisionRaw_rep r) hcp)
    (PCMBooleanComp.boolComp _ _ PCMVerifyFull.verify (PCMPairFull.pair _ _ hF hW))

def firstIndex (r:Routine)(w:Raw):Raw:=boundedLeast (test r) cap id w

def firstWitness (r:Routine)(w:Raw):Raw:=strip (witnessAt (pairRaw (firstIndex r w) w))

theorem firstWitness_rep (r:Routine):WRep (firstWitness r):=
  PCMWordCompFull.wordComp strip (fun w=>witnessAt (pairRaw (firstIndex r w) w)) PCMStrip.strip_rep
    (PCMWordCompFull.wordComp witnessAt (fun w=>pairRaw (firstIndex r w) w) witnessAt_rep
      (PCMPairFull.pair _ _ (boundedLeast_rep _ _ _ (test_rep r) cap_rep PCMIdentity.identity_rep)
        PCMIdentity.identity_rep))

def decodedConflict (r:Routine)(m:Nat)(t:Raw×Raw×Raw):Bool:=
  BatchModel.conflict (nativeChecker r) m (decodedTriple t)

theorem test_exact (r:Routine)(m i:Nat)(ts:List (Raw×Raw×Raw))(hi:i<ts.length):
    test r (addressedInput m i ts)=decodedConflict r m ts[i]:=by
  unfold test seedAt formAt certAt witnessAt
  rw [rowAt_exact m i ts hi]
  have h0 : nth 0 (tripleWord ts[i])=ts[i].1 := by unfold tripleWord;rw [nth_encode]; rfl; simp
  have h1 : nth 1 (tripleWord ts[i])=ts[i].2.1 := by unfold tripleWord;rw [nth_encode]; rfl; simp
  have h2 : nth 2 (tripleWord ts[i])=ts[i].2.2 := by unfold tripleWord;rw [nth_encode]; rfl; simp
  simp only [h0,h1,h2,verifyPair,left_pair,right_pair,decodedConflict,decodedTriple,BatchModel.conflict,val]
  unfold packFields
  simp only [List.map_cons,List.map_nil,rowAt_exact m i ts hi,h0,h1]
  unfold addressedInput selectionInput
  rw [right_pair,left_pair]
  unfold decisionRaw nativeChecker sourceSeed
  rw [ConePack.encode,←mark_pairRaw]
  simp [strip,unmark_mark]

theorem index_exact (r:Routine)(m:Nat)(ts:List (Raw×Raw×Raw)):
    (firstIndex r (selectionInput m ts)).length=ts.findIdx (decodedConflict r m):=by
  unfold firstIndex SourceNativeBounded.boundedLeast
  rw [List.length_replicate,boundedMask_exact,cap_exact]
  have hmap : (List.range ts.length).map
      (fun i=>test r (pairRaw (List.replicate i true) (id (selectionInput m ts)))) =
      ts.map (decodedConflict r m) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range,id_eq]
      exact test_exact r m i ts (by simpa using hi)
  rw [hmap]
  simp

theorem native_conflict_found (r:Routine)(m:Nat)(ts:List (Raw×Raw×Raw))
    (h:∃ t∈ts,decodedConflict r m t=true):
    ∃ F C,nativeChecker r m F C=true ∧ val F (firstWitness r (selectionInput m ts))=true:=by
  let k:=ts.findIdx (decodedConflict r m)
  have hk:k<ts.length:=List.findIdx_lt_length.mpr h
  let t:=ts[k]
  have hc:decodedConflict r m t=true:=List.findIdx_getElem
  have hi:(firstIndex r (selectionInput m ts)).length=k:=index_exact r m ts
  have hw:firstWitness r (selectionInput m ts)=strip t.2.2:=by
    unfold firstWitness witnessAt rowAt
    rw [left_pair,right_pair,selectionInput,right_pair,PCMIndexFull.lookup_encoded]
    change strip (nth 2 (((ts.map tripleWord)[(firstIndex r (selectionInput m ts)).length]?).getD []))=_
    rw [hi]
    simp only [List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some,tripleWord,t]
    rw [nth_encode];rfl;simp
  have hv : nativeChecker r m (strip t.1) (strip t.2.1)=true ∧
      val (strip t.1) (strip t.2.2)=true:=by
    simpa only [decodedConflict,decodedTriple,BatchModel.conflict,Bool.and_eq_true] using hc
  exact ⟨_,_,hv.1,by rw [hw];exact hv.2⟩

theorem marked_roster_safe (r:Routine)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (ts:Nat→List (Raw×Raw×Raw))(f:Raw→Raw)(hf:WRep f)
    (he:∀ m,f (List.replicate m true)=selectionInput m (ts m)):
    ∃ N,∀ m≥N,∀ t∈ts m,decodedConflict r m t≠true:=by
  let g:=fun w=>strip (firstWitness r (f w))
  have hg:WRep g:=PCMWordCompFull.wordComp strip (fun w=>firstWitness r (f w)) PCMStrip.strip_rep
    (PCMWordCompFull.wordComp (firstWitness r) f (firstWitness_rep r) hf)
  obtain ⟨j,hj⟩:=FP_of_WRep hg
  obtain ⟨N,hN⟩:=safe j
  refine ⟨N,?_⟩
  intro m hm t ht hc
  obtain ⟨F,C,hR,hV⟩:=native_conflict_found r m (ts m) ⟨t,ht,hc⟩
  obtain ⟨w,hw,_⟩:=(RawParser.verify_iff _ _).mp hV
  have hmark:mark (strip (firstWitness r (selectionInput m (ts m))))=firstWitness r (selectionInput m (ts m)):=by
    rw [←hw]
    change mark (strip (mark w))=mark w
    simp [strip,unmark_mark]
  apply hN m hm F C hR
  rw [hj]
  change val F (mark (strip (firstWitness r (f (List.replicate m true)))))=true
  rw [he,hmark]
  exact hV

open ATG.AdviceNative2431 (Seq FlatRecipe represented represented_flat)
open RecipeRoster2450 (rawFlatRecipe)
open TripleRoster2450 (native_selectionInput fullTriples raw_triples_subset)
open Filter
noncomputable section

-- The raw checker and actual verifier run on the decoded raw words,
-- not on their canonical numerical names. This handles arbitrary
-- malformed certificate data exactly, with no convention about last bit.
theorem marked_actual_safe (r:Routine)(g:Nat→FlatRecipe)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (U:Ultrafilter Nat)(uu:BatchModel.Unbounded (PCMFiniteModel.asLarge U))
    (F C W:Nat→Raw)
    (rF:Rep (PCMFiniteModel.asLarge U) (fun i=>rawFlatRecipe (g i)) (fun m=>mark (F m)))
    (rC:Rep (PCMFiniteModel.asLarge U) (fun i=>rawFlatRecipe (g i)) (fun m=>mark (C m)))
    (rW:Rep (PCMFiniteModel.asLarge U) (fun i=>rawFlatRecipe (g i)) (fun m=>mark (W m)))
    (hR:(PCMFiniteModel.asLarge U).mem (fun m=>nativeChecker r m (F m) (C m)=true)):
    ¬ (PCMFiniteModel.asLarge U).mem (fun m=>val (F m) (W m)=true):=by
  let V:=PCMFiniteModel.asLarge U
  obtain ⟨i,a,ha,heF⟩:=rF
  obtain ⟨j,b,hb,heC⟩:=rC
  obtain ⟨k,d,hd,heW⟩:=rW
  obtain ⟨f,hf,he⟩:=native_selectionInput (g i) (g j) (g k)
  obtain ⟨N,hN⟩:=marked_roster_safe r safe _ f hf he
  intro hV
  have hall:=V.inter (V.inter (V.inter heF heC) heW) (V.inter (uu N) (V.inter hR hV))
  apply V.proper
  apply V.mono _ hall
  intro m hm
  let t:=((rawFlatRecipe (g i)).eval m (a m),(rawFlatRecipe (g j)).eval m (b m),(rawFlatRecipe (g k)).eval m (d m))
  have ht:t∈fullTriples (g i) (g j) (g k) m:=raw_triples_subset _ _ _ _
    (BatchModel.triple_mem _ _ _ _ _ _ _ (ha m) (hb m) (hd m))
  apply hN m hm.2.1 t ht
  have he : decodedTriple t=(F m,C m,W m):=by
    unfold decodedTriple t
    rw [←hm.1.1.1,←hm.1.1.2,←hm.1.2]
    simp [strip,unmark_mark]
  unfold decodedConflict
  rw [he]
  simp [BatchModel.conflict,hm.2.2.1,hm.2.2.2]

#print axioms firstWitness_rep
#print axioms native_conflict_found
#print axioms marked_roster_safe
#print axioms marked_actual_safe
end
end ATG.PaperII.MarkedSafety2457
