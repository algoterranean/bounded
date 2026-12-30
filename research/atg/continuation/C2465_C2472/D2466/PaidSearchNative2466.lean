import NativeShadowExec2466
import PaperIIPCMCodeParseFull
import PaperIIControllerPreCompose1068
namespace ATG.PaperII.NativeShadowRead2466
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMWordCompFull PCMRecordLocal PCMRecordCompose
open CanonicalClockNative (U)
open ConePack
open FairProducer (iterate iterate_chain)
open PCMClocked PCMEnum
noncomputable section
set_option maxHeartbeats 500000

def legalSearch (w:Word):Bool:=(parseMarked .search (nth 0 w)).isSome
theorem legalSearch_rep:BRep legalSearch:=PCMBooleanComp.boolComp
  (fun E=>(parseMarked .search E).isSome) (nth 0)
  (PCMCodeParseFull.parseFlag_rep .search) (nth_rep 0)

def safeSearch (f:Word→Word)(w:Word):Word:=if legalSearch w then f w else []
theorem safeSearch_rep (f:Word→Word)(hf:WRep f):WRep (safeSearch f):=
  PCMConditionalWord.ifWord_rep legalSearch f (fun _=>[]) legalSearch_rep hf (ProducerBasic.const_rep [])

theorem actual_paid_search_native:
    ∃ f:Word→Word,WRep f ∧ ∀ (E F:Word)(T:Nat),
      f (encode [E,F,U T])=match parseMarked .search E with
        | none=>[]
        | some C=>let c:=iterate (step .search (some C) F) (initial .search (some C) T) T
                  if c.state==C.q then c.output else [] :=by
  obtain ⟨f,hf,he⟩:=paid_search_native
  refine ⟨safeSearch f,safeSearch_rep _ hf,fun E F T=>?_⟩
  have h0:nth 0 (encode [E,F,U T])=E:=nth_encode _ _ (by simp)
  unfold safeSearch legalSearch
  rw [h0]
  cases h:parseMarked .search E with
  | none=>rfl
  | some C=>
    have hc:Legal .search C:=ProducerTraceReduction.parsed_legal h
    have hE:E=markedCode .search C:=ControllerPreCompose1068.parsed_exact .search E C h
    simp only [Option.isSome_some,if_true]
    rw [hE]
    exact he C F T hc

/-- On input raw F, a supplied unary clock equal to the historical
clock gives literal historical searchValue including malformed-code
rejection. The complexity cost is measured against the *paid*
clock, not the logarithm of an arbitrary exponent. -/
theorem actual_clocked_search_paid:
    ∃ f:Word→Word,WRep f ∧ ∀ (r:Routine)(F:Word),
      f (encode [r.code,F,U ((F.length+2)^r.degree)])=searchValue r (mark F):=by
  obtain ⟨f,hf,he⟩:=actual_paid_search_native
  refine ⟨f,hf,fun r F=>?_⟩
  rw [he]
  cases hp:parseMarked .search r.code with
  | none=>simp [searchValue,actualLast,hp]
  | some C=>
    have hh:actualLast .search r.code (mark F) r.degree=
      some (C,iterate (step .search (some C) F) (initial .search (some C) ((F.length+2)^r.degree)) ((F.length+2)^r.degree)):=by
      unfold actualLast
      rw [hp,unmark_mark]
      simp only [Bind.bind,Option.bind]
      rw [iterate_chain]
    rw [searchValue,hh]
def routineInput:Word→Word:=packFields [fun w=>nth 0 (nth 0 w),nth 1,nth 2]
theorem routineInput_rep:WRep routineInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact wordComp (nth 0) (nth 0) (nth_rep 0) (nth_rep 0)
  · exact nth_rep 1
  · exact nth_rep 2

theorem actual_routine_search_paid:
    ∃ f:Word→Word,WRep f ∧ ∀ (r:Routine)(F:Word),
      f (encode [encodeRoutine r,F,U ((F.length+2)^r.degree)])=searchValue r (mark F):=by
  obtain ⟨f,hf,he⟩:=actual_clocked_search_paid
  refine ⟨fun w=>f (routineInput w),wordComp f routineInput hf routineInput_rep,fun r F=>?_⟩
  have hs:routineInput (encode [encodeRoutine r,F,U ((F.length+2)^r.degree)])=
    encode [r.code,F,U ((F.length+2)^r.degree)]:=by
    unfold routineInput packFields
    simp only [List.map_cons,List.map_nil]
    rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
    change encode [nth 0 (encodeRoutine r),F,U ((F.length+2)^r.degree)]=_
    rw [encodeRoutine,nth_encode _ _ (by simp)]
    rfl
  change f (routineInput (encode [encodeRoutine r,F,U ((F.length+2)^r.degree)]))=_
  rw [hs]
  exact he r F

#print axioms actual_routine_search_paid
#print axioms actual_paid_search_native
#print axioms actual_clocked_search_paid
end
end ATG.PaperII.NativeShadowRead2466
