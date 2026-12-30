import PhysicalNames

/-! The actual reverse compiler provides a polynomial-magnitude terminal
time, not merely the huge internal common-degree upper bound. This
separates the representation of a selected time from implementation of
the dynamic body. Valid for any ordinary linked machine that really
halts within the claimed exterior bound, regardless of tape layout. -/
namespace ATG.PaperII.BatchPhysical2451
open PaperI.Native Loader
open ATG.PaperII.ReverseActual1069 (actual_physicalClock)
open ReverseClock1069 (native_first_of_reached)
open StandardNativeDecision (verdict_from_first lastState)
open CanonicalRecords (records)
open ATG.PaperII.BatchPrefixRuntime (full full_length K commonDegree common_term_sim specialized_literal_packet)
open PNP.TM (TM)
open ATG.AdviceNative2431 (PolyMag)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem bounded_linked_native {n:Nat}(body:TM n)(d:Nat):
    ∃ e:Nat,0<e ∧ ∀ m (F:Bits) k (v:Bool),e≤m+2 →
       k≤((full (List.replicate m true) F).length+2)^d →
       (PNP.TM.steps (linked body)
          (PNP.TM.initConfig (linked body) (full (List.replicate m true) F)) k).state=.halted (verdict v) →
       ∃ T W,T≤((full (List.replicate m true) F).length+2)^e ∧
          Term (solverCode body m) F (commonDegree (List.replicate m true)) T
            (records (solverCode body m) F T) W ∧
          ((records (solverCode body m) F T).getD T
              (initial .decision (some (solverCode body m)) T)).state=
              if v then (solverCode body m).q else (solverCode body m).q+1 := by
  obtain ⟨e,he,hbound⟩:=affine_clock_bound d
  refine ⟨e,he,?_⟩
  intro m F k v hm hk hr
  let x:Bits:=List.replicate m true
  let raw:=full x F
  let A:=sourceCode body
  have hB:=hbound raw.length k hk
  have hp:=actual_physicalClock (linked body) raw k ((raw.length+2)^e) (verdict v) hr (by omega)
  have hsim:(FairProducer.iterate (step .decision (some A) raw)
      (initial .decision (some A) ((raw.length+2)^e)) (3*(raw.length+k+1))).state=
      ReverseClock1069.stopState A (verdict v):=by
    simpa [A,sourceCode] using hp
  obtain ⟨T,b,hfirst,hstate,hv⟩:=native_first_of_reached A raw e _ (sourceCode_legal body) hB (verdict v) hsim
  have hev:b=v:=by
    cases v <;> cases b <;> first | rfl | simp [verdict] at hv
  subst b
  have hn:=verdict_from_first A e raw T v (sourceCode_legal body) he hfirst hstate
  obtain ⟨V,hV⟩:=hn.1
  have hsmall:T≤(raw.length+2)^e:=((term_clock_exact _ _ _ _ _).mp ⟨V,hV⟩).2.2
  have hd':e≤x.length+2:=by simpa [x] using hm
  obtain ⟨W,ht⟩:=common_term_sim A x F e T (records A raw T) (sourceCode_legal body) hd' ⟨V,hV⟩
  have hh:=ATG.PaperII.BatchPrefixRuntime.terminal_state_exact A x F T (records A raw T) hV.2.1
  have hv':(((records A raw T).map (ATG.PaperII.BatchPrefixRuntime.embed A x)).getD T
      (initial .decision (some (solverCode body m)) T)).state=
          if v then (solverCode body m).q else (solverCode body m).q+1 :=by
    change (((records A raw T).map (ATG.PaperII.BatchPrefixRuntime.embed A x)).getD T
        (initial .decision (some (ATG.PaperII.BatchPrefixRuntime.code A x)) T)).state=
          if v then (ATG.PaperII.BatchPrefixRuntime.code A x).q else (ATG.PaperII.BatchPrefixRuntime.code A x).q+1
    rw [hh]
    rw [show ((records A raw T).getD T (initial .decision (some A) T)).state=
       (if v then A.q else A.q+1) from hstate]
    cases v <;> simp [solverCode,A,x]
  have eqZ:=CanonicalRecords.records_exact _ _ _ _ _ _ ht
  change (records A raw T).map (ATG.PaperII.BatchPrefixRuntime.embed A x)=
      records (solverCode body m) F T at eqZ
  rw [eqZ] at ht hv'
  exact ⟨T,W,hsmall,ht,hv'⟩

#print axioms bounded_linked_native
end
end ATG.PaperII.BatchPhysical2451
