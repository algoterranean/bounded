import PhysicalCost
namespace ATG.PaperII.BatchPhysical2451
open PaperI.Native Loader
open ATG.PaperII.ReverseActual1069 (actual_physicalClock)
open ReverseClock1069 (native_first_of_reached)
open StandardNativeDecision (verdict_from_first lastState)
open CanonicalRecords (records)
open SaturatedSourceHull (NativeVerdict)
open ATG.PaperII.BatchPrefixRuntime (full full_length K commonDegree common_term_sim specialized_literal_packet)
open PNP.TM (TM)
open ATG.AdviceNative2431 (PolyMag)
open PCMEnum (Routine)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option maxHeartbeats 1000000

/-- Single actual ordinary linked program compiled into one fixed native
table by the already verified reverse physical compiler. -/
def sourceCode {n:Nat}(body:TM n):Code:=
  PCMDecisionFull.code (ConventionalNativeController.spec (linked body))

theorem sourceCode_legal {n:Nat}(body:TM n):Legal .decision (sourceCode body):=
  PCMDecisionFull.code_legal _

/-- Only the unary seed is specialized; original raw query remains on
physical read-only input. No generation output is computed offline. -/
def solverCode {n:Nat}(body:TM n)(m:Nat):Code:=
  ATG.PaperII.BatchPrefixRuntime.code (sourceCode body) (List.replicate m true)

theorem solverCode_legal {n:Nat}(body:TM n)(m:Nat):
    Legal .decision (solverCode body m):=
  ATG.PaperII.BatchPrefixRuntime.code_legal _ _ (sourceCode_legal body)

theorem affine_clock_bound (d:Nat):
    ∃ e,0<e ∧ ∀ n k,k≤(n+2)^d→3*(n+k+1)≤(n+2)^e:=by
  have hN:PolyMag (fun n:Nat=>n+1):=⟨1,fun n=>by simp⟩
  have hK:PolyMag (fun n:Nat=>(n+2)^d):=⟨d,fun _=>Nat.le_refl _⟩
  obtain ⟨e,he⟩:=(PolyMag.constant 3).mul (hN.add hK)
  refine ⟨e+1,by omega,?_⟩
  intro n k hk
  calc
    3*(n+k+1)≤3*(n+1+(n+2)^d):=Nat.mul_le_mul_left _ (by omega)
    _≤(n+2)^e:=he n
    _≤(n+2)^(e+1):=Nat.pow_le_pow_right (by omega) (by omega)

/-- Pointwise full actual first terminal chronology on the physical
ordinary-to-native compiled fixed controller, not the per-stage
certificates of RuntimeResources. Handles arbitrary finite source run. -/
theorem source_term_of_linked_halt {n:Nat}(body:TM n)(d:Nat)(raw:Bits)
    (k:Nat)(b:Bool)(hk:k≤(raw.length+2)^d)
    (h:(PNP.TM.steps (linked body) (PNP.TM.initConfig (linked body) raw) k).state=.halted (verdict b)):
    ∃ e T Z W,0<e ∧ Term (sourceCode body) raw e T Z W ∧
      (Z.getD T (initial .decision (some (sourceCode body)) T)).state=
        if b then (sourceCode body).q else (sourceCode body).q+1 := by
  obtain ⟨e,he,hbound⟩:=affine_clock_bound d
  let A:=sourceCode body
  have hB:=hbound raw.length k hk
  have hsim:=actual_physicalClock (linked body) raw k ((raw.length+2)^e) (verdict b) h (by omega)
  have hsim' : (FairProducer.iterate (step .decision (some A) raw)
        (initial .decision (some A) ((raw.length+2)^e)) (3*(raw.length+k+1))).state=
      ReverseClock1069.stopState A (verdict b):=by
    simpa [A,sourceCode] using hsim
  obtain ⟨T,v,hfirst,hstate,hv⟩:=native_first_of_reached A raw e _ (sourceCode_legal body) hB (verdict b) hsim'
  have hev:v=b:=by
    cases b <;> cases v <;> first | rfl | simp [verdict] at hv
  subst v
  have hn:=verdict_from_first A e raw T b (sourceCode_legal body) he hfirst hstate
  obtain ⟨W,ht⟩:=hn.1
  exact ⟨e,T,records A raw T,W,he,ht,hstate⟩

/-- Common internal clock and literal packed histories from an actual
ordinary controller run. The supplied d is an exterior degree; the
actual code and common degree depend on seed, not on input or stage. -/
theorem fixed_prefix_native {n:Nat}(body:TM n)(r:Routine)(C a:Nat)
    (hb:BodyContract body r (stageBudget r C a))(i j:Nat):
    ∃ M,∀ m F row,m≥M→(RawParser.parse (mark F)).isSome=true→
      guardStage r m F (i,j)=some row →
      ∃ v T Z W,guardedRuntime r m F (schedule m)=some v ∧
        Term (solverCode body m) F (commonDegree (List.replicate m true)) T Z W ∧
        (Z.getD T (initial .decision (some (solverCode body m)) T)).state=
          if v.2.bit then (solverCode body m).q else (solverCode body m).q+1 := by
  obtain ⟨d,hd⟩:=fixed_covered_run body r C a hb i j
  obtain ⟨e,he,hbound⟩:=affine_clock_bound d
  refine ⟨max (max i j+1) e,?_⟩
  intro m F row hm hlegal hstage
  have hi:i<m:=by have:=Nat.le_max_left i j;have:=Nat.le_max_left (max i j+1) e;omega
  have hj:j<m:=by have:=Nat.le_max_right i j;have:=Nat.le_max_left (max i j+1) e;omega
  have he':e≤m+2:=by have:=Nat.le_max_right (max i j+1) e;omega
  obtain ⟨v,k,hv,hk,hr⟩:=hd m F row hi hj hlegal hstage
  let x:Bits:=List.replicate m true
  let raw:=full x F
  let A:=sourceCode body
  have hB:=hbound raw.length k hk
  have hp:=actual_physicalClock (linked body) raw k ((raw.length+2)^e) (verdict v.2.bit) hr (by omega)
  have hsim : (FairProducer.iterate (step .decision (some A) raw)
        (initial .decision (some A) ((raw.length+2)^e)) (3*(raw.length+k+1))).state=
      ReverseClock1069.stopState A (verdict v.2.bit):=by
    simpa [A,sourceCode] using hp
  obtain ⟨T,b,hfirst,hstate,hb'⟩:=native_first_of_reached A raw e _ (sourceCode_legal body) hB
    (verdict v.2.bit) hsim
  have hev:b=v.2.bit:=by
    cases hh:v.2.bit <;> cases b <;> first | rfl | simp [verdict,hh] at hb'
  subst b
  have hn:=verdict_from_first A e raw T v.2.bit (sourceCode_legal body) he hfirst hstate
  have hd':e≤x.length+2:=by simp [x];exact he'
  obtain ⟨W,ht⟩:=common_term_sim A x F e T (records A raw T) (sourceCode_legal body) hd' hn.1
  obtain ⟨V,hV⟩:=hn.1
  have hh:=ATG.PaperII.BatchPrefixRuntime.terminal_state_exact A x F T (records A raw T) hV.2.1
  have hv' : (((records A raw T).map (ATG.PaperII.BatchPrefixRuntime.embed A x)).getD T
    (initial .decision (some (solverCode body m)) T)).state =
      if v.2.bit then (solverCode body m).q else (solverCode body m).q+1 := by
    change (((records A raw T).map (ATG.PaperII.BatchPrefixRuntime.embed A x)).getD T
      (initial .decision (some (ATG.PaperII.BatchPrefixRuntime.code A x)) T)).state =
      if v.2.bit then (ATG.PaperII.BatchPrefixRuntime.code A x).q else (ATG.PaperII.BatchPrefixRuntime.code A x).q+1
    rw [hh]
    rw [show ((records A raw T).getD T (initial .decision (some A) T)).state=
      (if v.2.bit then A.q else A.q+1) from hstate]
    cases v.2.bit <;> simp [A,x]
  exact ⟨v,T,_,W,hv,ht,hv'⟩

/-- Early malformed physical path. No high-degree fair-stage fallback is
needed; a polynomial parser branch yields the rejecting native history. -/
theorem malformed_native {n:Nat}(body:TM n)(C d:Nat)
    (hm:MalformedContract body C d):
    ∃ M,∀ m F,m≥M→(RawParser.parse (mark F)).isSome=false →
      ∃ T Z W,Term (solverCode body m) F (commonDegree (List.replicate m true)) T Z W ∧
        (Z.getD T (initial .decision (some (solverCode body m)) T)).state=(solverCode body m).q+1 := by
  have hp:PolyMag (fun n:Nat=>C*(n+2)^d+C+1):=
    (((PolyMag.constant C).mul (show PolyMag (fun n:Nat=>(n+2)^d) from ⟨d,fun _=>Nat.le_refl _⟩)).add
      (PolyMag.constant C)).add (PolyMag.constant 1)
  obtain ⟨D,hD⟩:=hp
  obtain ⟨e,he,hbound⟩:=affine_clock_bound D
  refine ⟨e,?_⟩
  intro m F hm0 hF
  obtain ⟨k,hk,hr⟩:=linked_malformed body C d hm m F hF
  let x:Bits:=List.replicate m true
  let raw:=full x F
  let A:=sourceCode body
  have hlen:raw.length=m+F.length+1:=by unfold raw;rw [full_length];simp [K,x];omega
  have hk':k≤(raw.length+2)^D:=by
    have hh:=hD (m+F.length)
    have hm':(m+F.length+2)^D≤(raw.length+2)^D:=Nat.pow_le_pow_left (by omega) _
    exact hk.trans (hh.trans hm')
  have hB:=hbound raw.length k hk'
  have hp:=actual_physicalClock (linked body) raw k ((raw.length+2)^e) .reject hr (by omega)
  have hsim : (FairProducer.iterate (step .decision (some A) raw)
        (initial .decision (some A) ((raw.length+2)^e)) (3*(raw.length+k+1))).state=
      ReverseClock1069.stopState A .reject:=by simpa [A,sourceCode] using hp
  obtain ⟨T,b,hfirst,hstate,hb'⟩:=native_first_of_reached A raw e _ (sourceCode_legal body) hB .reject hsim
  have hfalse:b=false:=by cases b <;> simp_all
  subst b
  have hn:=verdict_from_first A e raw T false (sourceCode_legal body) he hfirst hstate
  have hd':e≤x.length+2:=by simp [x];omega
  obtain ⟨W,ht⟩:=common_term_sim A x F e T (records A raw T) (sourceCode_legal body) hd' hn.1
  obtain ⟨V,hV⟩:=hn.1
  have hh:=ATG.PaperII.BatchPrefixRuntime.terminal_state_exact A x F T (records A raw T) hV.2.1
  refine ⟨T,_,W,ht,?_⟩
  change (((records A raw T).map (ATG.PaperII.BatchPrefixRuntime.embed A x)).getD T
    (initial .decision (some (ATG.PaperII.BatchPrefixRuntime.code A x)) T)).state =
      (ATG.PaperII.BatchPrefixRuntime.code A x).q+1
  rw [hh]
  rw [show ((records A raw T).getD T (initial .decision (some A) T)).state=A.q+1 from hstate]
  simp

#print axioms malformed_native
#print axioms sourceCode_legal
#print axioms solverCode_legal
#print axioms affine_clock_bound
#print axioms source_term_of_linked_halt
#print axioms fixed_prefix_native
end
end ATG.PaperII.BatchPhysical2451
