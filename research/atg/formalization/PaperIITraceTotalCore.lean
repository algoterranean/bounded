import PaperIITraceSearchLaw
import PaperIITracePayloadExact
/-! A single actual native search routine emits every exact wire row of
an arbitrary fixed original decision/search machine at its fixed
unchanged source clock; the ordinary physical clock pays for all row
emission, genuine source edits, and actual frozen terminal padding. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceTotalCore
open PaperI.Native PCMSearchTwin TraceDispatch
open TracePlan (plan)
open TraceRowLaws (decisionPayload searchPayload)
open TraceChronology (payload)
open PCMFiveSector (Packed offset)
open PCMClockSplice (Good tape_good)
open PCMRight (tape)
open PCMSearchPhase (cfg2)
open PCMSimulatedPrefix (srcRun H D)
open PCMSearchBuffer (srun)
open ProducerTraceLayout (rowStream rowBits)
open Loader (Legal)
open PCMNormalizeSearch (TotalRaw baseRun)
open PCMCutoff (iter iter_add)

def outerDegree (q d:Nat):Nat:=2*d+q+26
variable (Bnd : ∀ q d n:Nat,
    let b:=n+2
    let L:=b^d
    let K:=q+2*n+65*L+190
    let T:=b^(outerDegree q d)
    offset 0 L 5≤T ∧ L<T ∧
      PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(K+40*L+153)+K+1≤T)
def streamed (R:Word→Nat→Nat→Word) (d:Nat) (X:Word):Word:=
  payload (R X ((X.length+2)^d)) ((X.length+2)^d+1)

include Bnd in
theorem total_of_rows (k:Kind) (P:PCMDecisionFull.Spec) (d:Nat) (R:Word→Nat→Nat→Word)
    (rowLaw:∀ X T L,
      let p:=plan k P d
      ∀ j≤L,∀ A:List Nat,∀ out:Word,
      Packed A 0 L (H (srcRun p.P X L j)) (D (srcRun p.P X L j))→
      TraceInputHead.Scratch A (offset 0 L 5) (X.length+1)→
      ∃ u≤P.q+2*X.length+65*L+190,
      iter (step .search (some (code (TraceDispatch.spec p))) X)
        (cfg2 p.M T (start p (srcRun p.P X L j).state) (srcRun p.P X L j).inputHead 0 (j+1) A (tape T L) out) u=
        cfg2 p.M T (start p (srcRun p.P X L j).state+p.W) (srcRun p.P X L j).inputHead
          0 (j+1) A (tape T L) (out++R X L j)):
    TotalRaw (streamed R d) := by
  let p:=plan k P d
  let e:=outerDegree P.q d
  refine ⟨spec p,e,by dsimp [e,outerDegree];omega,?_⟩
  intro X T hT
  let b:=X.length+2
  let L:=b^d
  let K:=P.q+2*X.length+65*L+190
  have hb:=Bnd P.q d X.length
  change offset 0 L 5≤b^e ∧ L<b^e ∧
      PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(K+40*L+153)+K+1≤b^e at hb
  obtain ⟨hcap,hL,hTime⟩:=hb
  have hT':b^e≤T:=hT
  obtain ⟨u,hu,hU⟩:=TracePlan.initial_run k P d X T (hcap.trans hT')
  obtain ⟨v,A,hv,hV⟩:=TraceChronology.final p X T L K (R X L) (hL.trans_le hT') (hcap.trans hT')
      (rowLaw X T L)
  have hRun:iter (step .search (some (code (spec p))) X) (initial .search (some (code (spec p))) T) (u+v)=
      cfg2 p.M T (Q p) (srcRun p.P X L L).inputHead 0 (L+1) A (tape T L) (payload (R X L) (L+1)):=by
    rw [iter_add,hU,hV]
  have hBase:baseRun (spec p) X T (u+v)=
      cfg2 p.M T (Q p) (srcRun p.P X L L).inputHead 0 (L+1) A (tape T L) (payload (R X L) (L+1)):=by
    rw [PCMTotalSerial.base_eq,←PCMTotalSerial.iter_eq]
    exact hRun
  refine ⟨u+v,?_,?_,?_⟩
  · change u+v≤b^e
    change u≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31) at hu
    omega
  · rw [hBase];cases p.M <;> rfl
  · rw [hBase];cases p.M <;> rfl

include Bnd in
theorem decision_total (P:PCMDecisionFull.Spec) (d:Nat):TotalRaw (streamed (decisionPayload P) d) := by
  apply total_of_rows Bnd .decision P d
  intro X T L p j hj A out pack scratch
  obtain ⟨u,hu,hRun⟩:=TraceRowLaws.decision_rowLaw P d X T L j hj A out pack scratch
  exact ⟨u,by omega,hRun⟩

include Bnd in
theorem search_total (P:Spec) (d:Nat):TotalRaw (streamed (searchPayload P) d) := by
  apply total_of_rows Bnd .search (PCMSearchBuffer.spec P) d
  intro X T L p j hj A out pack scratch
  obtain ⟨u,hu,hRun⟩:=TraceRowLaws.search_rowLaw P d X T L j hj A out pack scratch
  exact ⟨u,by change u≤P.q+2*X.length+65*L+190;omega,hRun⟩

theorem decision_stream (P:PCMDecisionFull.Spec) (d:Nat):
    streamed (decisionPayload P) d=rowStream .decision (PCMDecisionFull.code P) d := by
  funext X
  unfold streamed decisionPayload rowStream srcRun
  rw [TracePayloadExact.payload_makeChain (step .decision (some (PCMDecisionFull.code P)) X)
    (initial .decision (some (PCMDecisionFull.code P)) ((X.length+2)^d)) ((X.length+2)^d)
    (fun c=>rowBits (encodeWire .decision P.q X.length ((X.length+2)^d) c))]
  simp [List.flatMap_map,Function.comp_def]
  rfl

theorem search_stream (P:Spec) (d:Nat):
    streamed (searchPayload P) d=rowStream .search (code P) d := by
  funext X
  unfold streamed searchPayload rowStream srun
  rw [TracePayloadExact.payload_makeChain (step .search (some (code P)) X)
    (initial .search (some (code P)) ((X.length+2)^d)) ((X.length+2)^d)
    (fun c=>rowBits (encodeWire .search P.q X.length ((X.length+2)^d) c))]
  simp [List.flatMap_map,Function.comp_def]
  rfl

include Bnd in
theorem fixed_raw (k:Kind) (C:Code) (d:Nat) (hC:Legal k C):TotalRaw (rowStream k C d) := by
  cases k with
  | decision =>
    let P:=PCMFullDecode.decode C hC
    have h:=decision_total Bnd P d
    rw [decision_stream,PCMFullDecode.code_exact C hC] at h
    exact h
  | search =>
    let P:=PCMSearchDecode.decode C hC
    have h:=search_total Bnd P d
    rw [search_stream,PCMSearchDecode.code_exact C hC] at h
    exact h

include Bnd in
theorem fixedRows : ProducerTraceLayout.FixedRows := by
  intro k C d hC
  apply PCMTotalSerial.to_WRep
  have h:=PCMTotalSerial.append (rowStream k C d) (fun _=>mark [])
    (fixed_raw Bnd k C d hC) (ProducerBasic.const_total [])
  exact h

include Bnd in
theorem produce : ∀ r,PCMKernelClosure.WRep (PCMKernelClosure.makeKernel r):=
  ProducerTraceLayout.producer_from_rows (fixedRows Bnd)
#print axioms total_of_rows
#print axioms decision_total
#print axioms search_total
#print axioms decision_stream
#print axioms search_stream
#print axioms fixed_raw
#print axioms fixedRows
#print axioms produce
end ATG.PaperII.TraceTotalCore
