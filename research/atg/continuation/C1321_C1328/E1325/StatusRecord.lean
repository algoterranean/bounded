import StatusSAT
import CanonicalDeadline
/-! Actual old native terminal/clock record adapter for E1317's complete
original-source status-aware SAT decision controller. -/
namespace ATG.PaperII.StatusRecord1325
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.CanonicalDeadline1284
open ATG.PaperII.CappedSourceResult1292 (sourceAt sourceFirst)
open ATG.PaperII.StatusSAT1317 (originalCode originalCode_legal original_ready report last_label verdict elapsed)
open ATG.PaperII.DynamicStages (checkReady checkOK CheckReport)
open ATG.PaperII.DynamicLCC (rawV)
open ATG.PaperII.GatedContinuation1317 (runs_first)
open ATG.PaperII.FiniteList (endAt Runs)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate_chain firstTerminal_exact)
open ATG.PaperII.StatusStrip1308 (sliceTime)

/-- The original actual source accumulator writes at most one output
bit per tick; this controls the candidate length without advice. -/
theorem source_length (H:Code) (x:Bits) (T t:Nat) (hH:Legal .search H):
    (sourceAt H x T t).output.length≤t:=
  (iterate_inv .search H x T t (serialize_exact _ _ hH)).2.2.2.2.2.2

/-- Explicit elapsed bound of the complete original status-aware
positive machine. Includes the physical flag tick, full normalization,
tag strip and (on YES) actual original native raw SAT verifier. -/
def statusBound (F:Bits) (t:Nat):Nat:=
  6*t+16+(1+F.length*(t+2)+t+F.length+4)

theorem original_report_bound (H:Code) (x F:Bits) (T t:Nat) (hH:Legal .search H):
    let c:=sourceAt H x T t
    let b:=decide (c.state=H.q)
    (report (PhysicalSourceFlag1300.flagged H) x F c.output T (t+1) b).ticks≤statusBound F t:=by
  intro c b
  have ha:c.output.length≤t:=source_length H x T t hH
  have hv:=DynamicVerifier.verifyTime_bound c.output F
  have hp:=Nat.mul_le_mul_left F.length (show c.output.length+2≤t+2 by omega)
  have hcond:(if b then DynamicVerifier.verifyTime c.output F else 0)≤DynamicVerifier.verifyTime c.output F:=by
    cases b <;> simp
  unfold report elapsed sliceTime statusBound
  simp only
  omega

/-- Convert a checked ready report to the exact original canonical old
native record and matching actual terminal verdict. This uses the
literal Term, not a new status predicate as substitute for evidence. -/
theorem ready_record (A:Code) (F:Bits) (T d:Nat) (r:CheckReport)
    (hA:Legal .decision A) (hReady:checkReady A F T r)
    (hBudget:r.ticks≤T) (hd:0<d) (hClock:r.ticks≤(F.length+2)^d):
    cutEvent A F T d=some r.ticks ∧
    checkPackedTrace .decision (markedCode .decision A) (mark F) r.ticks
      (traceWord A F r.ticks)=true ∧
    checkPackedClock (F.length+2) r.ticks d (clockWord (F.length+2) r.ticks d)=true ∧
    cutVerdict A F T d=some (decide (checkOK A r)):=by
  have hRun:=hReady.2.1
  have hEnd:A.q≤r.last.state:=by
    rcases hReady.2.2 with h|h
    · omega
    · have hstate:=h.1
      omega
  have hFirst:firstAt A F T=some r.ticks:=
    runs_first A F (initial .decision (some A) T) r.last r.ticks T
      hBudget hEnd hRun
  have he:cutEvent A F T d=some r.ticks:=by
    have hf:= (firstAt_exact_own_horizon A F T r.ticks hA).mp hFirst
    exact (cutEvent_exact A F T d r.ticks hA).mpr
      ⟨hBudget,(term_clock_exact _ _ _ _ _).mpr ⟨hd,hf.2,hClock⟩⟩
  have ⟨hTrace,hClockValid,hState⟩:=cutEvent_records A F T d r.ticks hA he
  have hlast:runAt A F T r.ticks=r.last:=by
    unfold runAt
    rw [iterate_chain]
    exact hRun.1
  have hStay:=terminal_stays A F T r.ticks T hBudget (by rw [hlast];exact hEnd)
  have hs:(runAt A F T T).state=r.last.state:=congrArg Config.state (hStay.trans hlast)
  refine ⟨he,hTrace,hClockValid,?_⟩
  simp [cutVerdict,he,hs,checkOK]

/-- The literal original checked SAT code, not the interpreter's
code: explicit sufficient physical horizon and declared inclusive
polynomial clock imply genuine checked packed old records and exact
old terminal verdict for the source-status-aware path. -/
theorem original_certified (H:Code) (x F:Bits) (T t d:Nat) (hH:Legal .search H)
    (hfirst:sourceFirst H x T=some t) (hT:t+1<T)
    (hCap:statusBound F t≤T) (hd:0<d) (hClock:statusBound F t≤(F.length+2)^d):
    let c:=sourceAt H x T t
    let b:=decide (c.state=H.q)
    let A:=originalCode H x
    let r:=report (PhysicalSourceFlag1300.flagged H) x F c.output T (t+1) b
    cutEvent A F T d=some r.ticks ∧
    checkPackedTrace .decision (markedCode .decision A) (mark F) r.ticks
      (traceWord A F r.ticks)=true ∧
    checkPackedClock (F.length+2) r.ticks d (clockWord (F.length+2) r.ticks d)=true ∧
    cutVerdict A F T d=some (b && rawV F c.output):=by
  intro c b A r
  have hA:Legal .decision A:=originalCode_legal H x hH
  have hReady:checkReady A F T r:=(original_ready H x F T t hH hfirst hT).1
  have hBound:r.ticks≤statusBound F t:=original_report_bound H x F T t hH
  obtain ⟨he,hTrace,hC,hV⟩:=ready_record A F T d r hA hReady
    (Nat.le_trans hBound hCap) hd (Nat.le_trans hBound hClock)
  refine ⟨he,hTrace,hC,?_⟩
  have hSpec:(checkOK A r ↔ c.state=H.q ∧ rawV F c.output=true):=
    (original_ready H x F T t hH hfirst hT).2
  have hbool:decide (checkOK A r)=(b && rawV F c.output):=by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Bool.and_eq_true]
    unfold b
    rw [decide_eq_true_eq]
    exact hSpec
  rwa [hbool] at hV

#print axioms source_length
#print axioms original_report_bound
#print axioms ready_record
#print axioms original_certified
end ATG.PaperII.StatusRecord1325
