import GatedContinuation
import PaperIIDynamicVerifier
import PaperIIDynamicPositive
import PhysicalSourceFlag
/-! Exact actual status-aware positive SAT verifier and its composition
with native normalized search. This uses the existing native raw SAT
verifier, not a freshly invented semantics or fixed test comparator. -/
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.StatusSAT1317
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.StatusStrip1308 (sliceTime cfg sym blank gate)
open ATG.PaperII.GatedContinuation1317
open ATG.PaperII.FiniteList (Runs run_inv inv_replace_state run_branch_then)
open ATG.PaperII.Comparator (branchCode)
open ATG.PaperII.DynamicStages (CheckReport checkReady checkOK)
open ATG.PaperII.DynamicLCC (rawV)

def code : Code := gated DynamicVerifier.code

def elapsed (a F:Bits) (b:Bool):Nat :=
  sliceTime a+(if b then DynamicVerifier.verifyTime a F else 0)

def verdict (a F:Bits) (b:Bool):Bool:=b && rawV F a

def last (a F:Bits) (T:Nat) (b:Bool):Config :=
  shiftConfig (if verdict a F b then code.q else code.q+1)
    (KeyMove.initialCfg a [] T)

theorem code_legal:Legal .decision code:=gated_legal _ DynamicVerifier.code_legal

theorem runtime_status (a F:Bits) (T:Nat) (b:Bool) (ha:a.length+1≤T):
    Runs code F (KeyMove.initialCfg (a++[b]) [] T) (elapsed a F b) (last a F T b):=by
  have htag:(a++[b]).length≤T:=by simp;omega
  rw [←cfg_key_zero _ _ htag]
  cases b
  · simpa [elapsed,verdict,last,code] using
      (reject_runs DynamicVerifier.code F a T DynamicVerifier.code_legal ha)
  · have hr:=DynamicVerifier.runtime_verifies a F T (by omega)
    rw [DynamicVerifier.terminal_layout] at hr
    have h:=accept_runs DynamicVerifier.code F a T _ _ DynamicVerifier.code_legal ha hr
    have he:shiftConfig gate.q
       (shiftConfig (if rawV F a then DynamicVerifier.code.q else DynamicVerifier.code.q+1)
       (KeyMove.initialCfg a [] T))=last a F T true:=by
      unfold last verdict code
      cases hv:rawV F a <;> simp [shiftConfig,gated_q,hv,show gate.q=5 from rfl,Nat.add_assoc]
    rw [he] at h
    simpa [elapsed,code] using h

theorem last_label (a F:Bits) (T:Nat) (b:Bool):
    (last a F T b).state=if verdict a F b then code.q else code.q+1:=by
  unfold last
  simp [shiftConfig,KeyMove.initialCfg,KeyMove.cfg]

/-- Outer actual controller: normalize the source output, run the
physical source-status tag gate, and only on true tag run the existing
actual SAT verifier on the stripped raw assignment. -/
def positiveCode (H:Code) (x:Bits):Code:=
  branchCode (NormalizedSearch.code H x) code 0 0

theorem positiveCode_legal (H:Code) (x:Bits) (hH:Legal .search H):
    Legal .decision (positiveCode H x):=
  FiniteList.branch_legal_wide _ _ _ _ (NormalizedSearch.code_legal H x hH)
    code_legal (Nat.zero_le _) (Nat.zero_le _)

def report (H:Code) (x F a:Bits) (T t:Nat) (b:Bool):CheckReport:=
  ⟨4*t+7+elapsed a F b,shiftConfig (NormalizedSearch.code H x).q (last a F T b),a,[]⟩

theorem report_verdict (H:Code) (x F a:Bits) (T t:Nat) (b:Bool):
    checkOK (positiveCode H x) (report H x F a T t b) ↔ verdict a F b=true:=by
  unfold checkOK report positiveCode
  change (NormalizedSearch.code H x).q+(last a F T b).state=
    (NormalizedSearch.code H x).q+code.q ↔ _
  rw [last_label]
  cases h:verdict a F b <;> simp [h]

/-- Exact original normalized source and real tagged output, followed
by the actual status-aware positive verifier. The tagged source output
must be one actually emitted by H, not extra advice supplied to this
compiler after inspecting the answer. -/
theorem positive_runs (H:Code) (x F a:Bits) (T t:Nat) (z:Config) (b:Bool)
    (hH:Legal .search H)
    (hr:NormalizedSearch.sourceRun H x (initial .search (some H) T) t z)
    (hstop:H.q≤z.state) (hT:t<T) (hOut:z.output=a++[b]):
    Runs (positiveCode H x) F (initial .decision (some (positiveCode H x)) T)
      (report H x F a T t b).ticks (report H x F a T t b).last:=by
  let G:=NormalizedSearch.code H x
  let s:=4*t+7
  let c:=initial .decision (some G) T
  let mid:=shiftConfig G.q (KeyMove.initialCfg (a++[b]) [] T)
  have hg:=NormalizedSearch.code_legal H x hH
  have hReady:=NormalizedCleanup.normalized_ready H x F T t z hH hr hstop hT
  have ha:a.length+1≤T:=by
    have hb:=Nat.le_trans (Nat.le_max_left _ _) hReady.2.1
    rw [hOut] at hb
    simpa using hb
  have hRun:Runs G F c s mid:=by
    change Runs G F c s (shiftConfig G.q (KeyMove.initialCfg (a++[b]) [] T))
    rw [←hOut]
    exact hReady.2.2
  have he:{mid with state:=0}=KeyMove.initialCfg (a++[b]) [] T:=by
    simp [mid,shiftConfig,KeyMove.initialCfg,KeyMove.cfg]
  have hi:PaperI.Native.Inv .decision (some G) F T 0 c:=initial_inv _ _ _ _
  have hm:=run_inv G F c mid T 0 s hg hi hRun
  have hInv:=inv_replace_state G code F T (0+s) 0 mid hm (Nat.zero_le _)
  have hStatus:Runs code F {mid with state:=0} (elapsed a F b) (last a F T b):=by
    rw [he]
    exact runtime_status a F T b ha
  have hComp:=run_branch_then G code F c mid (last a F T b)
    T 0 s (elapsed a F b) 0 0 0 hg code_legal hi
    (by dsimp [s];omega) hRun
    (Or.inl ⟨by simp [mid,shiftConfig,KeyMove.initialCfg,KeyMove.cfg],rfl⟩)
    hStatus hInv
  have hOrigin:initial .decision (some (positiveCode H x)) T=c:=
    FiniteList.same_origin _ _ T (positiveCode_legal H x hH) hg
  rw [hOrigin]
  exact hComp


theorem positive_ready (H:Code) (x F a:Bits) (T t:Nat) (z:Config) (b:Bool)
    (hH:Legal .search H)
    (hr:NormalizedSearch.sourceRun H x (initial .search (some H) T) t z)
    (hstop:H.q≤z.state) (hT:t<T) (hOut:z.output=a++[b]):
    checkReady (positiveCode H x) F T (report H x F a T t b):=by
  have hReady:=NormalizedCleanup.normalized_ready H x F T t z hH hr hstop hT
  have ha:a.length≤T:=by
    have hb:=Nat.le_trans (Nat.le_max_left _ _) hReady.2.1
    rw [hOut] at hb
    simp at hb
    omega
  refine ⟨?_,positive_runs H x F a T t z b hH hr hstop hT hOut,?_⟩
  · unfold report elapsed sliceTime
    simp
    omega
  · have hstate:(report H x F a T t b).last.state=
        if verdict a F b then (positiveCode H x).q else (positiveCode H x).q+1:=by
      unfold report positiveCode
      change (NormalizedSearch.code H x).q+(last a F T b).state=_
      rw [last_label]
      cases h:verdict a F b <;> simp [h,branchCode,Nat.add_assoc]
    cases h:verdict a F b
    · right
      refine ⟨by simpa [h] using hstate,by simpa [report,KeyMove.K] using ha,?_⟩
      unfold report last
      rw [h]
      change shiftConfig (NormalizedSearch.code H x).q
        (shiftConfig (if false then code.q else code.q+1) (KeyMove.initialCfg a [] T))=
          shiftConfig ((positiveCode H x).q+1) (KeyMove.initialCfg a [] T)
      simp [shiftConfig,positiveCode,branchCode,Nat.add_assoc]
    · left
      simpa [h] using hstate

/-- Full actual source-aware positive controller, for arbitrary original
legal search H. The status is physically appended by E1300, then
normalized, stripped and used to gate the actual original SAT verifier.
The source H itself does not need to supply a tagged output. -/
def originalCode (H:Code) (x:Bits):Code:=
  positiveCode (PhysicalSourceFlag1300.flagged H) x

theorem originalCode_legal (H:Code) (x:Bits) (hH:Legal .search H):
    Legal .decision (originalCode H x):=
  positiveCode_legal _ _ (PhysicalSourceFlag1300.flagged_legal H hH)

theorem original_ready (H:Code) (x F:Bits) (T t:Nat) (hH:Legal .search H)
    (hfirst:CappedSourceResult1292.sourceFirst H x T=some t)
    (hT:t+1<T):
    let c:=CappedSourceResult1292.sourceAt H x T t
    let b:=decide (c.state=H.q)
    let r:=report (PhysicalSourceFlag1300.flagged H) x F c.output T (t+1) b
    checkReady (originalCode H x) F T r ∧
      (checkOK (originalCode H x) r ↔ c.state=H.q ∧ rawV F c.output=true):=by
  intro c b r
  let J:=PhysicalSourceFlag1300.flagged H
  let z:=CappedSourceResult1292.sourceAt J x T (t+1)
  have hJ:=PhysicalSourceFlag1300.flagged_legal H hH
  obtain ⟨hf,hs⟩:=PhysicalSourceFlag1300.flag_first H x T t hH hfirst (by omega)
  have hF:PositiveNativeRecord1276.Standalone.firstTerminal
      (step .search (some J) x) J.q (initial .search (some J) T) T=some (t+1):=hf
  obtain ⟨hBound,hEnd,hLive⟩:= (PositiveNativeRecord1276.Standalone.firstTerminal_exact
      (step .search (some J) x) J.q (initial .search (some J) T) T (t+1)).mp hF
  have hz:NormalizedSearch.sourceRun J x (initial .search (some J) T) (t+1) z:=by
    unfold NormalizedSearch.sourceRun
    refine ⟨?_,?_⟩
    · rw [←PositiveNativeRecord1276.Standalone.iterate_chain]
      rfl
    · intro i hi
      rw [makeChain_getD_at _ _ _ _ _ (by omega),
        ←PositiveNativeRecord1276.Standalone.iterate_chain]
      exact hLive i hi
  have hstop:J.q≤z.state:=hEnd
  have hOut:z.output=c.output++[b]:=congrArg Config.output hs
  refine ⟨positive_ready J x F c.output T (t+1) z b hJ hz hstop hT hOut,?_⟩
  change checkOK (positiveCode J x) (report J x F c.output T (t+1) b) ↔ _
  rw [report_verdict]
  simp [verdict,b]


#print axioms positive_ready
#print axioms originalCode_legal
#print axioms original_ready

#print axioms runtime_status
#print axioms positiveCode_legal
#print axioms report_verdict
#print axioms positive_runs
end ATG.PaperII.StatusSAT1317
