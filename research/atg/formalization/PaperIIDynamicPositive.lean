import PaperIIDynamicVerifier
/-! Actual normalized h(x) generation followed by the constant dynamic
raw verifier. Construction depends only on the source description and
literal virtual x; the actual certificate appears only at runtime. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.DynamicPositive
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteList
open ATG.PaperII.DynamicStages ATG.PaperII.DynamicLCC
abbrev Bits := PaperI.Native.Bits

def code (H : Code) (x : Bits) : Code :=
  ATG.PaperII.Comparator.branchCode (NormalizedSearch.code H x) DynamicVerifier.code 0 0

def elapsed (a F : Bits) (t : Nat) := 4*t+7+DynamicVerifier.verifyTime a F

def report (H : Code) (x F : Bits) (T t : Nat) (a : Bits) : CheckReport :=
  ⟨elapsed a F t,
    shiftConfig (NormalizedSearch.code H x).q
      (DynamicVerifier.cfg a T (DynamicVerifier.terminal (rawV F a)) 0 0 false),a,[]⟩

theorem code_legal (H : Code) (x : Bits) (hH:Legal .search H) : Legal .decision (code H x) :=
  branch_legal_wide _ _ _ _ (NormalizedSearch.code_legal H x hH) DynamicVerifier.code_legal
    (Nat.zero_le _) (Nat.zero_le _)

theorem code_q (H : Code) (x : Bits) :
    (code H x).q=H.q*(x.length+2)+6+DynamicVerifier.Q := by
  unfold code ATG.PaperII.Comparator.branchCode
  rw [DynamicVerifier.code_q]
  change NormalizedSearch.q H x+DynamicVerifier.Q=_
  unfold NormalizedSearch.q NormalizedSearch.base NormalizedSearch.W
  omega

theorem actual_runs (H : Code) (x F : Bits) (T t : Nat) (z : Config)
    (hH:Legal .search H)
    (hr:NormalizedSearch.sourceRun H x (initial .search (some H) T) t z)
    (hstop:H.q≤z.state) (hT:t<T) :
    Runs (code H x) F (initial .decision (some (code H x)) T)
      (elapsed z.output F t) (report H x F T t z.output).last := by
  let G:=NormalizedSearch.code H x
  let a:=z.output
  let s:=4*t+7
  let c:=initial .decision (some G) T
  let mid:=shiftConfig G.q (ATG.PaperII.KeyMove.initialCfg a [] T)
  have hg:=NormalizedSearch.code_legal H x hH
  have hd:=DynamicVerifier.code_legal
  have hgReady:=NormalizedCleanup.normalized_ready H x F T t z hH hr hstop hT
  have ha:a.length≤T:=Nat.le_trans (Nat.le_max_left _ _) hgReady.2.1
  have hRun:Runs G F c s mid:=hgReady.2.2
  have hv:=DynamicVerifier.runtime_verifies a F T ha
  have he:{mid with state:=0}=ATG.PaperII.KeyMove.initialCfg a [] T := by
    simp [mid,shiftConfig,ATG.PaperII.KeyMove.initialCfg,ATG.PaperII.KeyMove.cfg]
  have hi:PaperI.Native.Inv .decision (some G) F T 0 c:=initial_inv _ _ _ _
  have hmid:=run_inv G F c mid T 0 s hg hi hRun
  have hiB:PaperI.Native.Inv .decision (some DynamicVerifier.code) F T (0+s)
      {mid with state:=0}:=inv_replace_state G DynamicVerifier.code F T _ 0 mid hmid (Nat.zero_le _)
  have hD:Runs DynamicVerifier.code F {mid with state:=0}
      (DynamicVerifier.verifyTime a F) (DynamicVerifier.cfg a T (DynamicVerifier.terminal (rawV F a)) 0 0 false):=by
    rw [he]; exact hv
  have hcomp:=run_branch_then G DynamicVerifier.code F c mid
      (DynamicVerifier.cfg a T (DynamicVerifier.terminal (rawV F a)) 0 0 false)
      T 0 s (DynamicVerifier.verifyTime a F) 0 0 0 hg hd hi
      (by dsimp [s]; omega) hRun
      (Or.inl ⟨by simp [mid,shiftConfig,ATG.PaperII.KeyMove.initialCfg,ATG.PaperII.KeyMove.cfg],rfl⟩)
      hD hiB
  have hOrigin:initial .decision (some (code H x)) T=c :=
    same_origin _ _ T (code_legal H x hH) hg
  rw [hOrigin]
  exact hcomp

theorem ready (H : Code) (x F : Bits) (T t : Nat) (z : Config)
    (hH:Legal .search H)
    (hr:NormalizedSearch.sourceRun H x (initial .search (some H) T) t z)
    (hstop:H.q≤z.state) (hT:t<T) :
    checkReady (code H x) F T (report H x F T t z.output) := by
  have hgReady:=NormalizedCleanup.normalized_ready H x F T t z hH hr hstop hT
  refine ⟨by unfold report elapsed; simp; omega,actual_runs H x F T t z hH hr hstop hT,?_⟩
  have hLayout:=DynamicVerifier.terminal_layout z.output T (rawV F z.output)
  cases hv:rawV F z.output with
  | true =>
    left
    simp only [report,hv]
    rw [hv] at hLayout
    change (shiftConfig (NormalizedSearch.code H x).q (DynamicVerifier.cfg z.output T (DynamicVerifier.terminal true) 0 0 false)).state=(code H x).q
    rw [hLayout]
    simp [code,ATG.PaperII.Comparator.branchCode,shiftConfig,ATG.PaperII.KeyMove.initialCfg,ATG.PaperII.KeyMove.cfg]
  | false =>
    right
    rw [hv] at hLayout
    refine ⟨?_,hgReady.2.1,?_⟩
    · simp only [report,hv]
      change (shiftConfig (NormalizedSearch.code H x).q (DynamicVerifier.cfg z.output T (DynamicVerifier.terminal false) 0 0 false)).state=(code H x).q+1
      rw [hLayout]
      simp [code,ATG.PaperII.Comparator.branchCode,shiftConfig,ATG.PaperII.KeyMove.initialCfg,ATG.PaperII.KeyMove.cfg,Nat.add_assoc]
    · simp only [report,hv]
      change shiftConfig (NormalizedSearch.code H x).q (DynamicVerifier.cfg z.output T (DynamicVerifier.terminal false) 0 0 false)=_
      rw [hLayout]
      simp [shiftConfig,code,ATG.PaperII.Comparator.branchCode,Nat.add_assoc]

theorem verdict (H : Code) (x F : Bits) (T t : Nat) (a : Bits) :
    checkOK (code H x) (report H x F T t a) ↔ rawV F a=true := by
  unfold checkOK report
  simp [shiftConfig,DynamicVerifier.cfg,DynamicVerifier.terminal,code,ATG.PaperII.Comparator.branchCode,
    DynamicVerifier.code_q]

theorem elapsed_bound (a F : Bits) (t : Nat) (ha:a.length≤t) :
    elapsed a F t≤4*t+7+(1+F.length*(t+2)+t+F.length+4) := by
  have hv:=DynamicVerifier.verifyTime_bound a F
  have hp:=Nat.mul_le_mul_left F.length (show a.length+2≤t+2 by omega)
  unfold elapsed
  omega

/-- Positive stage exact theorem: the code has no literal assignment and
is independent of the actual generated output or the query. -/
theorem positive_compilation (H : Code) (x F : Bits) (T t : Nat) (z : Config)
    (hH:Legal .search H)
    (hr:NormalizedSearch.sourceRun H x (initial .search (some H) T) t z)
    (hstop:H.q≤z.state) (hT:t<T) :
    Legal .decision (code H x) ∧
    checkReady (code H x) F T (report H x F T t z.output) ∧
    (checkOK (code H x) (report H x F T t z.output) ↔ rawV F z.output=true) ∧
    (report H x F T t z.output).ticks≤4*t+7+(1+F.length*(t+2)+t+F.length+4) := by
  have hi:=(NormalizedCleanup.actual_source_bounds H x T t z hH hr).1
  exact ⟨code_legal H x hH,ready H x F T t z hH hr hstop hT,
    verdict H x F T t z.output,elapsed_bound z.output F t hi.2.2.2.2.2.2⟩

/-- Concrete two generated source computations in a candidate stage.
Neither g(x) nor h(x) is evaluated during construction. Only the remaining
arbitrary negative relation has a separately supplied native routine. -/
def stage (G H R : Code) (x : Bits) : Stage :=
  ⟨NormalizedSearch.code G x,code H x,R⟩

def stageReport (H : Code) (x F : Bits) (T tg th : Nat) (zg zh : Config) (r : CheckReport) : StageReport :=
  ⟨⟨zg.output,[],4*tg+7⟩,report H x F T th zh.output,r⟩

theorem stage_legal (G H R : Code) (x : Bits)
    (hg:Legal .search G) (hh:Legal .search H) (hR:Legal .decision R) :
    legalStage (stage G H R x) :=
  ⟨NormalizedSearch.code_legal G x hg,code_legal H x hh,hR⟩

theorem stage_ready (G H R : Code) (x F : Bits) (T tg th : Nat)
    (zg zh : Config) (r : CheckReport) (hg:Legal .search G) (hh:Legal .search H)
    (hG:NormalizedSearch.sourceRun G x (initial .search (some G) T) tg zg)
    (hgstop:G.q≤zg.state) (hgT:tg<T)
    (hH:zg.output=F→NormalizedSearch.sourceRun H x (initial .search (some H) T) th zh)
    (hhstop:zg.output=F→H.q≤zh.state) (hhT:zg.output=F→th<T)
    (hR:zg.output=F→rawV F zh.output≠true→checkReady R F T r) :
    readyStage (stage G H R x) (stageReport H x F T tg th zg zh r) F T := by
  refine ⟨NormalizedCleanup.normalized_ready G x F T tg zg hg hG hgstop hgT,?_,?_⟩
  · intro hk
    exact ready H x F T th zh hh (hH hk) (hhstop hk) (hhT hk)
  · intro hk hn
    apply hR hk
    intro h
    exact hn ((verdict H x F T th zh.output).mpr h)

theorem candidate_exact (G H R : Code) (x F : Bits) (T tg th : Nat)
    (zg zh : Config) (r : CheckReport) :
    actualCandidate (stage G H R x,stageReport H x F T tg th zg zh r) F =
      if zg.output=F then if rawV F zh.output then some true
        else if checkOK R r then some false else none else none := by
  unfold actualCandidate
  change (if zg.output=F then if checkOK (code H x) (report H x F T th zh.output) then some true
    else if checkOK R r then some false else none else none)=_
  by_cases he:zg.output=F
  · rw [if_pos he,if_pos he]
    simp [verdict H x F T th zh.output]
  · rw [if_neg he,if_neg he]

/-- The dynamic generated-certificate positive subroutine's code is
fixed before the candidate source computation occurs. Both source
controllers and the remaining negative routine contribute additively. -/
theorem stage_states (G H R : Code) (x : Bits) :
    (stage G H R x).generator.q+(stage G H R x).positive.q+(stage G H R x).negative.q+25=
      G.q*(x.length+2)+H.q*(x.length+2)+DynamicVerifier.Q+R.q+37 := by
  change NormalizedSearch.q G x+(code H x).q+R.q+25=_
  rw [code_q]
  unfold NormalizedSearch.q NormalizedSearch.base NormalizedSearch.W
  omega

#print axioms stage_legal
#print axioms stage_ready
#print axioms candidate_exact
#print axioms stage_states

#print axioms code_legal
#print axioms code_q
#print axioms actual_runs
#print axioms ready
#print axioms verdict
#print axioms elapsed_bound
#print axioms positive_compilation
end ATG.PaperII.DynamicPositive
