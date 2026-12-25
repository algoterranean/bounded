import PaperIISourceModel
import PaperIIFiniteFairIndices
/-! Canonical finite-list source reports and exact generator/positive
adequacy at the actual elected stage horizon. Only negative R readiness
and soundness remain hypotheses; no g/h output or termination oracle. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceStageAdequacy
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.SourceModel
open ATG.PaperII.DynamicStages ATG.PaperII.DynamicLCC
abbrev Bits := PaperI.Native.Bits

def stageOf (g h : Routine) (R : Code) (x : Bits) : Stage :=
  DynamicPositive.stage g.code h.code R x

def reportOf (g h : Routine) (x F : Bits) (T : Nat) (r : CheckReport) : StageReport :=
  ⟨⟨value g x,[],4*firstTime g x+7⟩,
    DynamicPositive.report h.code x F T (firstTime h x) (value h x),r⟩

def specOf (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport) : Spec :=
  (stageOf g h R x,reportOf g h x F T r)

theorem spec_legal (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport)
    (hR:Legal .decision R) : legalStage (specOf g h R x F T r).1 :=
  DynamicPositive.stage_legal _ _ _ _ g.legal h.legal hR

theorem key_exact (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport) :
    (specOf g h R x F T r).2.gen.key=value g x := rfl

theorem positive_exact (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport) :
    checkOK (specOf g h R x F T r).1.positive (specOf g h R x F T r).2.pos ↔
      rawV F (value h x)=true :=
  DynamicPositive.verdict _ _ _ _ _ _

theorem gen_ready (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport)
    (hT:firstTime g x<T) :
    ATG.PaperII.GeneratedList.ready (specOf g h R x F T r).1.generator F T
      (specOf g h R x F T r).2.gen := by
  change ATG.PaperII.GeneratedList.ready (NormalizedSearch.code g.code x) F T
    ⟨value g x,[],4*firstTime g x+7⟩
  rw [←actual_value g x T (by omega)]
  exact NormalizedCleanup.normalized_ready g.code x F T (firstTime g x) _
    g.legal (actual_sourceRun g x T (by omega)) (actual_stop g x T (by omega)) hT

theorem pos_ready (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport)
    (hT:firstTime h x<T) :
    checkReady (specOf g h R x F T r).1.positive F T (specOf g h R x F T r).2.pos := by
  change checkReady (DynamicPositive.code h.code x) F T
    (DynamicPositive.report h.code x F T (firstTime h x) (value h x))
  rw [←actual_value h x T (by omega)]
  exact DynamicPositive.ready h.code x F T (firstTime h x) _
    h.legal (actual_sourceRun h x T (by omega)) (actual_stop h x T (by omega)) hT

theorem candidate_exact (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport) :
    actualCandidate (specOf g h R x F T r) F=
      if value g x=F then
        if rawV F (value h x) then some true else if checkOK R r then some false else none
      else none := by
  unfold actualCandidate
  change (if value g x=F then if checkOK (DynamicPositive.code h.code x)
    (DynamicPositive.report h.code x F T (firstTime h x) (value h x)) then some true
    else if checkOK R r then some false else none else none)=_
  simp [DynamicPositive.verdict]

theorem own_gen_lt (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport) :
    firstTime g x<ownTime (specOf g h R x F T r) F := by
  unfold ownTime stageTime ATG.PaperII.GeneratedList.generatedTime
  change firstTime g x<4*firstTime g x+7+_+_
  omega

theorem own_pos_lt (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport)
    (he:value g x=F) :
    firstTime h x<ownTime (specOf g h R x F T r) F := by
  unfold ownTime stageTime
  change firstTime h x<_+(_+(if value g x=F then Ptime _ _ _ _ 0 else 0))
  rw [if_pos he]
  unfold Ptime
  have ht:(specOf g h R x F T r).2.pos.ticks=
      DynamicPositive.elapsed (value h x) F (firstTime h x) := rfl
  split <;> rw [ht] <;> unfold DynamicPositive.elapsed <;> omega


theorem horizon_ready (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport)
    (hT:ownTime (specOf g h R x F T r) F≤T)
    (hR:value g x=F→rawV F (value h x)≠true→checkReady R F T r) :
    readyStage (specOf g h R x F T r).1 (specOf g h R x F T r).2 F T := by
  refine ⟨gen_ready g h R x F T r (Nat.lt_of_lt_of_le (own_gen_lt g h R x F T r) hT),?_,?_⟩
  · intro hk
    exact pos_ready g h R x F T r (Nat.lt_of_lt_of_le (own_pos_lt g h R x F T r hk) hT)
  · intro hk hn
    exact hR hk (fun hv=>hn ((positive_exact g h R x F T r).mpr hv))

/-- The positive stage's actual visited overhead is bounded by a fixed
linear multiple of the true source times and queried input length.
Its reports are not a list of arbitrary supplied output bits. -/
theorem positive_ticks (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport) :
    (specOf g h R x F T r).2.pos.ticks≤4*firstTime h x+3*F.length+12 :=
  ATG.PaperII.DynamicAmortized.positive_linear (value h x) F (firstTime h x)

theorem generator_ticks (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport) :
    (specOf g h R x F T r).2.gen.ticks=4*firstTime g x+7 := rfl

/-- The only coordinate-model data needed from a negative report to
determine native control flow and elapsed time. Its physical arrays
may depend on the supplied tape horizon. -/
def reportShape (R : Code) (r s : CheckReport) : Prop :=
  r.ticks=s.ticks ∧ r.key=s.key ∧ r.old=s.old ∧ (checkOK R r ↔ checkOK R s)

theorem stage_time_stable (g h : Routine) (R : Code) (x F : Bits) (T S tail : Nat)
    (r s : CheckReport) (hn:reportShape R r s) :
    stageTime (specOf g h R x F T r).1.positive (specOf g h R x F T r).1.negative
        (specOf g h R x F T r).2.gen (specOf g h R x F T r).2.pos (specOf g h R x F T r).2.neg F tail =
    stageTime (specOf g h R x F S s).1.positive (specOf g h R x F S s).1.negative
        (specOf g h R x F S s).2.gen (specOf g h R x F S s).2.pos (specOf g h R x F S s).2.neg F tail := by
  unfold stageTime
  change ATG.PaperII.GeneratedList.generatedTime ⟨value g x,[],4*firstTime g x+7⟩ F+
    (matchCleanup ⟨value g x,[],4*firstTime g x+7⟩ F+
      (if value g x=F then Ptime (DynamicPositive.code h.code x) R
        (DynamicPositive.report h.code x F T (firstTime h x) (value h x)) r tail else tail))=_
  by_cases he:value g x=F
  · simp only [he,if_pos]
    unfold specOf reportOf stageOf DynamicPositive.stage
    simp only [he,if_pos]
    have hpT:=DynamicPositive.verdict h.code x F T (firstTime h x) (value h x)
    have hpS:=DynamicPositive.verdict h.code x F S (firstTime h x) (value h x)
    unfold Ptime
    by_cases hp:rawV F (value h x)=true
    · rw [if_pos (hpT.mpr hp),if_pos (hpS.mpr hp)]
      rfl
    · rw [if_neg (fun h=>hp (hpT.mp h)),if_neg (fun h=>hp (hpS.mp h))]
      obtain ⟨h1,h2,h3,h4⟩:=hn
      unfold Rtime
      simp only [DynamicPositive.report,h1,h2,h3]
      by_cases hr:checkOK R r
      · rw [if_pos hr,if_pos (h4.mp hr)]
      · rw [if_neg hr,if_neg (fun h=>hr (h4.mpr h))]
  · simp [specOf,reportOf,stageOf,he]

theorem own_neg_le (g h : Routine) (R : Code) (x F : Bits) (T : Nat) (r : CheckReport)
    (hk:value g x=F) (hp:rawV F (value h x)≠true) :
    r.ticks≤ownTime (specOf g h R x F T r) F := by
  unfold ownTime stageTime
  have he:(specOf g h R x F T r).2.gen.key=F:=hk
  rw [if_pos he]
  unfold Ptime
  rw [if_neg (fun hcheck=>hp ((positive_exact g h R x F T r).mp hcheck))]
  unfold Rtime
  change r.ticks≤_+(_+(_+(_+(if checkOK R r then r.ticks else r.ticks+_))))
  split <;> omega

structure Entry where
  g : Routine
  h : Routine
  R : Code
  legalR : Legal .decision R
  neg : Nat→CheckReport
  stable : ∀ T S,reportShape R (neg T) (neg S)

def entrySpec (e : Entry) (x F : Bits) (T : Nat) : Spec :=
  specOf e.g e.h e.R x F T (e.neg T)

def specs (es : List Entry) (x F : Bits) (T : Nat) : List Spec :=
  es.map (fun e=>entrySpec e x F T)

theorem specs_legal (es : List Entry) (x F : Bits) (T : Nat) :
    allLegal (specs es x F T) := by
  intro s hs
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp hs
  exact spec_legal e.g e.h e.R x F T _ e.legalR

theorem list_time_stable (es : List Entry) (x F : Bits) (T S : Nat) :
    listTime F (specs es x F T)=listTime F (specs es x F S) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold specs at *
    simp only [List.map_cons,listTime,ih]
    exact stage_time_stable e.g e.h e.R x F T S _ _ _ (e.stable T S)

theorem entry_own_le (s : Spec) (tail : List Spec) (F : Bits) :
    ownTime s F≤listTime F (s::tail) := by
  rw [listTime,stage_time_split]
  exact Nat.le_add_right _ _

theorem entry_tail_le (s : Spec) (tail : List Spec) (F : Bits)
    (h:wantContinue s F) : listTime F tail≤listTime F (s::tail) := by
  rw [listTime,stage_time_split,if_pos ((candidate_none s F).mpr h)]
  exact Nat.le_add_left _ _

/-- The invoked generator and positive checker automatically fit the
actual selected global horizon. Only the actual negative checker's
physical readiness at its invoked branch and horizon is assumed. -/
theorem list_ready (es : List Entry) (x F : Bits) (T : Nat)
    (hT:listTime F (specs es x F T)≤T)
    (hR:∀ e∈es,value e.g x=F→rawV F (value e.h x)≠true→
      (e.neg T).ticks≤T→checkReady e.R F T (e.neg T)) :
    visitedReady F T (specs es x F T) := by
  induction es with
  | nil => exact True.intro
  | cons e es ih =>
    change listTime F (entrySpec e x F T::specs es x F T)≤T at hT
    change visitedReady F T (entrySpec e x F T::specs es x F T)
    refine ⟨?_,?_⟩
    · apply horizon_ready e.g e.h e.R x F T (e.neg T)
        (Nat.le_trans (entry_own_le _ _ _) hT)
      intro hk hp
      exact hR e (by simp) hk hp
        (Nat.le_trans (own_neg_le e.g e.h e.R x F T (e.neg T) hk hp)
          (Nat.le_trans (entry_own_le _ _ _) hT))
    · intro hc
      exact ih (Nat.le_trans (entry_tail_le _ _ _ hc) hT) (fun a ha=>hR a (by simp [ha]))

def chosenTime (es : List Entry) (x F : Bits) := listTime F (specs es x F 0)

theorem chosen_time_exact (es : List Entry) (x F : Bits) :
    let T:=chosenTime es x F
    listTime F (specs es x F T)=T := by
  intro T
  exact list_time_stable es x F T 0

theorem chosen_ready (es : List Entry) (x F : Bits)
    (hR:∀ e∈es,let T:=chosenTime es x F
      value e.g x=F→rawV F (value e.h x)≠true→(e.neg T).ticks≤T→checkReady e.R F T (e.neg T)) :
    let T:=chosenTime es x F
    visitedReady F T (specs es x F T) := by
  intro T
  exact list_ready es x F T (Nat.le_of_eq (chosen_time_exact es x F)) hR

#print axioms stage_time_stable
#print axioms own_neg_le
#print axioms specs_legal
#print axioms list_time_stable
#print axioms entry_own_le
#print axioms entry_tail_le
#print axioms list_ready
#print axioms chosen_time_exact
#print axioms chosen_ready

#print axioms spec_legal
#print axioms key_exact
#print axioms positive_exact
#print axioms gen_ready
#print axioms pos_ready
#print axioms candidate_exact
#print axioms own_gen_lt
#print axioms own_pos_lt
#print axioms horizon_ready
#print axioms positive_ticks
#print axioms generator_ticks
end ATG.PaperII.SourceStageAdequacy
