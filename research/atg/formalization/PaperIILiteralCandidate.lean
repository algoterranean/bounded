import PaperIILiteralGenerator
/-! Concrete stage compiler for already represented candidate data.
The raw verifier is truly compiled. The negative checker is a genuine
source native program with literal input specialized into its states.
A negative reply is never a label supplied to the constructor. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.LiteralCandidate
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.DynamicStages ATG.PaperII.DynamicLCC
abbrev Bits := PaperI.Native.Bits

structure Data where
  key : Bits
  witness : Bits
  negativeInput : Bits
  negativeSource : Code

def stage (d : Data) : Stage :=
  ⟨LiteralGenerator.code d.key,LiteralVerifier.code d.witness,
    FixedInput.code d.negativeSource d.negativeInput⟩

def report (d : Data) (F : Bits) (T : Nat) (r : CheckReport) : StageReport :=
  ⟨⟨d.key,[],2*d.key.length+1⟩,LiteralVerifier.report d.witness F T,
    FixedInput.checkReport d.negativeSource d.negativeInput r⟩

def spec (d : Data) (F : Bits) (T : Nat) (r : CheckReport) : Spec :=
  (stage d,report d F T r)

theorem stage_legal (d : Data) (h : Legal .decision d.negativeSource) : legalStage (stage d) :=
  ⟨LiteralGenerator.code_legal _,LiteralVerifier.code_legal _,FixedInput.code_legal _ _ h⟩

theorem stage_ready (d : Data) (F : Bits) (T : Nat) (r : CheckReport)
    (h : Legal .decision d.negativeSource) (hT:d.key.length≤T)
    (hr:d.key=F→rawV F d.witness≠true→checkReady d.negativeSource d.negativeInput T r) :
    readyStage (stage d) (report d F T r) F T := by
  refine ⟨LiteralGenerator.ready_literal d.key F T hT,fun _=>LiteralVerifier.report_ready _ _ _,?_⟩
  intro hk hn
  have hv:rawV F d.witness≠true := fun hv=>hn ((LiteralVerifier.positive_compilation d.witness F T).2.2.1.mpr hv)
  exact (FixedInput.checker_specializes _ _ F T r h (hr hk hv)).1

theorem positive_exact (d : Data) (F : Bits) (T : Nat) (r : CheckReport) :
    checkOK (stage d).positive (report d F T r).pos ↔ rawV F d.witness=true :=
  (LiteralVerifier.positive_compilation d.witness F T).2.2.1

theorem negative_exact (d : Data) (F : Bits) (T : Nat) (r : CheckReport)
    (h : Legal .decision d.negativeSource)
    (hr:checkReady d.negativeSource d.negativeInput T r) :
    checkOK (stage d).negative (report d F T r).neg ↔ checkOK d.negativeSource r :=
  (FixedInput.checker_specializes _ _ F T r h hr).2

/-- Exact true first success condition. The negative label is determined
by the actual source report, with readiness required only on a visited
negative branch. -/
theorem candidate_exact (d : Data) (F : Bits) (T : Nat) (r : CheckReport)
    (h : Legal .decision d.negativeSource)
    (hr:d.key=F→rawV F d.witness≠true→checkReady d.negativeSource d.negativeInput T r) :
    actualCandidate (spec d F T r) F=
      (if d.key=F then if rawV F d.witness=true then some true
        else if checkOK d.negativeSource r then some false else none else none) := by
  unfold actualCandidate
  change (if d.key=F then if checkOK (stage d).positive (report d F T r).pos then some true
    else if checkOK (stage d).negative (report d F T r).neg then some false else none else none)=_
  by_cases hk:d.key=F
  · rw [if_pos hk,if_pos hk]
    by_cases hp:rawV F d.witness=true
    · rw [if_pos hp,if_pos ((positive_exact d F T r).mpr hp)]
    · rw [if_neg hp,if_neg (fun h=>hp ((positive_exact d F T r).mp h))]
      by_cases hn:checkOK d.negativeSource r
      · rw [if_pos hn,if_pos ((negative_exact d F T r h (hr hk hp)).mpr hn)]
      · rw [if_neg hn,if_neg (fun hneg=>hn ((negative_exact d F T r h (hr hk hp)).mp hneg))]
  · rw [if_neg hk,if_neg hk]

/-- Exact additive state count of an arbitrary variable list of literal
data/native source pairs, without using any of the reports or result bits. -/
def stageBudget (d : Data) : Nat :=
  (2*d.key.length+1)+(140*(d.witness.length+1)+3)+
    d.negativeSource.q*(d.negativeInput.length+2)+25

def budget (ds : List Data) : Nat := 1+(ds.map stageBudget).sum

theorem stage_budget (d : Data) :
    (stage d).generator.q+(stage d).positive.q+(stage d).negative.q+25=stageBudget d := rfl

theorem portfolio_states (b : Bool) (ds : List Data) :
    (compiled b (ds.map stage)).q=budget ds := by
  rw [states_exact]
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,stateBudget,budget,List.sum_cons] at *
    rw [stage_budget]
    omega

theorem portfolio_legal (b : Bool) (ds : List Data)
    (hl:∀ d∈ds,Legal .decision d.negativeSource) :
    Legal .decision (compiled b (ds.map stage)) := by
  induction ds with
  | nil => exact ATG.PaperII.FiniteList.terminalCode_legal b
  | cons d ds ih =>
    have h:=stage_legal d (hl d (by simp))
    exact dynamicStage_legal _ _ _ _ h.1 h.2.1 h.2.2
      (ih (fun a ha=>hl a (by simp [ha])))

theorem portfolio_size (b : Bool) (ds : List Data)
    (hl:∀ d∈ds,Legal .decision d.negativeSource) :
    (markedCode .decision (compiled b (ds.map stage))).length ≤
      budget ds+2+972*budget ds*(budget ds+24) := by
  rw [serialize_length _ _ (portfolio_legal b ds hl),portfolio_states,decision_scans,rowWidth]
  have hw:width (budget ds)≤budget ds+2 := by
    have := Nat.log2_le_self (budget ds+1); unfold width; omega
  change budget ds+2+budget ds*972*(width (budget ds)+22)≤_
  rw [Nat.mul_comm (budget ds) 972]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- A concrete budget in the total size of literal data, including the
source code state counts. No exponent depends on the list length. -/
def dataSize (d : Data) : Nat :=
  d.key.length+d.witness.length+d.negativeInput.length+d.negativeSource.q+1
def totalSize (ds : List Data) : Nat := (ds.map dataSize).sum

theorem stage_small (d : Data) : stageBudget d≤200*(dataSize d+1)^2 := by
  let M:=dataSize d+1
  have hm:1≤M:=by simp [M,dataSize]
  have h1:d.negativeSource.q≤M:=by dsimp [M,dataSize]; omega
  have h2:d.negativeInput.length+2≤M:=by dsimp [M,dataSize]; omega
  have hp:=Nat.mul_le_mul h1 h2
  have hM:M≤M*M:=by
    have h:=Nat.mul_le_mul_right M hm
    simpa using h
  have hk:d.key.length≤M:=by dsimp [M,dataSize]; omega
  have hw:d.witness.length+1≤M:=by dsimp [M,dataSize]; omega
  change stageBudget d≤200*M^2
  rw [Nat.pow_two]
  unfold stageBudget
  omega

theorem total_budget (ds : List Data) : budget ds≤1+800*(totalSize ds)^2 := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    have h1:=stage_small d
    have hd:1≤dataSize d:=by simp [dataSize]
    have hd2:dataSize d+1≤2*dataSize d:=by omega
    have hm:=Nat.mul_le_mul hd2 hd2
    rw [Nat.pow_two] at h1
    have hsq:stageBudget d≤800*(dataSize d)^2 := by
      rw [Nat.pow_two]
      have he:(2*dataSize d)*(2*dataSize d)=4*(dataSize d*dataSize d):=by
        simp [Nat.mul_left_comm,Nat.mul_comm]
        omega
      rw [he] at hm
      omega
    simp only [budget,totalSize,List.map_cons,List.sum_cons] at *
    rw [Nat.pow_two] at *
    have hh:(dataSize d+(ds.map dataSize).sum)*(dataSize d+(ds.map dataSize).sum)≥
        dataSize d*dataSize d+(ds.map dataSize).sum*(ds.map dataSize).sum := by
      simp only [Nat.add_mul,Nat.mul_add]; omega
    omega

#print axioms total_budget

#print axioms stage_legal
#print axioms stage_ready
#print axioms positive_exact
#print axioms negative_exact
#print axioms candidate_exact
#print axioms stage_budget
#print axioms portfolio_states
#print axioms portfolio_legal
#print axioms portfolio_size
#print axioms stage_small
end ATG.PaperII.LiteralCandidate
