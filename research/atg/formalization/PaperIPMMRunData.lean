import PaperIPMMRunQuotient
import PaperIPMMSeparatedFrames
import Mathlib.Data.Finset.Max

/-! Turn canonical U-run quotient into genuine ComponentData. A run's
occupied vertices extend one past its last edge. Two distinct runs cannot
use the same vertex at the same layer: the incident edges would have one
reference label and adjacent/equal layers and hence be in the same run. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {N k : Nat}
variable (H : Graph N k) (U : Finset (Edge N k)) (hU : U⊆edges H)

abbrev Run := Runs H U hU

def runFirst (c : Run H U hU) : Fin k := (runLayers H U hU c).min' (runLayers_nonempty H U hU c)
def runLast (c : Run H U hU) : Fin k := (runLayers H U hU c).max' (runLayers_nonempty H U hU c)

theorem runFirst_mem (c : Run H U hU) : runFirst H U hU c∈runLayers H U hU c := Finset.min'_mem _ _
theorem runLast_mem (c : Run H U hU) : runLast H U hU c∈runLayers H U hU c := Finset.max'_mem _ _

theorem runFirst_le_last (c : Run H U hU) : runFirst H U hU c≤runLast H U hU c :=
  Finset.min'_le _ _ (runLast_mem H U hU c)

theorem runLayers_iff (c : Run H U hU) (j : Fin k) : j∈runLayers H U hU c↔runFirst H U hU c≤j ∧ j≤runLast H U hU c := by
  constructor
  · intro hj
    exact ⟨Finset.min'_le _ _ hj,Finset.le_max' _ _ hj⟩
  · rintro ⟨h1,h2⟩
    exact runLayers_interval H U hU c _ _ j (runFirst_mem H U hU c) (runLast_mem H U hU c) h1 h2

def vertexInRun (c : Run H U hU) (j : Layer k) : Prop :=
  (runFirst H U hU c).val≤j.val ∧ j.val≤(runLast H U hU c).val+1

def pointInRun (c : Run H U hU) (j : Layer k) : Fin N := frame H j.val (runLabel H U hU c)

theorem runVertex_incident (c : Run H U hU) (j : Layer k) (hj : vertexInRun H U hU c j) :
    ∃ a : Fin k,a∈runLayers H U hU c ∧ a.val≤j.val ∧ j.val≤a.val+1 := by
  rcases hj with ⟨h1,h2⟩
  by_cases h:j.val≤(runLast H U hU c).val
  · let a:Fin k:=⟨j.val,by have :=(runLast H U hU c).isLt;omega⟩
    have ha : a.val=j.val:=rfl
    exact ⟨a,(runLayers_iff H U hU c a).mpr ⟨h1,h⟩,le_rfl,by omega⟩
  · exact ⟨runLast H U hU c,runLast_mem H U hU c,by omega,h2⟩

theorem runVertex_injective (c d : Run H U hU) (j : Layer k)
    (hc : vertexInRun H U hU c j) (hd : vertexInRun H U hU d j)
    (he : pointInRun H U hU c j=pointInRun H U hU d j) : c=d := by
  have hz := (frame H j.val).injective he
  obtain ⟨a,ha,haj,hja⟩:=runVertex_incident H U hU c j hc
  obtain ⟨b,hb,hbj,hjb⟩:=runVertex_incident H U hU d j hd
  obtain ⟨e,he,hEc⟩:=edge_on_class H U hU c a ha
  obtain ⟨f,hf,hFd⟩:=edge_on_class H U hU d b hb
  have hrun : SameRun H U e.val f.val := by
    rw [he,hf]
    refine ⟨by simpa [edgeAt_label] using hz,?_⟩
    intro i hi1 hi2
    change (min a.val b.val ≤ i.val) at hi1
    change (i.val ≤ max a.val b.val) at hi2
    rw [edgeAt_label]
    have hi : i.val=a.val ∨ i.val=b.val := by omega
    rcases hi with hi|hi
    · rw [show i=a from Fin.ext hi,←he];exact e.property
    · rw [show i=b from Fin.ext hi,hz,←hf];exact f.property
  exact hEc.symm.trans (((sameClass H U hU e f).mpr hrun).trans hFd)

/-- Canonical enumeration of actual run components; p is their count, no
arbitrary external component partition is supplied. -/
def runNumber := Fintype.card (Run H U hU)
def runEnum : Fin (runNumber H U hU) ≃ Run H U hU := (Fintype.equivFin _).symm

def runOccupied (j : Layer k) : Finset (Fin (runNumber H U hU)) :=
  Finset.univ.filter fun c=>vertexInRun H U hU (runEnum H U hU c) j

def runData : ComponentData N (runNumber H U hU) k where
  occupied:=runOccupied H U hU
  point j:={
    toFun:=fun c=>pointInRun H U hU (runEnum H U hU c.val) j
    inj' := fun c d he=>by
      apply Subtype.ext;apply (runEnum H U hU).injective
      exact runVertex_injective H U hU _ _ _ (Finset.mem_filter.mp c.property).2 (Finset.mem_filter.mp d.property).2 he }
  appears c:=⟨(runFirst H U hU (runEnum H U hU c)).castSucc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨le_rfl,by
      have h:=runFirst_le_last H U hU (runEnum H U hU c)
      change (runFirst H U hU (runEnum H U hU c)).val≤(runLast H U hU (runEnum H U hU c)).val+1
      omega⟩⟩⟩

def runStart (c : Fin (runNumber H U hU)) : Layer k := (runFirst H U hU (runEnum H U hU c)).castSucc
def runStop (c : Fin (runNumber H U hU)) : Layer k := (runLast H U hU (runEnum H U hU c)).succ

theorem runData_intervals (j : Layer k) (c : Fin (runNumber H U hU)) :
    c∈(runData H U hU).occupied j↔runStart H U hU c≤j ∧ j≤runStop H U hU c := by
  simp only [runData,runOccupied,Finset.mem_filter,Finset.mem_univ,true_and,vertexInRun,runStart,runStop]
  rfl

theorem runData_start_le_stop (c : Fin (runNumber H U hU)) : runStart H U hU c≤runStop H U hU c := by
  have h:=runFirst_le_last H U hU (runEnum H U hU c)
  change (runFirst H U hU (runEnum H U hU c)).val≤(runLast H U hU (runEnum H U hU c)).val+1
  omega

#print axioms runFirst_mem
#print axioms runLast_mem
#print axioms runFirst_le_last
#print axioms runLayers_iff
#print axioms runVertex_incident
#print axioms runVertex_injective
#print axioms runData_intervals
#print axioms runData_start_le_stop
end
end PaperI.PMM
