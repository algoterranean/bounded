import PaperIPMMPartialRuns

/-! Canonical finite connected components of any jointly consistent U
edge union: quotient of the actual U edges by the checked run relation.
Each class has a contiguous nonempty interval of occupied edge layers;
there are no more classes than input edges. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {N k : Nat}

def Runs (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) := Quotient (RunSetoid H U hU)
instance (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) : Fintype (Runs H U hU) := by unfold Runs;infer_instance

def runClass (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (e : U) : Runs H U hU := Quotient.mk _ e

theorem sameClass (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (e f : U) :
    runClass H U hU e=runClass H U hU f↔SameRun H U e.val f.val := Quotient.eq

theorem runs_card_bound (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) : Fintype.card (Runs H U hU)≤U.card := by
  have h := Fintype.card_le_of_surjective (runClass H U hU) (by intro c;exact Quotient.inductionOn c (fun e=>⟨e,rfl⟩))
  simpa using h

def representative (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (c : Runs H U hU) : U := Quotient.out c

theorem representative_class (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (c : Runs H U hU) :
    runClass H U hU (representative H U hU c)=c := Quotient.out_eq c

def runLabel (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (c : Runs H U hU) : Fin N :=
  label H (representative H U hU c).val

def runLayers (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (c : Runs H U hU) : Finset (Fin k) :=
  Finset.univ.filter fun j=>∃ e : U,runClass H U hU e=c ∧ e.val.layer=j

theorem runLayers_nonempty (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (c : Runs H U hU) :
    (runLayers H U hU c).Nonempty := by
  let e:=representative H U hU c
  exact ⟨e.val.layer,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,representative_class _ _ _ _,rfl⟩⟩

theorem edge_on_class (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (c : Runs H U hU)
    (j : Fin k) (hj:j∈runLayers H U hU c) :
    ∃ e:U,e.val=edgeAt H (runLabel H U hU c) j ∧ runClass H U hU e=c := by
  obtain ⟨e,he,hj'⟩:=(Finset.mem_filter.mp hj).2
  have hcl : runClass H U hU e=runClass H U hU (representative H U hU c) := he.trans (representative_class _ _ _ _).symm
  have hrun:SameRun H U e.val (representative H U hU c).val := (sameClass H U hU _ _).mp hcl
  refine ⟨e,?_,he⟩
  rw [←hj',runLabel,←hrun.1,edgeAt_recover H e.val (hU e.property)]

theorem runLayers_interval (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (c : Runs H U hU)
    (a b j : Fin k) (ha:a∈runLayers H U hU c) (hb:b∈runLayers H U hU c) (h1:a≤j) (h2:j≤b) : j∈runLayers H U hU c := by
  obtain ⟨e,he,hEc⟩:=edge_on_class H U hU c a ha
  obtain ⟨f,hf,hFc⟩:=edge_on_class H U hU c b hb
  have hr := (sameClass H U hU e f).mp (hEc.trans hFc.symm)
  rw [he,hf] at hr
  simp only [SameRun,edgeAt_label] at hr
  have h1' : a.val ≤ j.val := h1
  have h2' : j.val ≤ b.val := h2
  have hrange : ∀ i : Fin k, (Nat.min a.val b.val ≤ i.val) → (i.val ≤ Nat.max a.val b.val) → edgeAt H (runLabel H U hU c) i∈U := hr.2
  let z:=runLabel H U hU c
  have hj : edgeAt H z j∈U := hrange j ((Nat.min_le_left _ _).trans h1') (h2'.trans (Nat.le_max_right _ _))
  let g : U:=⟨edgeAt H z j,hj⟩
  have hcl : SameRun H U e.val g.val := by
    rw [he]
    refine ⟨by simp [g,z,edgeAt_label],?_⟩
    intro i hi1 hi2
    change (min a.val j.val ≤ i.val) at hi1
    change (i.val ≤ max a.val j.val) at hi2
    rw [edgeAt_label]
    rw [Nat.min_eq_left h1'] at hi1
    rw [Nat.max_eq_right h1'] at hi2
    exact hrange i ((Nat.min_le_left _ _).trans hi1) ((hi2.trans h2').trans (Nat.le_max_right _ _))
  have hg := (sameClass H U hU e g).mpr hcl
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg.symm.trans hEc,rfl⟩

#print axioms sameClass
#print axioms runs_card_bound
#print axioms representative_class
#print axioms runLayers_nonempty
#print axioms edge_on_class
#print axioms runLayers_interval
end
end PaperI.PMM
