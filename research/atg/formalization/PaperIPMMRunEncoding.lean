import PaperIPMMRunData
import PaperIPMMComponentMass

/-! Charge exactly the canonical U edges and prove each separated frame
completion contains U and separates its actual quotient runs. This is
the lower encoding count on the residual full permutation domain. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {N k : Nat}
variable (H : Graph N k) (U : Finset (Edge N k)) (hU : U⊆edges H)

def runIndex (e : U) : Fin (runNumber H U hU) := (runEnum H U hU).symm (runClass H U hU e)

theorem runIndex_class (e : U) : runEnum H U hU (runIndex H U hU e)=runClass H U hU e := by simp [runIndex]

theorem e_layer_mem (e : U) : e.val.layer∈runLayers H U hU (runEnum H U hU (runIndex H U hU e)) := by
  rw [runIndex_class]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,rfl,rfl⟩

theorem e_label_exact (e : U) : label H e.val=runLabel H U hU (runEnum H U hU (runIndex H U hU e)) := by
  rw [runIndex_class]
  exact ((sameClass H U hU e _).mp (representative_class H U hU (runClass H U hU e)).symm).1

def edgeIndexFiber (c : Fin (runNumber H U hU)) := (runLayers H U hU (runEnum H U hU c))

def edgeByIndex (x : Σ c : Fin (runNumber H U hU), edgeIndexFiber H U hU c) : U :=
  let h := edge_on_class H U hU (runEnum H U hU x.1) x.2.val x.2.property
  Classical.choose h

theorem edgeByIndex_spec (x : Σ c : Fin (runNumber H U hU), edgeIndexFiber H U hU c) :
    (edgeByIndex H U hU x).val=edgeAt H (runLabel H U hU (runEnum H U hU x.1)) x.2.val ∧
    runClass H U hU (edgeByIndex H U hU x)=runEnum H U hU x.1 :=
  Classical.choose_spec (edge_on_class H U hU (runEnum H U hU x.1) x.2.val x.2.property)

def edgeIndexEquiv : U ≃ (Σ c : Fin (runNumber H U hU), edgeIndexFiber H U hU c) where
  toFun e:=⟨runIndex H U hU e,⟨e.val.layer,e_layer_mem H U hU e⟩⟩
  invFun:=edgeByIndex H U hU
  left_inv e:=by
    apply Subtype.ext
    rw [(edgeByIndex_spec H U hU _).1,←e_label_exact H U hU e,edgeAt_recover H e.val (hU e.property)]
  right_inv x:=by
    have h:=edgeByIndex_spec H U hU x
    have hclass : runIndex H U hU (edgeByIndex H U hU x)=x.1 := by
      unfold runIndex;rw [h.2,Equiv.symm_apply_apply]
    apply Sigma.ext hclass
    apply (Subtype.heq_iff_coe_eq (by
      change ∀ a : Fin k,a∈edgeIndexFiber H U hU (runIndex H U hU (edgeByIndex H U hU x))↔a∈edgeIndexFiber H U hU x.1
      rw [hclass];intro a;rfl)).mpr
    exact congrArg Edge.layer h.1

theorem edgeFiber_count : U.card=∑ c : Fin (runNumber H U hU),(edgeIndexFiber H U hU c).card := by
  have h:=Fintype.card_congr (edgeIndexEquiv H U hU)
  rw [Fintype.card_coe,Fintype.card_sigma] at h
  simpa only [Fintype.card_coe] using h

theorem runEdgeMass : edgeMass (runStart H U hU) (runStop H U hU)=U.card := by
  rw [edgeFiber_count H U hU]
  unfold edgeMass
  apply Finset.sum_congr rfl
  intro c hc
  let d:=runEnum H U hU c
  have he : edgeIndexFiber H U hU c=Finset.Icc (runFirst H U hU d) (runLast H U hU d) := by
    ext j
    exact (runLayers_iff H U hU d j).trans Finset.mem_Icc.symm
  rw [he,Fin.card_Icc]
  rfl

theorem component_mass_exact : vertexMass (runData H U hU)=U.card+runNumber H U hU := by
  rw [component_vertex_mass _ _ _ (runData_start_le_stop H U hU) (runData_intervals H U hU),runEdgeMass]

theorem runData_separation_fraction (hN:0<N) (hroom:2*(runNumber H U hU)*(runNumber H U hU)≤N) :
    Fintype.card (Graph N k)≤2*N^U.card*Fintype.card (NormalSeparated (runData H U hU)) := by
  have hp:runNumber H U hU≤N := by
    unfold runNumber at hroom ⊢
    nlinarith
  apply separation_probability_lower _ _ hN hp hroom
  rw [component_mass_exact]

/-- Both endpoints of every actual U edge lie in its run's occupied
vertex interval, including the last edge's rightmost vertex. -/
theorem runEdge_vertices (e : U) :
    runIndex H U hU e∈(runData H U hU).occupied e.val.layer.castSucc ∧
    runIndex H U hU e∈(runData H U hU).occupied e.val.layer.succ := by
  let c:=runEnum H U hU (runIndex H U hU e)
  have h:runFirst H U hU c≤e.val.layer ∧ e.val.layer≤runLast H U hU c :=
    (runLayers_iff H U hU c e.val.layer).mp (e_layer_mem H U hU e)
  constructor <;> rw [runData_intervals] <;> constructor
  · exact h.1
  · change e.val.layer.val≤(runLast H U hU c).val+1
    have he : e.val.layer.val≤(runLast H U hU c).val:=h.2
    omega
  · change (runFirst H U hU c).val≤e.val.layer.val+1
    have he : (runFirst H U hU c).val≤e.val.layer.val:=h.1
    omega
  · exact Nat.succ_le_succ h.2

theorem separated_edge_label (G : NormalSeparated (runData H U hU))
    (a : Labels N (runNumber H U hU)) (ha:FrameOK (runData H U hU) a (framesOf (Equiv.refl _) G.val)) (e : U) :
    e.val∈edges G.val ∧ label G.val e.val=a (runIndex H U hU e) := by
  have hv:=runEdge_vertices H U hU e
  have h1:=ha e.val.layer.castSucc ⟨runIndex H U hU e,hv.1⟩
  have h2:=ha e.val.layer.succ ⟨runIndex H U hU e,hv.2⟩
  change frame G.val e.val.layer.val (a (runIndex H U hU e))=
    frame H e.val.layer.val (runLabel H U hU (runEnum H U hU (runIndex H U hU e))) at h1
  change frame G.val (e.val.layer.val+1) (a (runIndex H U hU e))=
    frame H (e.val.layer.val+1) (runLabel H U hU (runEnum H U hU (runIndex H U hU e))) at h2
  rw [←e_label_exact H U hU e] at h1
  unfold label at h1
  rw [Equiv.apply_symm_apply] at h1
  rw [←e_label_exact H U hU e,frame_step,frame_step] at h2
  change G.val e.val.layer (frame G.val e.val.layer.val (a (runIndex H U hU e)))=
    H e.val.layer ((frame H e.val.layer.val) ((frame H e.val.layer.val).symm e.val.src)) at h2
  rw [h1,Equiv.apply_symm_apply] at h2
  have hH:Present H e.val := (mem_edges H e.val).mp (hU e.property)
  exact ⟨(mem_edges _ _).mpr (h2.trans hH),((frame G.val e.val.layer.val).symm_apply_eq).mpr h1.symm⟩

theorem separated_run_encoding (G : NormalSeparated (runData H U hU)) :
    U⊆edges G.val ∧ ∀ e f,e∈U→f∈U→label G.val e=label G.val f→SameRun H U e f := by
  obtain ⟨a,ha⟩:=G.property
  refine ⟨fun e he=>(separated_edge_label H U hU G a ha ⟨e,he⟩).1,?_⟩
  intro e f he hf hlabel
  have h1 := (separated_edge_label H U hU G a ha ⟨e,he⟩).2
  have h2 := (separated_edge_label H U hU G a ha ⟨f,hf⟩).2
  have h := a.injective (h1.symm.trans (hlabel.trans h2))
  exact (sameClass H U hU _ _).mp ((runEnum H U hU).symm.injective h)

#print axioms runIndex_class
#print axioms e_layer_mem
#print axioms e_label_exact
#print axioms edgeByIndex_spec
#print axioms edgeFiber_count
#print axioms runEdgeMass
#print axioms component_mass_exact
#print axioms runData_separation_fraction
#print axioms runEdge_vertices
#print axioms separated_edge_label
#print axioms separated_run_encoding
end
end PaperI.PMM
