import PaperIPMMFreeRelabel
import PaperIPMMRunEncoding

/-! Genuine lower encoding fiber on a specified actual restriction R.
The finite path separation count applies to its residual graph, and the
physical connected-run/separation properties are transported back to
actual original vertex labels by the free-completion equivalence. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {N k l : Nat}
variable (R : Restriction N k l)

def originalU (U : Finset (FreeEdge R)) : Finset (Edge N k) :=
  U.map (Function.Embedding.subtype _)

theorem originalU_card (U : Finset (FreeEdge R)) : (originalU R U).card=U.card := by simp [originalU]

theorem originalU_member (U : Finset (FreeEdge R)) (e : FreeEdge R) : e.val∈originalU R U↔e∈U := by
  simp [originalU,e.property]

theorem unlabel_edgeAt (G : Completion R) (z : Fin l) (j : Fin k) :
    (unlabelEdge R (edgeAt (residualGraph R G) z j)).val=edgeAt G.val (freeName R 0 z).val j := by
  change Edge.mk j (freeName R j.castSucc (frame (residualGraph R G) j.val z)).val
      (freeName R j.succ (residualGraph R G j (frame (residualGraph R G) j.val z))).val =
    Edge.mk j (frame G.val j.val (freeName R 0 z).val) (G.val j (frame G.val j.val (freeName R 0 z).val))
  have he := residual_frame R G j.castSucc z
  change frame G.val j.val (freeName R 0 z).val=(freeName R j.castSucc (frame (residualGraph R G) j.val z)).val at he
  rw [←residual_step R G j,←he]

theorem residual_run_to_original (H : Completion R) (U : Finset (FreeEdge R)) (e f : FreeEdge R)
    (h : SameRun (residualGraph R H) (relabelU R U) (relabelEdge R e) (relabelEdge R f)) :
    SameRun H.val (originalU R U) e.val f.val := by
  refine ⟨(residual_label_eq R H e f).mpr h.1,?_⟩
  intro j hj1 hj2
  have hr := h.2 j hj1 hj2
  obtain ⟨x,hx,he⟩:=Finset.mem_map.mp hr
  have hu : (unlabelEdge R (edgeAt (residualGraph R H) (label (residualGraph R H) (relabelEdge R e)) j)).val=x.val := by
    rw [←he]
    exact congrArg Subtype.val ((freeEdgeEquiv R).symm_apply_apply x)
  rw [unlabel_edgeAt,←residual_label R H e] at hu
  rw [hu]
  exact (originalU_member R U x).mpr hx

def LocalEncoded (H : Completion R) (U : Finset (FreeEdge R)) (G : Completion R) : Prop :=
  (∀ e∈U,Present G.val e.val) ∧
  ∀ e f,e∈U→f∈U→label G.val e.val=label G.val f.val→SameRun H.val (originalU R U) e.val f.val

def LocalEncodings (H : Completion R) (U : Finset (FreeEdge R)) := {G : Completion R // LocalEncoded R H U G}
instance (H : Completion R) (U : Finset (FreeEdge R)) : Fintype (LocalEncodings R H U) := by unfold LocalEncodings;infer_instance

/-- Every genuine separated residual completion yields an original
completion containing U and keeping distinct actual U-run classes apart. -/
def localEncodingMap (H : Completion R) (U : Finset (FreeEdge R))
    (hU:relabelU R U⊆edges (residualGraph R H))
    (G : NormalSeparated (runData (residualGraph R H) (relabelU R U) hU)) : LocalEncodings R H U := by
  let K:Completion R:=(completionGraphEquiv R).symm G.val
  have hG : residualGraph R K=G.val := (completionGraphEquiv R).apply_symm_apply _
  have he:=separated_run_encoding (residualGraph R H) (relabelU R U) hU G
  refine ⟨K,?_,?_⟩
  · apply (relabelU_present R K U).mpr
    rw [hG];exact he.1
  · intro e f he' hf' hlabel
    apply residual_run_to_original R H U e f
    apply he.2
    · exact Finset.mem_map.mpr ⟨e,he',rfl⟩
    · exact Finset.mem_map.mpr ⟨f,hf',rfl⟩
    · rw [←hG]
      exact (residual_label_eq R K e f).mp hlabel

theorem localEncodingMap_injective (H : Completion R) (U : Finset (FreeEdge R)) (hU:relabelU R U⊆edges (residualGraph R H)) :
    Function.Injective (localEncodingMap R H U hU) := by
  intro G K he
  apply Subtype.ext
  exact (completionGraphEquiv R).symm.injective (congrArg Subtype.val he)

theorem actual_local_lower_fraction (H : Completion R) (U : Finset (FreeEdge R))
    (hU:relabelU R U⊆edges (residualGraph R H)) (hl:0<l) (hroom:2*U.card*U.card≤l) :
    l.factorial^k≤2*l^U.card*Fintype.card (LocalEncodings R H U) := by
  have hp := runs_card_bound (residualGraph R H) (relabelU R U) hU
  rw [relabelU_card] at hp
  have hp' : 2*(runNumber (residualGraph R H) (relabelU R U) hU)*(runNumber (residualGraph R H) (relabelU R U) hU)≤l := by
    unfold runNumber
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hp).trans hroom
  have h := runData_separation_fraction (residualGraph R H) (relabelU R U) hU hl hp'
  rw [graph_count,relabelU_card] at h
  exact h.trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective (localEncodingMap R H U hU) (localEncodingMap_injective R H U hU)))

#print axioms originalU_card
#print axioms originalU_member
#print axioms unlabel_edgeAt
#print axioms residual_run_to_original
#print axioms localEncodingMap_injective
#print axioms actual_local_lower_fraction
end
end PaperI.PMM
