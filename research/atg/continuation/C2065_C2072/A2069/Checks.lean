import Std
namespace A2069
def pass (Valid : W → Prop) (reply : Option W) (challenge : W) : Prop :=
 match reply with
 | some w => Valid w
 | none => ¬ Valid challenge
theorem menu_safe {W : Type} (Valid : W → Prop) (menu : List W)
 (reply : Option W) (challenge : W)
 (sound : ∀ w, reply = some w → Valid w)
 (exhausted : reply = none → ∀ w, w ∈ menu → ¬ Valid w)
 (cover : reply = none → Valid challenge → ∃ w, w ∈ menu ∧ Valid w) :
 pass Valid reply challenge := by
  cases hr : reply with
  | some w =>
    simpa [pass,hr] using sound w hr
  | none =>
    simp [pass]
    intro hc
    obtain ⟨w,hm,hv⟩ := cover hr hc
    exact exhausted hr w hm hv
theorem finite_label_cover {L W : Type} (Valid : W → Prop)
 (labels : List L) (emit : L → W) (l : L) (hl : l ∈ labels)
 (challenge : W) (h : Valid challenge → Valid (emit l)) :
 Valid challenge → ∃ w, w ∈ labels.map emit ∧ Valid w := by
  intro hc
  exact ⟨emit l,List.mem_map.mpr ⟨l,hl,rfl⟩,h hc⟩
theorem safe_no_not_global_unsat : ∃ V : Bool → Prop,
 (∃ x, V x) ∧ pass V none false := by
  refine ⟨fun b => b = true, ⟨true,rfl⟩, ?_⟩
  simp [pass]
theorem prefix_factor {P R W : Type} (proj : R → P) (eval : P → W)
 (predicted : P) (actual : R) (h : proj actual = predicted) :
 eval (proj actual) = eval predicted := by rw [h]
theorem repeated_safe {W : Type} (Valid : W → Prop) (menu : List W)
 (reply : Option W) (challenges : List W)
 (sound : ∀ w, reply = some w → Valid w)
 (exhausted : reply = none → ∀ w, w ∈ menu → ¬Valid w)
 (cover : ∀ c, c ∈ challenges → reply = none → Valid c → ∃ w, w ∈ menu ∧ Valid w) :
 ∀ c, c ∈ challenges → pass Valid reply c := by
  intro c hc
  exact menu_safe Valid menu reply c sound exhausted (cover c hc)
#print axioms menu_safe
#print axioms finite_label_cover
#print axioms safe_no_not_global_unsat
#print axioms prefix_factor
#print axioms repeated_safe
end A2069
