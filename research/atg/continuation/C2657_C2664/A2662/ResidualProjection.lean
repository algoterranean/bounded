import PaperII
namespace ATG.HardWindow2662
open ATG.PaperII
abbrev Raw:=Word
abbrev val:=RawParser.verify

def actualResidual : List CNF→Raw
  | []=>encodeCNF [[]]
  | [f]=>encodeCNF f
  | f::g::rest=>encodeCNF (Selector.family (f::g::rest))

theorem component_index {α : Type} (xs : List α) {x : α} (h : x ∈ xs) :
    ∃ j : Nat, xs[j]? = some x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with h | h
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨j,hj⟩ := ih h
      exact ⟨j+1, by simp [hj]⟩

theorem actual_family_lift (fs : List CNF) (f : CNF) (hf : f ∈ fs) (w : Raw)
    (hw : val (encodeCNF f) w = true) : ∃ u, val (encodeCNF (Selector.family fs)) u = true := by
  obtain ⟨a,_,g,hg,hv⟩ := (RawParser.verify_iff _ _).mp hw
  have he : f=g := RawParser.formula_encoding_injective hg.symm
  rw [←he] at hv
  obtain ⟨j,hj⟩ := component_index fs hf
  obtain ⟨b,hb⟩ := (Selector.family_sat_iff fs).mpr ⟨j,f,a,hj,hv⟩
  exact ⟨b++[true],(Selector.marked_exact (Selector.family fs) b).trans hb⟩

theorem actual_component_lift (fs : List CNF) (f : CNF) (hf : f ∈ fs) (w : Raw)
    (hw : val (encodeCNF f) w = true) : ∃ u, val (actualResidual fs) u = true := by
  cases fs with
  | nil => simp at hf
  | cons a t =>
    cases t with
    | nil =>
      have h : f=a := by simpa using hf
      exact ⟨w,by simpa [actualResidual,h] using hw⟩
    | cons b t => exact actual_family_lift (a::b::t) f hf w hw

abbrev Checker := Nat → Raw → Raw → Bool

def AbsoluteSound (R : Checker) : Prop :=
    ∀ m F c, R m F c=true → ∀ w, val F w=false

/-- Actual native negative projection certificate. Its source is the
literal residual, not an arbitrary unsatisfiability oracle. -/
def MemberCertificate (R : Checker) (m : Nat) (fs : List CNF) (f : CNF) (c : Raw) : Prop :=
  f ∈ fs ∧ R m (actualResidual fs) c = true

theorem member_certificate_sound (R : Checker) (hs : AbsoluteSound R)
    {m fs f c} (h : MemberCertificate R m fs f c) : ∀ w, val (encodeCNF f) w=false := by
  intro w
  cases hw : val (encodeCNF f) w
  · rfl
  · obtain ⟨u,hu⟩ := actual_component_lift fs f h.1 w hw
    have hn := hs m (actualResidual fs) c h.2 u
    rw [hu] at hn
    contradiction

/-- A genuine negative row cannot be labeled YES with a checked Val witness. -/
theorem negative_forces_no (f : CNF) (hneg : ∀ w, val (encodeCNF f) w=false)
    (bit : Bool) (w : Raw) (hvalid : bit=true → val (encodeCNF f) w=true) : bit=false := by
  cases hb : bit
  · rfl
  · have h := hvalid hb
    rw [hneg w] at h
    contradiction

#print axioms component_index
#print axioms actual_family_lift
#print axioms actual_component_lift
#print axioms member_certificate_sound
#print axioms negative_forces_no
end ATG.HardWindow2662
