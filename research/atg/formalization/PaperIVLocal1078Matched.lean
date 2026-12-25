import PaperIVLocal1078Solve

/-! The literal matched input is an arbitrary index type of unary or binary
rows, an injection assigning each row to one of its incident projective
factors, and literal base coefficients. No component, cycle or ordering
certificate is assumed. -/
namespace ATG.PaperIVLocal1078
set_option linter.unusedSectionVars false
open ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)
open Function
variable {F E V I : Type*} [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]
variable [Fintype V] [DecidableEq V]

inductive LocalRow (F V : Type*)
  | unary (v : V) (a b : F)
  | binary (v w : V) (m : Mat F)

def Supported (v : V) : LocalRow F V → Prop
  | .unary w _ _ => v=w
  | .binary x y _ => v=x ∨ v=y

def RowHolds (a : V→Line E) : LocalRow F V → Prop
  | .unary v b c => algebraMap F E b * (a v).u + algebraMap F E c * (a v).v = 0
  | .binary v w m => row (mapMat (algebraMap F E) m) (a v) (a w)

def oriented (v : V) : LocalRow F V → Rule F V
  | .unary _ b c => .unary b c
  | .binary x y m => if v=y then .binary x m else .binary y (transpose m)

theorem oriented_holds (a : V→Line E) (v : V) (r : LocalRow F V)
    (h : Supported v r) :
    Holds a v (oriented v r) → RowHolds a r := by
  cases r with
  | unary w b c =>
    have h' : v=w := h
    subst w
    exact id
  | binary x y m =>
    have h' : v=x ∨ v=y := h
    unfold oriented
    by_cases he : v=y
    · simp [he,Holds,RowHolds]
    · have hx : v=x := h'.resolve_right he
      subst x
      simp only [he,if_false,Holds,RowHolds,map_transpose]
      exact (row_transpose _ _ _).mp

noncomputable def ownerRules (rows : I→LocalRow F V) (owner : I→V) (v : V) : Rule F V := by
  classical
  exact if h : ∃ i, owner i=v then oriented v (rows (Classical.choose h)) else .free

theorem owner_rule_exact (rows : I→LocalRow F V) (owner : I→V)
    (hinj : Injective owner) (i : I) :
    ownerRules rows owner (owner i)=oriented (owner i) (rows i) := by
  classical
  have h : ∃ j, owner j=owner i := ⟨i,rfl⟩
  unfold ownerRules
  rw [dif_pos h]
  rw [hinj (Classical.choose_spec h)]

/-- PI987 exact upper theorem for every finite matched unary/bilinear system
on P¹ factors, all entries in the same supplied field of quadratic size.
Includes parallel, zero and singular rows. -/
theorem all_matched_rows
    (hc : Fintype.card E=Fintype.card F^2)
    (rows : I→LocalRow F V) (owner : I→V)
    (hinj : Injective owner) (hs : ∀ i, Supported (owner i) (rows i)) :
    ∃ a : V→Line E, ∀ i, RowHolds a (rows i) := by
  obtain ⟨a,ha⟩ := solve_rules hc (ownerRules rows owner)
  refine ⟨a,?_⟩
  intro i
  apply oriented_holds a (owner i) (rows i) (hs i)
  simpa only [owner_rule_exact rows owner hinj i] using ha (owner i)

#print axioms oriented_holds
#print axioms owner_rule_exact
#print axioms all_matched_rows
end ATG.PaperIVLocal1078
