import PaperIIRegionReduction1072
import PaperIIMultiAnchorObstruction1072

/-! Actual finite native disjunction used by the common-region
infinite descent. No variable-size disjunction or new term cofinality
is smuggled into the argument. The standard FP closure clauses are
made explicit for the named executable selector/embedding operations. -/
namespace ATG.PaperII.DescentJoin1073
open Set Filter ConePackedFilter ConeNative StrictCone1072
open RegionReduction1072
abbrev V := RawParser.verify
variable {I : Type} (FP : (I→Word)→Prop) (T : (I→Word→Word)→Prop)
    (a b : I→Word)

def join (x : I) : Word := D [a x,b x]
def project (t : I→Word) (x : I) : Word :=
  ((extract [a x,b x] (t x)).map Prod.snd).getD []
def leftEmbed (x : I) (w : Word) : Word := embed [a x,b x] 0 w
def rightEmbed (x : I) (w : Word) : Word := embed [a x,b x] 1 w

structure DisjClosure : Prop where
  joinFP : ∀ a b, FP a → FP b → FP (join a b)
  projectFP : ∀ a b, FP a → FP b → ∀ t, FP t → FP (project a b t)
  leftFP : ∀ a b, FP a → FP b → T (leftEmbed a b)
  rightFP : ∀ a b, FP a → FP b → T (rightEmbed a b)

theorem project_verifies (t : I→Word) (x : I)
    (hv : V (join a b x) (t x)=true) :
    V (a x) (project a b t x)=true ∨ V (b x) (project a b t x)=true := by
  obtain ⟨i,c,w,he,hi,hw⟩ := extract_correct [a x,b x] (t x) hv
  have hc : c ∈ [a x,b x] := List.mem_iff_getElem?.mpr ⟨i,hi⟩
  have hp : project a b t x = w := by simp [project,he]
  rw [hp]
  rcases List.mem_cons.mp hc with rfl|hc
  · exact Or.inl hw
  · rcases List.mem_cons.mp hc with rfl|hc
    · exact Or.inr hw
    · simp at hc

theorem left_verifies (x : I) (w : Word) (hw : V (a x) w=true) :
    V (join a b x) (leftEmbed a b x w)=true :=
  embed_correct [a x,b x] 0 (a x) w rfl hw

theorem right_verifies (x : I) (w : Word) (hw : V (b x) w=true) :
    V (join a b x) (rightEmbed a b x w)=true :=
  embed_correct [a x,b x] 1 (b x) w rfl hw

variable (U : Ultrafilter I) (G : Set (Set I))

theorem join_negative (cl : DisjClosure FP T) (ha : FP a) (hb : FP b)
    (hna : neg U FP a) (hnb : neg U FP b) : neg U FP (join a b) := by
  intro t ht
  have hp := cl.projectFP a b ha hb t ht
  apply Filter.mem_of_superset (Filter.inter_mem (hna _ hp) (hnb _ hp))
  intro x hx
  change V (a x) (project a b t x)=false ∧ V (b x) (project a b t x)=false at hx
  change V (join a b x) (t x)=false
  cases hv : V (join a b x) (t x)
  · rfl
  · rcases project_verifies a b t x hv with h|h
    · exact False.elim (Bool.noConfusion (h.symm.trans hx.1))
    · exact False.elim (Bool.noConfusion (h.symm.trans hx.2))

def ambient (a : I→Word) : Prop :=
  {x | ∃ w,V (a x) w=true} ∈ (U : Filter I)

theorem join_ambient (h : ambient U a) : ambient U (join a b) := by
  apply Filter.mem_of_superset h
  rintro x ⟨w,hw⟩
  exact ⟨leftEmbed a b x w,left_verifies a b x w hw⟩

theorem left_red (cl : DisjClosure FP T) (hg : (Set.univ : Set I)∈G)
    (ha : FP a) (hb : FP b) :
    Red U (guardPred G) T a (join a b) :=
  ⟨fun _=>True,leftEmbed a b,by simpa [guardPred] using hg,cl.leftFP a b ha hb,
    Filter.univ_mem,fun x w _ hw=>left_verifies a b x w hw⟩

theorem right_red (cl : DisjClosure FP T) (hg : (Set.univ : Set I)∈G)
    (ha : FP a) (hb : FP b) :
    Red U (guardPred G) T b (join a b) :=
  ⟨fun _=>True,rightEmbed a b,by simpa [guardPred] using hg,cl.rightFP a b ha hb,
    Filter.univ_mem,fun x w _ hw=>right_verifies a b x w hw⟩

theorem join_strict (cl : DisjClosure FP T) (hg : (Set.univ : Set I)∈G)
    (rc : ReductionClosure (guardPred G) T)
    (ha : FP a) (hb : FP b) (h : ¬Red U (guardPred G) T b a) :
    Red U (guardPred G) T a (join a b) ∧ ¬Red U (guardPred G) T (join a b) a := by
  refine ⟨left_red FP T a b U G cl hg ha hb,?_⟩
  intro hj
  exact h (red_trans U (guardPred G) T rc b (join a b) a
    (right_red FP T a b U G cl hg ha hb) hj)

#print axioms project_verifies
#print axioms left_verifies
#print axioms right_verifies
#print axioms join_negative
#print axioms join_ambient
#print axioms left_red
#print axioms right_red
#print axioms join_strict
end ATG.PaperII.DescentJoin1073
