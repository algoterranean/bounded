import PaperIVLocal1078CycleAssign

/-! Actual finite matched system. A variable has at most one assigned row,
encoded as a free, unary, or binary-to-parent rule. We solve a forest/cycle
without being supplied any graph decomposition. -/
namespace ATG.PaperIVLocal1078
set_option linter.unusedSectionVars false
open ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)
variable {F E V : Type*} [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]
variable [Fintype V] [DecidableEq V]

inductive Rule (F V : Type*)
  | free
  | unary (a b : F)
  | binary (parent : V) (m : Mat F)

def Ready (U : Finset V) : Rule F V → Prop
  | .free => True
  | .unary _ _ => True
  | .binary p _ => p∉U

def Holds (a : V→Line E) (v : V) : Rule F V → Prop
  | .free => True
  | .unary b c => algebraMap F E b * (a v).u+algebraMap F E c*(a v).v=0
  | .binary p m => row (mapMat (algebraMap F E) m) (a p) (a v)

def Partial (rules : V→Rule F V) (U : Finset V) (a : V→Line E) : Prop :=
  ∀ v∉U, Ready U (rules v) ∧ Holds a v (rules v)

theorem ready_finite_extend (rules : V→Rule F V) (U : Finset V)
    (a : V→Line E) (ha : Partial rules U a)
    (v : V) (hv : v∈U) (hr : Ready U (rules v)) :
    ∃ b : V→Line E, Partial rules (U.erase v) b := by
  classical
  have hx : ∃ x : Line E, Holds (Function.update a v x) v (rules v) := by
    cases h : rules v with
    | free => exact ⟨defaultLine,trivial⟩
    | unary b c =>
      obtain ⟨x,hx⟩ := unary_row (algebraMap F E b) (algebraMap F E c)
      exact ⟨x,by simpa [Holds] using hx⟩
    | binary p m =>
      have hp : p∉U := by simpa [h,Ready] using hr
      have hpv : p≠v := fun he => hp (he.symm ▸ hv)
      obtain ⟨x,hx⟩ := extend_row (mapMat (algebraMap F E) m) (a p)
      exact ⟨x,by simpa [Holds,Function.update_of_ne hpv] using hx⟩
  obtain ⟨x,hx⟩ := hx
  let b := Function.update a v x
  refine ⟨b,?_⟩
  intro w hw
  have hready : ∀ u, Ready U (rules u) → Ready (U.erase v) (rules u) := by
    intro u hu
    cases h : rules u with
    | free => trivial
    | unary a b => trivial
    | binary p m => exact fun hp => (show p∉U from by simpa [h,Ready] using hu) (Finset.mem_of_mem_erase hp)
  by_cases he : w=v
  · subst w
    exact ⟨hready v hr,hx⟩
  · have hwu : w∉U := fun h => hw (Finset.mem_erase.mpr ⟨he,h⟩)
    obtain ⟨hwready,hwhold⟩ := ha w hwu
    refine ⟨hready w hwready,?_⟩
    cases h : rules w with
    | free => trivial
    | unary c d => simpa [b,Holds,h,Function.update_of_ne he] using hwhold
    | binary p m =>
      have hp : p∉U := by simpa [h,Ready] using hwready
      have hpv : p≠v := fun hh => hp (hh.symm ▸ hv)
      simpa [b,Holds,h,Function.update_of_ne he,Function.update_of_ne hpv] using hwhold

/-- No progress by a single attachment means there is a genuine parent
within the remaining set for every remaining vertex. -/
theorem no_ready_binary (rules : V→Rule F V) (U : Finset V)
    (h : ¬∃ v∈U, Ready U (rules v)) (v : {x // x∈U}) :
    ∃ p : {x // x∈U}, ∃ m : Mat F, rules v.val = .binary p.val m := by
  have hn : ¬ Ready U (rules v.val) := fun hr => h ⟨v.val,v.property,hr⟩
  cases hr : rules v.val <;> rw [hr] at hn
  case free => exact False.elim (hn trivial)
  case unary a b => exact False.elim (hn trivial)
  case binary p m =>
    have hp : p∈U := by by_contra h; exact hn h
    exact ⟨⟨p,hp⟩,m,rfl⟩



theorem cycle_finite_extend
    (hc : Fintype.card E=Fintype.card F^2)
    (rules : V→Rule F V) (U : Finset V) (a : V→Line E) (ha : Partial rules U a)
    (hne : U.Nonempty) (h : ¬∃ v∈U, Ready U (rules v)) :
    ∃ T : Finset V, T ⊂ U ∧ ∃ b : V→Line E, Partial rules T b := by
  classical
  let W := {x // x∈U}
  have hh : ∀ v : W, ∃ p : W, ∃ m : Mat F, rules v.val=.binary p.val m :=
    no_ready_binary rules U h
  choose p m hpm using hh
  obtain ⟨v,hv⟩ := hne
  obtain ⟨n,hn,xs,hnext,hclose,hinj⟩ := simple_cycle p (⟨v,hv⟩ : W)
  obtain ⟨c,hc'⟩ := assign_simple_cycle hc p m n hn xs hnext hclose hinj
  let C : Finset V := (Finset.univ : Finset (Fin n)).image (fun i => (xs i.val).val)
  have hCU : C⊆U := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact (xs i.val).property
  have hCne : C.Nonempty := ⟨(xs 0).val,Finset.mem_image.mpr ⟨⟨0,hn⟩,Finset.mem_univ _,rfl⟩⟩
  have hcindex : ∀ i<n, (xs i).val∈C := fun i hi => Finset.mem_image.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  let b : V→Line E := fun z => if hz : z∈C then c ⟨z,hCU hz⟩ else a z
  have hsmall : U\C ⊂ U := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.sdiff_subset,?_⟩
    intro he
    obtain ⟨z,hz⟩ := hCne
    have : z∈U\C := he.symm ▸ hCU hz
    exact (Finset.mem_sdiff.mp this).2 hz
  refine ⟨U\C,hsmall,b,?_⟩
  intro z hz
  by_cases hzC : z∈C
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hzC
    subst z
    have hpC : (p (xs i.val)).val∈C := by
      rw [hnext i.val i.isLt]
      by_cases hlt : i.val+1<n
      · exact hcindex _ hlt
      · have hEq : i.val+1=n := by omega
        rw [hEq,hclose]
        exact hcindex 0 hn
    have hr : rules (xs i.val).val=.binary (p (xs i.val)).val (m (xs i.val)) := hpm _
    rw [hr]
    constructor
    · exact fun hp => (Finset.mem_sdiff.mp hp).2 hpC
    · have hba : b (xs i.val).val=c (xs i.val) := by simp [b,hcindex _ i.isLt]
      have hbp : b (p (xs i.val)).val=c (p (xs i.val)) := by simp [b,hpC]
      simpa only [Holds,hba,hbp] using hc' i.val i.isLt
  · have hzU : z∉U := fun hu => hz (Finset.mem_sdiff.mpr ⟨hu,hzC⟩)
    obtain ⟨hr,hzhold⟩ := ha z hzU
    have hba : b z=a z := by simp [b,hzC]
    cases he : rules z with
    | free => exact ⟨trivial,trivial⟩
    | unary c d => exact ⟨trivial,by simpa only [he,Holds,hba] using hzhold⟩
    | binary parent m =>
      have hpU : parent∉U := by simpa [he,Ready] using hr
      have hpC : parent∉C := fun h => hpU (hCU h)
      have hbp : b parent=a parent := by simp [b,hpC]
      exact ⟨fun hp => hpU (Finset.mem_sdiff.mp hp).1,by simpa only [he,Holds,hba,hbp] using hzhold⟩

/-- Full existence for every finite raw owner-indexed matched P¹ system,
no cycle, decomposition, ordering, or coordinate witnesses supplied. -/
theorem solve_rules
    (hc : Fintype.card E=Fintype.card F^2) (rules : V→Rule F V) :
    ∃ a : V→Line E, ∀ v, Holds a v (rules v) := by
  classical
  have fill : ∀ U : Finset V, ∀ a : V→Line E, Partial rules U a →
      ∃ b : V→Line E, ∀ v, Holds b v (rules v) := by
    intro U
    refine Finset.strongInductionOn U ?_
    intro U ih a ha
    by_cases hem : U.Nonempty
    · by_cases hr : ∃ v∈U, Ready U (rules v)
      · obtain ⟨v,hv,hvready⟩ := hr
        obtain ⟨b,hb⟩ := ready_finite_extend rules U a ha v hv hvready
        exact ih (U.erase v) (Finset.erase_ssubset hv) b hb
      · obtain ⟨T,hT,b,hb⟩ := cycle_finite_extend hc rules U a ha hem hr
        exact ih T hT b hb
    · refine ⟨a,?_⟩
      intro v
      exact (ha v (fun hv => hem ⟨v,hv⟩)).2
  exact fill Finset.univ (fun _ => defaultLine) (by intro v hv; simp at hv)

#print axioms ready_finite_extend
#print axioms no_ready_binary
#print axioms cycle_finite_extend
#print axioms solve_rules
end ATG.PaperIVLocal1078
