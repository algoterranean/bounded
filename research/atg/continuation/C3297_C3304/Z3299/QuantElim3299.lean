import Std
namespace ATG.QuantElim3299
variable {A S:Type}

def localTruth (fs:List (S→A→Bool))(s:S)(a:A) : Bool :=
  fs.all (fun f=>f s a)
def elim (existsQ:Bool)(dom:List A)(fs:List (S→A→Bool))(s:S) : Bool :=
  if existsQ then dom.any (localTruth fs s) else dom.all (localTruth fs s)

theorem existential_exact (dom:List A)(fs:List (S→A→Bool))(s:S) :
    elim true dom fs s=true ↔ ∃ a∈dom,localTruth fs s a=true := by
  simp [elim,List.any_eq_true]
theorem universal_exact (dom:List A)(fs:List (S→A→Bool))(s:S) :
    elim false dom fs s=true ↔ ∀ a∈dom,localTruth fs s a=true := by
  simp [elim,List.all_eq_true]

theorem witness_lookup {A:Type}(d:List A)(p:A→Bool)(b:Bool)
    (h:∃ a∈d,p a=b) :
    ∃ a, d.find? (fun a=>p a==b)=some a ∧ a∈d ∧ p a=b := by
  obtain ⟨a,ha,hp⟩:=h
  cases he:d.find? (fun a=>p a==b) with
  | none =>
    have hn:=List.find?_eq_none.mp he a ha
    simp [hp] at hn
  | some a' =>
    have hm:=List.mem_of_find?_eq_some he
    have hh:=List.find?_some he
    exact ⟨a',rfl,hm,by simpa using hh⟩

/-- The pointer condition is only needed when the current mover
controls the desired truth bit. -/
theorem restore_local (existsQ:Bool)(dom:List A)(fs:List (S→A→Bool))(s:S)
    (a:A)(ha:a∈dom)(goal:Bool)
    (h:elim existsQ dom fs s=goal)
    (ptr:existsQ=goal→localTruth fs s a=goal) :
    localTruth fs s a=goal := by
  cases existsQ <;> cases goal
  · exact ptr rfl
  · exact (universal_exact dom fs s).mp h a ha
  · have hn : ¬localTruth fs s a=true := by
      intro ht
      have ht':= (existential_exact dom fs s).mpr ⟨a,ha,ht⟩
      simp [h] at ht'
    cases he:localTruth fs s a
    · rfl
    · exact False.elim (hn he)
  · exact ptr rfl

/-- With untouched conjunction already false, any choice preserves
falsity.  Otherwise local restoration suffices. -/
theorem restore_global (existsQ:Bool)(dom:List A)(fs:List (S→A→Bool))(s:S)
    (a:A)(ha:a∈dom)(goal rest:Bool)
    (h:(rest && elim existsQ dom fs s)=goal)
    (ptr:existsQ=goal→elim existsQ dom fs s=goal→localTruth fs s a=goal) :
    (rest && localTruth fs s a)=goal := by
  cases rest with
  | false =>
    simp at h
    cases goal <;> simp_all
  | true =>
    simp at h ⊢
    exact restore_local existsQ dom fs s a ha goal h (fun he=>ptr he h)

theorem true_pointer (dom:List A)(fs:List (S→A→Bool))(s:S)
    (h:elim true dom fs s=true) :
    ∃ a∈dom,localTruth fs s a=true := (existential_exact dom fs s).mp h

theorem false_pointer (dom:List A)(fs:List (S→A→Bool))(s:S)
    (h:elim false dom fs s=false) :
    ∃ a∈dom,localTruth fs s a=false := by
  classical
  apply Classical.byContradiction
  intro hn
  have hall : ∀ a∈dom,localTruth fs s a=true := by
    intro a ha
    cases he:localTruth fs s a
    · exact False.elim (hn ⟨a,ha,he⟩)
    · rfl
  have ht:=(universal_exact dom fs s).mpr hall
  simp [h] at ht

#print axioms existential_exact
#print axioms universal_exact
#print axioms witness_lookup
#print axioms restore_local
#print axioms restore_global
#print axioms true_pointer
#print axioms false_pointer
end ATG.QuantElim3299
