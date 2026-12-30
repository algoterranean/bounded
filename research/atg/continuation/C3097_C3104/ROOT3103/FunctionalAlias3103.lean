import PaperII
namespace Root3103
open ATG.PaperII

def gcl (i j z : Nat) (f : Bool → Bool → Bool) (x y : Bool) : List Literal :=
  [⟨i,!x⟩, ⟨j,!y⟩, ⟨z,f x y⟩]
def gates (i j z : Nat) (f : Bool → Bool → Bool) : CNF :=
  [gcl i j z f false false,gcl i j z f false true,
   gcl i j z f true false,gcl i j z f true true]

/-- One literal truth-table clause is satisfied by the actual evaluated gate.
    The new assignment coordinate occurs exactly at the old width. -/
theorem gate_clause (a:Word) (i j:Nat) (hi:i<a.length) (hj:j<a.length)
    (f:Bool→Bool→Bool) (x y:Bool):
    ∃ l∈gcl i j a.length f x y,
      litTrue (a++[f a[i] a[j]]) l=true := by
  by_cases hx : a[i]=x
  · by_cases hy : a[j]=y
    · refine ⟨⟨a.length,f x y⟩,by simp [gcl],?_⟩
      simp [litTrue,hx,hy]
    · refine ⟨⟨j,!y⟩,by simp [gcl],?_⟩
      simp only [litTrue,List.getElem?_append_left hj,List.getElem?_eq_getElem hj]
      cases hh:a[j] <;> cases y <;> simp_all
  · refine ⟨⟨i,!x⟩,by simp [gcl],?_⟩
    simp only [litTrue,List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
    cases hh:a[i] <;> cases x <;> simp_all

/-- Exact width even if the four definition clauses are interleaved with
    the genuine original core. The new gate output is fresh at old width. -/
theorem extension_width (F F':CNF)(i j:Nat)(hi:i<formulaWidth F)(hj:j<formulaWidth F)
    (f:Bool→Bool→Bool)
    (hm:∀ c:List Literal,c∈F'↔c∈F∨c∈gates i j (formulaWidth F) f):
    formulaWidth F'=formulaWidth F+1 := by
  apply Nat.le_antisymm
  · apply Selector.width_le
    intro c hc l hl
    rcases (hm c).mp hc with hc|hc
    · have := Selector.literal_lt_width hc hl; omega
    · simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;>
        simp only [gcl,List.mem_cons,List.not_mem_nil,or_false] at hl <;>
        rcases hl with rfl|rfl|rfl <;> simp <;> omega
  · have hc : gcl i j (formulaWidth F) f false false ∈ F' :=
      (hm _).mpr (Or.inr (by simp [gates]))
    have h := Selector.literal_lt_width hc (show (⟨formulaWidth F,f false false⟩:Literal)∈
       gcl i j (formulaWidth F) f false false by simp [gcl])
    simpa using Nat.succ_le_of_lt h

/-- Interleaved fresh functional gate can be erased with actual witness
    projection, not merely SAT-decision equivalence. -/
theorem extension_project (F F':CNF)(i j:Nat)(hi:i<formulaWidth F)(hj:j<formulaWidth F)
    (f:Bool→Bool→Bool)(hm:∀c:List Literal,c∈F'↔c∈F∨c∈gates i j (formulaWidth F) f)
    (a:Word)(ha:semanticVerify F' a=true):semanticVerify F (a.take (formulaWidth F))=true := by
  obtain ⟨hlen,hbody⟩ := (Selector.semantic_iff _ _).mp ha
  rw [extension_width F F' i j hi hj f hm] at hlen
  apply Selector.restrict_verifies F a (by omega)
  intro c hc
  exact hbody c ((hm _).mpr (Or.inl hc))

/-- Lift a genuine canonical witness by exact evaluation; old coordinates
    are unchanged. Gate clauses can appear in any order in the physical raw. -/
theorem extension_lift (F F':CNF)(i j:Nat)(hi:i<formulaWidth F)(hj:j<formulaWidth F)
    (f:Bool→Bool→Bool)(hm:∀c:List Literal,c∈F'↔c∈F∨c∈gates i j (formulaWidth F) f)
    (a:Word)(ha:semanticVerify F a=true):
    ∃ w:Word, semanticVerify F' w=true ∧ w.take (formulaWidth F)=a := by
  obtain ⟨hlen,hbody⟩ := (Selector.semantic_iff _ _).mp ha
  have hia:i<a.length := by omega
  have hja:j<a.length := by omega
  let w:=a++[f a[i] a[j]]
  refine ⟨w, (Selector.semantic_iff _ _).mpr ⟨?_,?_⟩,?_⟩
  · rw [extension_width F F' i j hi hj f hm]
    simp [w,hlen]
  · intro c hc
    rcases (hm c).mp hc with hc|hc
    · obtain ⟨l,hl,ht⟩:=hbody c hc
      refine ⟨l,hl,?_⟩
      have hidx:l.zeroBasedName<a.length := by rw [hlen]; exact Selector.literal_lt_width hc hl
      simpa [w,litTrue,List.getElem?_append_left hidx] using ht
    · rw [←hlen] at hc
      simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> exact gate_clause a i j hia hja f _ _
  · simp [w,←hlen]

/-- Actual historical marked verifier equivalence is preserved, with an
    exact extension/restriction witness construction at each erased gate. -/
theorem marked_extension_iff (F F':CNF)(i j:Nat)(hi:i<formulaWidth F)(hj:j<formulaWidth F)
    (f:Bool→Bool→Bool)(hm:∀c:List Literal,c∈F'↔c∈F∨c∈gates i j (formulaWidth F) f):
    (∃ w,markedVerifierGraph (encodeCNF F') w)↔(∃ w,markedVerifierGraph (encodeCNF F) w) := by
  constructor
  · rintro ⟨w,a,ha,k,hk,hv⟩
    have he := RawParser.formula_encoding_injective hk
    subst k
    have h := extension_project F F' i j hi hj f hm a hv
    exact ⟨a.take (formulaWidth F)++[true],a.take (formulaWidth F),rfl,F,rfl,h⟩
  · rintro ⟨w,a,ha,k,hk,hv⟩
    have he := RawParser.formula_encoding_injective hk
    subst k
    obtain ⟨u,hu,_⟩ := extension_lift F F' i j hi hj f hm a hv
    exact ⟨u++[true],u,rfl,F',rfl,hu⟩

#print axioms gate_clause
#print axioms extension_width
#print axioms extension_project
#print axioms extension_lift
#print axioms marked_extension_iff
end Root3103
