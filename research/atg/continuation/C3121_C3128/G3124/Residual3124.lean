import ERAlias3116
import FunctionalAlias3103
namespace G3124
open ATG.PaperII Root3111 G3116 Root3103

/-- The entire exact physical Val test factors through retained clauses,
    on any full-width assignment, not only a coherent lifted one. -/
theorem retained_iff (B E:CNF)(a:Word)
    (ha:a.length=formulaWidth E)
    (sub:∀ c∈B,c∈E)
    (cover:∀ c∈E,c∈B ∨ (∃ l∈c,neg l∈c) ∨
      ∃ n,n≤a.length∧Bounded (obligation B c) n∧ERRefute (obligation B c) n):
    RawParser.verify (encodeCNF E) (a++[true])=true ↔ Selector.bodyTrue B a := by
  constructor
  · intro h
    obtain ⟨w,hw,F,hF,hv⟩ := (RawParser.verify_iff _ _).mp h
    have he := RawParser.formula_encoding_injective hF
    subst F
    have hw' : w=a := List.append_cancel_right hw
    subst w
    intro c hc
    exact ((Selector.semantic_iff _ _).mp hv).2 c (sub c hc)
  · intro h
    exact physical_er_sound B E a ha h cover

/-- Every rejected exact-width candidate has an actual false retained
    clause. No clause of the proof ledger is part of the challenge. -/
theorem retained_bad (B E:CNF)(a:Word)
    (ha:a.length=formulaWidth E)
    (sub:∀ c∈B,c∈E)
    (cover:∀ c∈E,c∈B ∨ (∃ l∈c,neg l∈c) ∨
      ∃ n,n≤a.length∧Bounded (obligation B c) n∧ERRefute (obligation B c) n)
    (bad:RawParser.verify (encodeCNF E) (a++[true])=false):
    ∃ c∈B,∀ l∈c,litTrue a l=false := by
  classical
  by_cases h : ∃ c∈B,∀ l∈c,litTrue a l=false
  · exact h
  · have hb:Selector.bodyTrue B a := by
      intro c hc
      by_cases hc':SatClause a c
      · exact hc'
      · exfalso
        apply h
        refine ⟨c,hc,?_⟩
        intro l hl
        cases ht:litTrue a l
        · rfl
        · exact False.elim (hc' ⟨l,hl,ht⟩)
    have hv := (retained_iff B E a ha sub cover).mpr hb
    simp_all

/-- Arbitrary physical coordinates, even gapped or out of order. -/
theorem gate_body_iff (a:Word)(i j z:Nat)(hi:i<a.length)(hj:j<a.length)
    (hz:z<a.length)(f:Bool→Bool→Bool) :
    Selector.bodyTrue (gates i j z f) a ↔ a[z]=f a[i] a[j] := by
  constructor
  · intro h
    have hc:gcl i j z f a[i] a[j]∈gates i j z f := by
      cases a[i] <;> cases a[j] <;> simp [gates]
    obtain ⟨l,hl,ht⟩:=h _ hc
    simp only [gcl,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · simp [litTrue,List.getElem?_eq_getElem hi] at ht
    · simp [litTrue,List.getElem?_eq_getElem hj] at ht
    · simpa [litTrue,List.getElem?_eq_getElem hz] using ht
  · intro he c hc
    simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hc
    have sat (x y:Bool):SatClause a (gcl i j z f x y) := by
      by_cases hx:a[i]=x
      · by_cases hy:a[j]=y
        · exact ⟨⟨z,f x y⟩,by simp [gcl],by simp [litTrue,List.getElem?_eq_getElem hz,he,hx,hy]⟩
        · exact ⟨⟨j,!y⟩,by simp [gcl],by cases y <;> cases hjv:a[j] <;> simp_all [litTrue,List.getElem?_eq_getElem hj]⟩
      · exact ⟨⟨i,!x⟩,by simp [gcl],by cases x <;> cases hiv:a[i] <;> simp_all [litTrue,List.getElem?_eq_getElem hi]⟩
    rcases hc with rfl|rfl|rfl|rfl <;> exact sat _ _

/-- A single mismatching functional definition is enough for a literal
    invalidity certificate; no evaluation of arbitrary ER proof bytes. -/
theorem gate_mismatch_bad (B E:CNF)(a:Word)
    (sub:∀ c∈B,c∈E)
    (i j z:Nat)(hi:i<a.length)(hj:j<a.length)(hz:z<a.length)
    (f:Bool→Bool→Bool)(hG:∀ c∈gates i j z f,c∈B)
    (bad:a[z]≠f a[i] a[j]) :
    RawParser.verify (encodeCNF E) (a++[true])=false := by
  cases h:RawParser.verify (encodeCNF E) (a++[true]) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨w,hw,F,hF,hv⟩ := (RawParser.verify_iff _ _).mp h
    have he := RawParser.formula_encoding_injective hF
    subst F
    have hw' : w=a := List.append_cancel_right hw
    subst w
    apply bad
    apply (gate_body_iff a i j z hi hj hz f).mp
    intro c hc
    exact ((Selector.semantic_iff _ _).mp hv).2 c (sub c (hG c hc))

#print axioms retained_iff
#print axioms retained_bad
#print axioms gate_body_iff
#print axioms gate_mismatch_bad
end G3124
