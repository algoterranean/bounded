import Residual3124
namespace G3124
open ATG.PaperII Root3111 G3116 Root3103

structure Gate where
  i : Nat
  j : Nat
  z : Nat
  f : Bool→Bool→Bool

def Gate.good (g:Gate)(a:Word):Prop :=
    (a[g.z]?.getD false) = g.f (a[g.i]?.getD false) (a[g.j]?.getD false)

def Gate.rows (g:Gate):CNF := gates g.i g.j g.z g.f

theorem gate_good_iff (g:Gate)(a:Word)
    (hi:g.i<a.length)(hj:g.j<a.length)(hz:g.z<a.length):
    Selector.bodyTrue g.rows a ↔ g.good a := by
  simpa [Gate.good,Gate.rows,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hz] using
    (gate_body_iff a g.i g.j g.z hi hj hz g.f)

/-- Exact arbitrary retained ledger partition. Physical coordinates of the
    surviving clauses, prior to compact renaming, not proof-only variables. -/
theorem ledger_factor (B E C:CNF)(gs:List Gate)(a:Word)
    (ha:a.length=formulaWidth E)
    (sub:∀ c∈B,c∈E)
    (cover:∀ c∈E,c∈B ∨ (∃ l∈c,neg l∈c) ∨
      ∃ n,n≤a.length∧Bounded (obligation B c) n∧ERRefute (obligation B c) n)
    (part:∀ c:Clause,c∈B↔c∈C∨∃ g∈gs,c∈g.rows)
    (bd:∀ g∈gs,g.i<a.length∧g.j<a.length∧g.z<a.length):
    RawParser.verify (encodeCNF E) (a++[true])=true ↔
      Selector.bodyTrue C a ∧ ∀ g∈gs,g.good a := by
  rw [retained_iff B E a ha sub cover]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro c hc;exact h c ((part c).mpr (Or.inl hc))
    · intro g hg
      obtain ⟨hi,hj,hz⟩:=bd g hg
      apply (gate_good_iff g a hi hj hz).mp
      intro c hc
      exact h c ((part c).mpr (Or.inr ⟨g,hg,hc⟩))
  · rintro ⟨hC,hg⟩ c hc
    rcases (part c).mp hc with hc|⟨g,hm,hr⟩
    · exact hC c hc
    · obtain ⟨hi,hj,hz⟩:=bd g hm
      exact ((gate_good_iff g a hi hj hz).mpr (hg g hm)) c hr

#print axioms gate_good_iff
#print axioms ledger_factor
end G3124
