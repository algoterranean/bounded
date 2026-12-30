import ERAlias3116
import Residual3124
namespace G3132
open ATG.PaperII Root3111 G3116 G3124

/-- A circuit-coordinate guard may be certified by a refutation of the
    actual paid defining CNF, observation units and opposite output.
    The observation circuit need NOT replay the entire output DAG. -/
theorem projected_literal (D:CNF)(S:Clause)(v:Literal)(n:Nat)(a:Word)
    (ha:n≤a.length)
    (hD:Selector.bodyTrue D a)(hS:Assigned a S)
    (hb:Bounded (obligation (D++S.map (fun l=>[l])) [v]) n)
    (r:ERRefute (obligation (D++S.map (fun l=>[l])) [v]) n):
    litTrue a v=true := by
  have h : Selector.bodyTrue (D++S.map (fun l=>[l])) a := by
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · exact hD c hc
    · obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hc
      exact ⟨l,by simp,hS l hl⟩
  obtain ⟨l,hl,ht⟩:=er_entails _ [v] n a ha hb h r
  simp at hl
  simpa [hl] using ht

theorem projected_guards (D:CNF)(S V:Clause)(a:Word)(hD:Selector.bodyTrue D a)
    (hS:Assigned a S)
    (cert:∀ v∈V,∃ n,n≤a.length∧
      Bounded (obligation (D++S.map (fun l=>[l])) [v]) n ∧
      ERRefute (obligation (D++S.map (fun l=>[l])) [v]) n):
    Assigned a V := by
  intro v hv
  obtain ⟨n,hn,hb,hr⟩:=cert v hv
  exact projected_literal D S v n a hn hD hS hb hr

/-- The selected false physical clause is recovered from certified source
    coordinates, not assumed to remain false on an arbitrary replay. -/
theorem projected_bad_clause (D E:CNF)(S:Clause)(a w:Word)
    (hD:Selector.bodyTrue D a)(hS:Assigned a S)
    (C:Clause)(hc:C∈E)(m:Literal→Literal)
    (bound:∀ l∈C,l.zeroBasedName<w.length)
    (maps:∀ l∈C,litTrue a (m l)=litTrue w (neg l))
    (cert:∀ v∈C.map m,∃ n,n≤a.length∧
      Bounded (obligation (D++S.map (fun l=>[l])) [v]) n ∧
      ERRefute (obligation (D++S.map (fun l=>[l])) [v]) n):
    RawParser.verify (encodeCNF E) (w++[true])=false := by
  have H:=projected_guards D S (C.map m) a hD hS cert
  cases h:RawParser.verify (encodeCNF E) (w++[true]) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨u,hu,F,hF,hs⟩ := (RawParser.verify_iff _ _).mp h
    have he:=RawParser.formula_encoding_injective hF
    subst F
    have hw:u=w:=List.append_cancel_right hu
    subst u
    obtain ⟨l,hl,ht⟩:=((Selector.semantic_iff _ _).mp hs).2 C hc
    have hn:=H (m l) (List.mem_map.mpr ⟨l,hl,rfl⟩)
    rw [maps l hl] at hn
    have hf:litTrue w l=false:=(neg_true_iff w l (bound l hl)).mp hn
    simp_all

#print axioms projected_literal
#print axioms projected_guards
#print axioms projected_bad_clause
end G3132
