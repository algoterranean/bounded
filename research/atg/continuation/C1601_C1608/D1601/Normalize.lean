import PaperII
namespace ATG.PaperII.Normalize1601
open ATG.PaperII
/-- Literal original executable marked verifier implies every unit literal
is actually true in its marker-stripped assignment. -/
theorem actual_unit {F a bits : Word} {f : CNF} {l : Literal}
    (hp : RawParser.parse F = some f)
    (hb : RawParser.stripMarker a = some bits)
    (hv : RawParser.verify F a = true)
    (hm : [l] ∈ f) : litTrue bits l = true := by
  simp [RawParser.verify,hp,hb,semanticVerify] at hv
  have hcl := hv.2 [l] hm
  simpa using hcl

/-- Actual raw parsed clause and ordinary unit-propagation consequence. -/
theorem actual_forced {F a bits : Word} {f : CNF} {c : List Literal} {l : Literal}
    (hp : RawParser.parse F = some f)
    (hb : RawParser.stripMarker a = some bits)
    (hv : RawParser.verify F a = true) (hc : c ∈ f)
    (other : ∀ k, k ∈ c → k ≠ l → litTrue bits k = false) :
    litTrue bits l = true := by
  simp [RawParser.verify,hp,hb,semanticVerify] at hv
  obtain ⟨k,hk,htrue⟩ := hv.2 c hc
  by_cases e : k=l
  · simpa [e] using htrue
  · have hfalse := other k hk e
    rw [hfalse] at htrue
    contradiction

/-- Guarded rewrite preserves a winning disjunction once original Q is
retained on the real replies, and auxiliary views are used only in terms. -/
theorem guarded_transfer {I : Type} (Old New : I → Prop)
    (winning : ¬ ∀ i, Old i)
    (rewrite : ∀ i, (∀ j, New j) → (New i → Old i)) :
    ¬ ∀ i, New i := by
  intro pass
  exact winning (fun i=>rewrite i pass (pass i))

/-- View equivalence under the real guard, not validity of proxy itself. -/
theorem proxy_suffix {Z K : Type} (Q : Z → Prop) (view : Z → Z)
    (old new : Z → K)
    (definition : ∀ z, new z=old (view z))
    (invariant : ∀ z, Q z → old z=old (view z))
    (z : Z) (h : Q z) : old z=new z := by rw [definition];exact invariant z h
#print axioms actual_unit
#print axioms actual_forced
#print axioms guarded_transfer
end ATG.PaperII.Normalize1601
