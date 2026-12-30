import PaperIIPCMNativeCert
namespace ATG.PaperII.Edge2788
open PCMNativeCert

/-- Actual historical parser assignment projection for arbitrary deleted clauses.
    The target may have lower width; its marked assignment is truncated. -/
theorem raw_delete (f g : CNF) (sub : ∀ c ∈ f, c ∈ g)
    (a : Word) (ha : RawParser.verify (encodeCNF g) (a++[true]) = true) :
    RawParser.verify (encodeCNF f) (a.take (formulaWidth f) ++ [true]) = true := by
  rw [Selector.marked_exact] at ha ⊢
  obtain ⟨hlen,hbody⟩ := (Selector.semantic_iff _ _).mp ha
  apply Selector.restrict_verifies
  · rw [hlen]
    apply Selector.width_le
    intro c hc l hl
    have h := Selector.literal_lt_width (sub c hc) hl
    omega
  · intro c hc
    exact hbody c (sub c hc)

def markProjection (f : CNF) (a : Word) : Word :=
  a.take (formulaWidth f) ++ [true]

/-- Total FP-style projection can operate directly on the marked physical
    witness, rather than a semantic existential output. -/
theorem marked_delete (f g : CNF) (sub : ∀ c ∈ f, c ∈ g)
    (a : Word) (ha : RawParser.verify (encodeCNF g) a = true) :
    RawParser.verify (encodeCNF f) (markProjection f a) = true := by
  obtain ⟨bits,hmark,hf,henc,hval⟩ := (RawParser.verify_iff _ _).mp ha
  have he : g=hf := RawParser.formula_encoding_injective henc.symm
  rw [← he] at hval
  have hwidth : formulaWidth f ≤ bits.length := by
    rw [(Selector.semantic_iff _ _).mp hval |>.1]
    apply Selector.width_le
    intro c hc l hl
    have h := Selector.literal_lt_width (sub c hc) hl
    omega
  have heq : (bits++[true]).take (formulaWidth f) = bits.take (formulaWidth f) :=
    List.take_append_of_le_length hwidth
  unfold markProjection
  rw [← hmark,heq]
  exact raw_delete f g sub bits ((Selector.marked_exact _ _).trans hval)

structure Edge where
  parent : CNF
  extra : CNF
  pcert : Cert
  ccert : Cert

def child (e : Edge) : CNF := e.parent ++ e.extra

def bad (code : Word) (d cap : Nat) (e : Edge) : Bool :=
  deg e.pcert == d && deg e.ccert == d &&
  tau e.pcert ≤ cap && tau e.ccert ≤ cap &&
  decision code (encodeCNF e.parent) e.pcert == some false &&
  decision code (encodeCNF (child e)) e.ccert == some true

/-- Actual checker local sign inconsistency with represented witness
    correctness premises, not a generic abstract label. -/
theorem bad_impossible (code : Word) (d cap : Nat) (e : Edge)
    (yes : decision code (encodeCNF (child e)) e.ccert = some true →
           ∃ a, RawParser.verify (encodeCNF (child e)) a = true)
    (no : decision code (encodeCNF e.parent) e.pcert = some false →
          ∀ a, RawParser.verify (encodeCNF e.parent) a = false) :
    bad code d cap e = false := by
  cases h : bad code d cap e with
  | false => rfl
  | true =>
    simp [bad,Bool.and_eq_true] at h
    obtain ⟨a,ha⟩ := yes h.2
    have hp := marked_delete e.parent (child e)
      (fun c hc => List.mem_append_left _ hc) a ha
    have hn := no h.1.2 (markProjection e.parent a)
    rw [hn] at hp
    contradiction

def firstBad (code : Word) (d cap : Nat) (edges : List Edge) : Option Edge :=
  edges.find? (bad code d cap)

theorem scan_miss (code : Word) (d cap : Nat) (edges : List Edge)
    (h : firstBad code d cap edges = none) :
    ∀ e ∈ edges, bad code d cap e = false := by
  simpa [firstBad,List.find?_eq_none] using h

/-- Fully timed root NO and terminal YES forces a violating adjacent pair,
    without selecting an entire satisfying witness or assuming monotone bits. -/
theorem boundary (s : Nat→Bool) (m : Nat)
    (hr : s 0=false) (ht : s m=true) :
    ∃ i<m, s i=false ∧ s (i+1)=true := by
  induction m with
  | zero => simp_all
  | succ m ih =>
    cases hm : s m with
    | false => exact ⟨m,by omega,hm,ht⟩
    | true => obtain ⟨i,hi,h0,h1⟩ := ih hm
              exact ⟨i,by omega,h0,h1⟩

theorem scan_sound (code : Word) (d cap : Nat) (edges : List Edge)
    (yes : ∀ e ∈ edges, decision code (encodeCNF (child e)) e.ccert = some true →
           ∃ a, RawParser.verify (encodeCNF (child e)) a = true)
    (no : ∀ e ∈ edges, decision code (encodeCNF e.parent) e.pcert = some false →
          ∀ a, RawParser.verify (encodeCNF e.parent) a = false) :
    firstBad code d cap edges = none := by
  apply (List.find?_eq_none).mpr
  intro e he
  rw [bad_impossible code d cap e (yes e he) (no e he)]
  decide

/-- A finite ambient witness path with all leaf constraints fixed must
    cross either a missing/untimely row or an actual local sign reversal. -/
theorem boundary_or_timeout (s : Nat → Option Bool) (m : Nat)
    (hr : s 0 = some false) (ht : s m = some true) :
    (∃ i≤m, s i = none) ∨
    (∃ i<m, s i = some false ∧ s (i+1) = some true) := by
  induction m with
  | zero => simp_all
  | succ m ih =>
    cases hm : s m with
    | none => exact Or.inl ⟨m,by omega,hm⟩
    | some b =>
      cases b
      · exact Or.inr ⟨m,by omega,hm,ht⟩
      · rcases ih hm with ⟨i,hi,hs⟩ | ⟨i,hi,h0,h1⟩
        · exact Or.inl ⟨i,by omega,hs⟩
        · exact Or.inr ⟨i,by omega,h0,h1⟩

#print axioms scan_sound
#print axioms boundary_or_timeout
#print axioms raw_delete
#print axioms marked_delete
#print axioms bad_impossible
#print axioms scan_miss
#print axioms boundary
end ATG.PaperII.Edge2788
