import Std
namespace Collection2627

/-- Every cap has an actual failing row, but every row has a real
receipt somewhere in the model. The bounded-index type is finitely
satisfiable and omitted when cap sequence is externally cofinal. -/
theorem omitted_bounded_type {I P : Type}
    (eligible : I → Prop) (Check : I → P → Prop)
    (Within : Nat → P → Prop)
    (mono : ∀ k l,k≤l → ∀ p,Within k p → Within l p)
    (cofinal : ∀ p,∃ k,Within k p)
    (missing : ∀ k,∃ i,eligible i ∧ ¬∃ p,Check i p ∧ Within k p)
    (tail : ∀ i,eligible i → ∃ p,Check i p) :
    (∀ ks : List Nat, ∃ i,eligible i ∧ ∀ k ∈ ks,¬∃ p,Check i p ∧ Within k p) ∧
    ¬ ∃ i,eligible i ∧ ∀ k,¬∃ p,Check i p ∧ Within k p := by
  constructor
  · intro ks
    have ub : ∃ l,∀ k∈ks,k≤l := by
      induction ks with
      | nil => exact ⟨0,by simp⟩
      | cons a as ih =>
        obtain ⟨l,hl⟩:=ih
        refine ⟨max a l,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hm
        · exact Nat.le_max_left ..
        · exact Nat.le_trans (hl k hm) (Nat.le_max_right ..)
    obtain ⟨l,hl⟩:=ub
    obtain ⟨i,hi,hn⟩:=missing l
    refine ⟨i,hi,?_⟩
    intro k hk hex
    obtain ⟨p,hp,hp'⟩:=hex
    exact hn ⟨p,hp,mono k l (hl k hk) p hp'⟩
  · rintro ⟨i,hi,hn⟩
    obtain ⟨p,hp⟩:=tail i hi
    obtain ⟨k,hk⟩:=cofinal p
    exact hn k ⟨p,hp,hk⟩

/-- A minimum receipt-length selector has cofinal range in the represented
length domain when actual prefix PIND witnesses an absent row at every cap. -/
theorem min_cofinal {I P L : Type} (eligible : I → Prop)
    (Check : I → P → Prop) (len : P → L) (lambda : I → L)
    (le : L → L → Prop)
    (minimum : ∀ i,eligible i → ∃ p,Check i p ∧ len p=lambda i)
    (missing : ∀ cap, ∃ i,eligible i ∧ ¬ ∃ p,Check i p ∧ le (len p) cap) :
    ∀ cap, ∃ i,eligible i ∧ ¬ le (lambda i) cap := by
  intro cap
  obtain ⟨i,hi,hn⟩:=missing cap
  obtain ⟨p,hp,he⟩:=minimum i hi
  refine ⟨i,hi,?_⟩
  intro h
  exact hn ⟨p,hp,he.symm ▸ h⟩

#print axioms omitted_bounded_type
#print axioms min_cofinal
end Collection2627
