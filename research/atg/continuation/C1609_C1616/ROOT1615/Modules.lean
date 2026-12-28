import Std

namespace ROOT1615

-- The table is a characteristic tensor of actual extension witnesses.
def ExactTable (Val : B → W → Prop) (T : B → Bool) : Prop :=
  ∀ b, T b = true ↔ ∃ w, Val b w

theorem tensorProductExact {Val : I → B → W → Prop}
    {T : I → B → Bool} (h : ∀ i, ExactTable (Val i) (T i)) (b : B) :
    (∀ i, T i b = true) ↔ (∀ i, ∃ w, Val i b w) := by
  constructor
  · intro ht i
    exact (h i b).mp (ht i)
  · intro hv i
    exact (h i b).mpr (hv i)

theorem joinedSupportExact {Val : I → B → W → Prop}
    {T : I → B → Bool} (h : ∀ i, ExactTable (Val i) (T i))
    (GlobalVal : B → (I → W) → Prop)
    (glue : ∀ b ws, GlobalVal b ws ↔ ∀ i, Val i b (ws i)) :
    (∃ b, ∀ i, T i b = true) ↔ ∃ b ws, GlobalVal b ws := by
  constructor
  · rintro ⟨b, hb⟩
    have hv : ∀ i, ∃ w, Val i b w := (tensorProductExact h b).mp hb
    classical
    exact ⟨b, fun i => Classical.choose (hv i), (glue b _).mpr
      (fun i => Classical.choose_spec (hv i))⟩
  · rintro ⟨b, ws, hw⟩
    exact ⟨b, (tensorProductExact h b).mpr
      (fun i => ⟨ws i, (glue b ws).mp hw i⟩)⟩

theorem witnessedTableJoin {Val : I → B → W → Prop}
    {T : I → B → Bool} (pick : I → B → W)
    (verified : ∀ i b, T i b = true → Val i b (pick i b))
    (GlobalVal : B → (I → W) → Prop)
    (glue : ∀ b ws, (∀ i, Val i b (ws i)) → GlobalVal b ws)
    (b : B) (hb : ∀ i, T i b = true) :
    GlobalVal b (fun i => pick i b) :=
  glue b _ (fun i => verified i b (hb i))

theorem zeroProductNoWitness {Val : I → B → W → Prop}
    {T : I → B → Bool} (h : ∀ i, ExactTable (Val i) (T i))
    (GlobalVal : B → (I → W) → Prop)
    (project : ∀ b ws, GlobalVal b ws → ∀ i, Val i b (ws i))
    (zero : ∀ b, ∃ i, T i b = false) :
    ¬ ∃ b ws, GlobalVal b ws := by
  rintro ⟨b, ws, hw⟩
  obtain ⟨i, hi⟩ := zero b
  have htrue : T i b = true := (h i b).mpr ⟨ws i, project b ws hw i⟩
  simp [hi] at htrue

#print axioms tensorProductExact
#print axioms joinedSupportExact
#print axioms witnessedTableJoin
#print axioms zeroProductNoWitness
end ROOT1615
