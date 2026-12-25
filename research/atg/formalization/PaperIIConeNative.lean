import PaperII

/-! Actual marked raw finite disjunction. Malformed input formulas are
replaced by [[]], a genuine contradiction. The circuit/FP compilation
of these operations is separate from their executable correctness. -/
namespace ATG.PaperII.ConeNative
open RawParser Selector

def normalized (w : Word) : CNF := (parse w).getD [[]]
def D (z : List Word) : Word := encodeCNF (family (z.map normalized))

def extract (z : List Word) (w : Word) : Option (Nat × Word) := do
  let a ← stripMarker w
  let (i,b) ← project (z.map normalized) a
  pure (i,b++[true])

def embed (z : List Word) (i : Nat) (w : Word) : Word :=
  match stripMarker w with
  | none => []
  | some a => familyInject (z.map normalized) i a ++ [true]

theorem normalize_reject (w a : Word)
    (h : semanticVerify (normalized w) a = true) :
    parse w = some (normalized w) := by
  unfold normalized at *
  cases hp : parse w with
  | none => simp [hp,emptyClause_semantic_reject] at h
  | some f => simp

theorem extract_correct (z : List Word) (w : Word)
    (h : verify (D z) w = true) :
    ∃ i f b, extract z w = some (i,b) ∧ z[i]? = some f ∧ verify f b = true := by
  obtain ⟨a,ha,c,hc,hv⟩ := (verify_iff _ _).mp h
  have he : c = family (z.map normalized) := formula_encoding_injective hc
  subst c
  obtain ⟨i,f,b,hex,hf,hb⟩ := family_project (z.map normalized) a hv
  have hmap : z[i]?.map normalized = some f := by simpa using hf
  cases hzi : z[i]? with
  | none => simp [hzi] at hmap
  | some g =>
    have hgf : normalized g = f := by simpa [hzi] using hmap
    subst f
    refine ⟨i,g,b++[true],?_,hzi,?_⟩
    · simp [extract,(stripMarker_iff w a).mpr ha,hex]
    · unfold verify
      rw [normalize_reject g b hb, (stripMarker_iff _ _).mpr rfl]
      exact hb

theorem embed_correct (z : List Word) (i : Nat) (f w : Word)
    (hf : z[i]? = some f) (hv : verify f w = true) :
    verify (D z) (embed z i w) = true := by
  obtain ⟨a,ha,g,hg,hv'⟩ := (verify_iff _ _).mp hv
  have hn : normalized f = g := by simp [normalized,(parse_iff _ _).mpr hg]
  have hlist : (z.map normalized)[i]? = some g := by simp [hf,hn]
  rw [embed,(stripMarker_iff w a).mpr ha,D,marked_exact]
  exact family_inject (z.map normalized) i g a hlist hv'

theorem empty_reject (w : Word) : verify (D []) w = false := by
  cases h : verify (D []) w
  · rfl
  · obtain ⟨i,f,b,_,hf,_⟩ := extract_correct [] w h
    simp at hf

theorem raw_disj_sat (z : List Word) :
    (∃ w, verify (D z) w = true) ↔
    ∃ (i : Nat) (f w : Word), z[i]? = some f ∧ verify f w = true := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨i,f,b,_,hf,hb⟩ := extract_correct z w hw
    exact ⟨i,f,b,hf,hb⟩
  · rintro ⟨i,f,w,hf,hw⟩
    exact ⟨embed z i w,embed_correct z i f w hf hw⟩

#print axioms normalize_reject
#print axioms extract_correct
#print axioms embed_correct
#print axioms empty_reject
#print axioms raw_disj_sat
end ATG.PaperII.ConeNative
