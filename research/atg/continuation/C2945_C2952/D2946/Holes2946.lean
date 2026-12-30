import Std
namespace ATG.Holes2946

-- Bounded elementarity reflects actual bounded SAT witnesses; a
-- represented NO cannot exploit omission of all ambient Val witnesses.
theorem ambient_no (HV : α → Prop) (MV : β → Prop) (_embed : α → β)
    (reflect : (∃ w, MV w) → ∃ w, HV w)
    (no : ∀ w, ¬ HV w) : ¬ ∃ w, MV w := by
  intro h
  obtain ⟨w, hw⟩ := reflect h
  exact no w hw

theorem ambient_yes (HV : α → Prop) (MV : β → Prop) (embed : α → β)
    (preserve : ∀ w, HV w → MV (embed w))
    (yes : ∃ w, HV w) : ∃ w, MV w := by
  obtain ⟨w,hw⟩ := yes
  exact ⟨embed w,preserve w hw⟩

def walk (sign : List Bool → Option Bool) : Nat → List Bool → Option (List Bool)
  | 0,p => some p
  | k+1,p =>
    match sign (p++[false]) with
    | none => none
    | some yes => walk sign k (p++[!yes])

def goodPath (sign : List Bool → Option Bool) (p : List Bool) : List Bool → Prop
  | [] => True
  | b::bs => sign (p++[false])=some (!b) ∧ goodPath sign (p++[b]) bs

theorem walk_exact (sign : List Bool → Option Bool) (p x : List Bool)
    (h : goodPath sign p x) :
    walk sign x.length p=some (p++x) := by
  induction x generalizing p with
  | nil => simp [walk]
  | cons b bs ih =>
    change sign (p++[false])=some (!b) ∧ goodPath sign (p++[b]) bs at h
    simp only [List.length_cons,walk,h.1,Bool.not_not]
    rw [ih _ h.2,List.append_assoc]
    rfl

-- Different image words encoded in fixed output-unit header yield
-- distinct omitted raw queries, when f is a permutation.
theorem bad_queries_injective (f : α → β) (query : α → γ) (decode : γ → β)
    (hf : ∀ x y, f x=f y → x=y)
    (hc : ∀ x, decode (query x)=f x) :
    ∀ x y, query x=query y → x=y := by
  intro x y e
  apply hf
  rw [←hc x,←hc y,e]

-- If every represented x is in ambient success set, any bounded
-- witness-reflecting explicit materialized circuit for that behavior
-- contradicts ambient failure. No cardinality of the submodel claimed.
theorem no_materialized (Represented Success CircuitSuccess : α → Prop)
    (same : ∀ x, CircuitSuccess x ↔ Success x)
    (thin : ∀ x, Represented x → Success x)
    (reflect : (∃ x, ¬CircuitSuccess x) → ∃ x, Represented x ∧ ¬CircuitSuccess x)
    (bad : ∃ x, ¬Success x) : False := by
  have h : ∃ x, ¬CircuitSuccess x := by
    obtain ⟨x,hx⟩ := bad
    exact ⟨x,fun h => hx ((same x).mp h)⟩
  obtain ⟨x,hx,hbad⟩ := reflect h
  exact hbad ((same x).mpr (thin x hx))

-- Exact dichotomy: a failed represented permutation seed whose query
-- construction uses any represented index forces index omission.
theorem omitted_index (RepSeed : α → Prop) (RepIndex : Nat → Prop)
    (RepQuery : γ → Prop) (Good : γ → Prop)
    (query : α → Nat → γ) (x : α) (i n : Nat)
    (hx : RepSeed x)
    (closed : RepSeed x → RepIndex i → RepQuery (query x i))
    (correct : RepQuery (query x i) → Good (query x i))
    (hi : i<n) (bad : ¬Good (query x i)) :
    i<n ∧ ¬RepIndex i := by
  exact ⟨hi,fun h => bad (correct (closed hx h))⟩

#print axioms ambient_no
#print axioms ambient_yes
#print axioms walk_exact
#print axioms bad_queries_injective
#print axioms no_materialized
#print axioms omitted_index
end ATG.Holes2946
