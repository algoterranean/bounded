import BatchChain

/-! Additional concrete roster compiler layer: eliminate the abstract
RosterCoverage assumption at the level of actual historical raw parsing
and bounded menu data. The native FP machine realization of this explicit
algorithm is still separate.
-/
namespace ATG.PaperII.BatchModel
open ATG.PaperII

def legalRoster (r : Recipe Raw) (m : Nat) : List Raw :=
  (images r m).filter (fun F => (RawParser.parse F).isSome)

theorem legalRoster_iff (r : Recipe Raw) (m : Nat) (F : Raw) :
    F ∈ legalRoster r m ↔ F ∈ images r m ∧ (RawParser.parse F).isSome = true := by
  simp [legalRoster]

theorem legalRoster_length_le (r : Recipe Raw) (m : Nat) :
    (legalRoster r m).length ≤ (m+2)^(menuExponent r.exponents) :=
  Nat.le_trans (List.length_filter_le _ _) (images_length_le r m)

theorem legal_recipe_coverage (recipes : Nat → Recipe Raw) (U : Large Nat)
    (F : Nat → Raw) (rep : Rep U recipes F)
    (legal : U.mem (fun m => (RawParser.parse (F m)).isSome = true)) :
    ∃ k, U.mem (fun m => F m ∈ legalRoster (recipes k) m) := by
  obtain ⟨k,a,ha,he⟩ := rep
  refine ⟨k,U.mono (fun m hm => ?_) (U.inter he legal)⟩
  apply (legalRoster_iff _ _ _).2
  refine ⟨?_,hm.2⟩
  rw [hm.1]
  exact image_mem _ _ _ (ha m)

/-- The genuinely executed literal matching stage scans the explicit row list.
No lookup of ambient SAT, and no arbitrary semantic equality. -/
def firstLiteral : List Row → Raw → Option Row
  | [], _ => none
  | r::rs, F => if r.raw = F then some r else firstLiteral rs F

theorem firstLiteral_sound (rows : List Row) (F : Raw) (r : Row)
    (h : firstLiteral rows F = some r) : r ∈ rows ∧ r.raw = F := by
  induction rows with
  | nil => simp [firstLiteral] at h
  | cons s rows ih =>
    by_cases he : s.raw = F
    · simp [firstLiteral,he] at h
      subst r
      exact ⟨by simp,he⟩
    · simp [firstLiteral,he] at h
      exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

theorem firstLiteral_complete (rows : List Row) (F : Raw)
    (hf : F ∈ rows.map Row.raw) : ∃ r, firstLiteral rows F = some r := by
  induction rows with
  | nil => simp at hf
  | cons s rows ih =>
    by_cases he : s.raw = F
    · exact ⟨s,by simp [firstLiteral,he]⟩
    · have htail : F ∈ rows.map Row.raw := by
        simpa [List.mem_cons,show F ≠ s.raw from Ne.symm he] using hf
      obtain ⟨r,hr⟩ := ih htail
      exact ⟨r,by simp [firstLiteral,he,hr]⟩

/-- Cost of the literal scan measured in number of actual equality checks.
For a fixed roster generator this is bounded by the polynomial menu size. -/
def comparisons : List Row → Raw → Nat
  | [], _ => 0
  | r::rs, F => if r.raw = F then 1 else 1+comparisons rs F

theorem comparisons_le (rows : List Row) (F : Raw) :
    comparisons rows F ≤ rows.length := by
  induction rows with
  | nil => simp [comparisons]
  | cons r rs ih =>
    by_cases he : r.raw = F <;> simp [comparisons,he] <;> omega

theorem pack_match (R : Checker) (m : Nat) (G : List Raw) (p : Pack)
    (hp : ValidPack R m G p) (F : Raw) (hf : F ∈ G) :
    ∃ r, firstLiteral p.rows F = some r ∧ r.raw = F ∧ r ∈ p.rows := by
  have hh : F ∈ p.rows.map Row.raw := hp.1.symm ▸ hf
  obtain ⟨r,hr⟩ := firstLiteral_complete _ _ hh
  obtain ⟨hm,he⟩ := firstLiteral_sound _ _ _ hr
  exact ⟨r,hr,he,hm⟩

theorem legal_pack_scan_bound (R : Checker) (m : Nat) (r : Recipe Raw) (p : Pack)
    (hp : ValidPack R m (legalRoster r m) p) (F : Raw) :
    comparisons p.rows F ≤ (m+2)^(menuExponent r.exponents) := by
  have hlen : p.rows.length = (legalRoster r m).length := by
    rw [←hp.1]
    simp
  exact Nat.le_trans (comparisons_le _ _) (hlen ▸ legalRoster_length_le r m)

#print axioms legalRoster_iff
#print axioms legalRoster_length_le
#print axioms legal_recipe_coverage
#print axioms firstLiteral_sound
#print axioms firstLiteral_complete
#print axioms comparisons_le
#print axioms pack_match
#print axioms legal_pack_scan_bound
end ATG.PaperII.BatchModel
