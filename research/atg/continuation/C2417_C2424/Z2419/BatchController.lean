import BatchUltrafilter
namespace ATG.PaperII.BatchModel
open ATG.PaperII

/-- Actual executable pack checks, with literal roster equality. -/
def checkPack (R : Checker) (m : Nat) (L : List Raw) (p : Pack) : Bool :=
  (p.rows.map Row.raw == L) &&
  p.rows.all (fun r => (RawParser.parse r.raw).isSome) &&
  p.rows.all (fun r => !r.bit || val r.raw r.witness) &&
  ((negativeRaws p).isEmpty || R m (residual (negativeRaws p)) p.receipt)

theorem checkPack_exact (R : Checker) (m : Nat) (L : List Raw) (p : Pack) :
    checkPack R m L p = true ↔ ValidPack R m L p := by
  simp [checkPack,ValidPack,List.all_eq_true,Bool.and_eq_true,
    Bool.or_eq_true, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨⟨he,hl⟩,hw⟩,hn⟩
    exact ⟨he,hl,fun r hr hb => (hw r hr).resolve_left (by simp [hb]),fun h => hn.resolve_left h⟩
  · rintro ⟨he,hl,hw,hn⟩
    refine ⟨⟨⟨he,hl⟩,?_⟩,?_⟩
    · intro r hr
      by_cases hb : r.bit = true
      · exact Or.inr (hw r hr hb)
      · exact Or.inl (by cases h : r.bit <;> simp_all)
    · by_cases h : negativeRaws p = []
      · exact Or.inl h
      · exact Or.inr (hn h)

/-- Canonical roster uses all advice values, rejecting malformed raw
outputs before invoking BRCP. Valid raw input is left literal. -/
def roster (recipes : Nat → Recipe Raw) (i m : Nat) : List Raw :=
  (images (recipes i) m).filter (fun F => (RawParser.parse F).isSome)

theorem roster_contains (recipes : Nat → Recipe Raw) (i m : Nat)
    (a : List Nat) (ha : admissible m (recipes i).exponents a)
    (hf : (RawParser.parse ((recipes i).eval m a)).isSome = true) :
    (recipes i).eval m a ∈ roster recipes i m :=
  List.mem_filter.mpr ⟨image_mem _ _ _ ha,hf⟩

theorem guarded_coverage (recipes : Nat → Recipe Raw)
    (U : Large Nat) (F : Nat → Raw)
    (rF : Rep U recipes F) (well : U.mem (fun m => (RawParser.parse (F m)).isSome = true)) :
    ∃ i, U.mem (fun m => F m ∈ roster recipes i m) := by
  obtain ⟨i,a,ha,he⟩:=rF
  refine ⟨i,?_⟩
  apply U.mono _ (U.inter he well)
  intro m hm
  rw [hm.1] at *
  exact roster_contains recipes i m (a m) (ha m) hm.2

def acceptedMatch (R : Checker) (m : Nat) (F : Raw) (s : List Raw × Pack) : Option Row :=
  if checkPack R m s.1 s.2 then
    s.2.rows.find? (fun r => r.raw == F)
  else none

/-- Fixed finite prefix of the fair program-pair enumeration. The
first valid literal match is returned, not a global SAT oracle. -/
def scan (R : Checker) (m : Nat) (F : Raw) : List (List Raw × Pack) → Option Row
  | [] => none
  | s::ss => match acceptedMatch R m F s with
    | some r => some r
    | none => scan R m F ss

theorem acceptedMatch_exists (R : Checker) (m : Nat) (F : Raw) (s : List Raw × Pack)
    (hs : ValidPack R m s.1 s.2) (hf : F ∈ s.1) :
    ∃ r, acceptedMatch R m F s = some r := by
  have he := (checkPack_exact _ _ _ _).mpr hs
  unfold acceptedMatch
  simp only [he,if_true]
  rw [←hs.1] at hf
  obtain ⟨r,hr,heq⟩:=List.mem_map.mp hf
  cases h : s.2.rows.find? (fun r => r.raw == F) with
  | some t => exact ⟨t,rfl⟩
  | none =>
    have hn := List.find?_eq_none.mp h r hr
    simp [heq] at hn

theorem scan_exists (R : Checker) (m : Nat) (F : Raw) (ss : List (List Raw × Pack))
    (s : List Raw × Pack) (hin : s ∈ ss)
    (hs : ValidPack R m s.1 s.2) (hf : F ∈ s.1) :
    ∃ r, scan R m F ss = some r := by
  induction ss with
  | nil => simp at hin
  | cons head tail ih =>
    cases h : acceptedMatch R m F head with
    | some r => exact ⟨r,by simp [scan,h]⟩
    | none =>
      rcases List.mem_cons.mp hin with he | ht
      · rw [he] at hs hf
        obtain ⟨r,hr⟩:=acceptedMatch_exists R m F head hs hf
        rw [h] at hr; contradiction
      · obtain ⟨r,hr⟩:=ih ht
        exact ⟨r,by simp [scan,h,hr]⟩

#print axioms checkPack_exact
#print axioms roster_contains
#print axioms guarded_coverage
#print axioms acceptedMatch_exists
#print axioms scan_exists
end ATG.PaperII.BatchModel
