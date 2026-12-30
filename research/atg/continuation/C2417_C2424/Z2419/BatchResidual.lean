import BatchAdvice

/-! Actual historical residual-OR compiler. Reuse the exact checked
selector fold in PaperII (including its polynomial raw size theorem),
with special cases for empty and literal one-row residual. -/
namespace ATG.PaperII.BatchModel
open ATG.PaperII

def parsed (F : Raw) : CNF := (RawParser.parse F).getD [[]]

theorem parsed_val (F w : Raw) :
    val (encodeCNF (parsed F)) w = val F w := by
  unfold val parsed
  cases hp : RawParser.parse F with
  | none => cases hw : RawParser.stripMarker w <;> simp [RawParser.verify,hp,RawParser.parse_complete,hw,emptyClause_semantic_reject]
  | some f => simp [RawParser.verify,hp,RawParser.parse_complete]

theorem parsed_marked_val (F a : Raw) :
    val F (a++[true]) = semanticVerify (parsed F) a := by
  rw [←parsed_val F]
  exact Selector.marked_exact _ _

/-- The singleton case is the exact raw word, not an equivalent CNF. -/
def residual : List Raw → Raw
  | [] => encodeCNF [[]]
  | [F] => F
  | F::G::rest => encodeCNF (Selector.family ((F::G::rest).map parsed))

def liftResidual : List Raw → Nat → Raw → Raw
  | [], _, w => w
  | [_], _, w => w
  | F::G::rest, j, w =>
      Selector.familyInject ((F::G::rest).map parsed) j
        ((RawParser.stripMarker w).getD []) ++ [true]

def projectResidual : List Raw → Raw → Option (Nat × Raw)
  | [], _ => none
  | [_], w => some (0,w)
  | F::G::rest, w =>
      ((RawParser.stripMarker w).bind
        (Selector.project ((F::G::rest).map parsed))).map
          (fun (j,a) => (j,a++[true]))

theorem lift_residual (L : List Raw) (j : Nat) (F w : Raw)
    (hF : L[j]? = some F) (hw : val F w = true) :
    val (residual L) (liftResidual L j w) = true := by
  cases L with
  | nil => simp at hF
  | cons head tail =>
    cases tail with
    | nil =>
      cases j with
      | zero =>
        have he : head=F := Option.some.inj hF
        simpa [liftResidual,residual,he] using hw
      | succ j => simp at hF
    | cons next rest =>
      obtain ⟨a,ha,h⟩:=(RawParser.verify_iff _ _).mp hw
      rw [←ha] at hw ⊢
      have hmap : ((head::next::rest).map parsed)[j]? = some (parsed F) := by
        rw [List.getElem?_map,hF]; rfl
      have hv := Selector.family_inject ((head::next::rest).map parsed) j
        (parsed F) a hmap ((parsed_marked_val _ _).symm ▸ hw)
      change val (encodeCNF (Selector.family ((head::next::rest).map parsed)))
        (Selector.familyInject ((head::next::rest).map parsed) j
          ((RawParser.stripMarker (a++[true])).getD []) ++ [true]) = true
      rw [(RawParser.stripMarker_iff _ _).2 rfl]
      exact (Selector.marked_exact _ _).trans hv

theorem project_residual (L : List Raw) (w : Raw)
    (hw : val (residual L) w = true) :
    ∃ j F a, projectResidual L w = some (j,a) ∧ L[j]? = some F ∧ val F a = true := by
  cases L with
  | nil =>
    obtain ⟨a,ha,f,hf,hsem⟩:=(RawParser.verify_iff _ _).mp hw
    have h : f=[[]] := RawParser.formula_encoding_injective hf
    rw [h,emptyClause_semantic_reject] at hsem
    contradiction
  | cons head tail =>
    cases tail with
    | nil => exact ⟨0,head,w,rfl,rfl,hw⟩
    | cons next rest =>
      have H := (RawParser.verify_iff _ _).mp hw
      obtain ⟨a,ha,f,hf,hsem⟩:=H
      have he : f=Selector.family ((head::next::rest).map parsed) :=
        RawParser.formula_encoding_injective hf
      rw [he] at hsem
      obtain ⟨j,g,b,hp,hj,hb⟩:=Selector.family_project _ _ hsem
      have hm := hj
      rw [List.getElem?_map] at hm
      cases hget : (head::next::rest)[j]? with
      | none => simp [hget] at hm
      | some F =>
        have hg : parsed F = g := Option.some.inj (by simpa [hget] using hm)
        refine ⟨j,F,b++[true],?_,hget,?_⟩
        · rw [←ha]
          simp only [projectResidual,(RawParser.stripMarker_iff _ _).mpr rfl,
            Option.bind_some,hp,Option.map_some]
        · rw [parsed_marked_val,hg]
          exact hb

theorem raw_residual_sat_iff (L : List Raw) :
    (∃ w, val (residual L) w = true) ↔
      ∃ (j : Nat) (F w : Raw), L[j]? = some F ∧ val F w = true := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨j,F,a,_,hf,ha⟩:=project_residual L w h
    exact ⟨j,F,a,hf,ha⟩
  · rintro ⟨j,F,w,hf,hw⟩
    exact ⟨liftResidual L j w,lift_residual L j F w hf hw⟩

theorem parsed_length_le (F : Raw) : (encodeCNF (parsed F)).length ≤ F.length + 7 := by
  unfold parsed
  cases hp : RawParser.parse F with
  | none => simp only [Option.getD_none]
            have h : (encodeCNF [[]]).length = 7 := by decide
            rw [h]; omega
  | some f =>
    simp only [Option.getD_some]
    rw [RawParser.parse_sound hp]
    omega

/-- Polynomial raw size can be bounded without assuming well-formed
rows. Malformed rows are interpreted by the actual parser as false. -/
def residualBudget (L : List Raw) : Nat := (L.map (fun F=>F.length + 7)).sum

theorem residual_budget (L : List Raw) :
    Selector.budget (L.map parsed) ≤ residualBudget L := by
  induction L with
  | nil => simp [Selector.budget,residualBudget]
  | cons F L ih =>
    simp [Selector.budget,residualBudget] at *
    have h:=parsed_length_le F
    omega

theorem residual_polynomial (L : List Raw) :
    (residual L).length ≤
      residualBudget L + 7 +
        residualBudget L*((residualBudget L+3)*(3*(residualBudget L+1)+6)+6) := by
  cases L with
  | nil => decide
  | cons F L =>
    cases L with
    | nil =>
      have h : F.length ≤ residualBudget [F] := by simp [residualBudget]
      exact Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    | cons G rest =>
      change (encodeCNF (Selector.family ((F::G::rest).map parsed))).length ≤ _
      have h := Selector.family_polynomial_size ((F::G::rest).map parsed)
      let n := Selector.budget ((F::G::rest).map parsed)
      let N := residualBudget (F::G::rest)
      have hn : n ≤ N := residual_budget _
      have hp : (n+3)*(3*(n+1)+6) ≤ (N+3)*(3*(N+1)+6) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hq : n*((n+3)*(3*(n+1)+6)+6) ≤ N*((N+3)*(3*(N+1)+6)+6) :=
        Nat.mul_le_mul hn (by omega)
      change (encodeCNF (Selector.family ((F::G::rest).map parsed))).length ≤ N + 7 + N*((N+3)*(3*(N+1)+6)+6)
      change (encodeCNF (Selector.family ((F::G::rest).map parsed))).length ≤ n + 7 + n*((n+3)*(3*(n+1)+6)+6) at h
      exact Nat.le_trans h (Nat.add_le_add (Nat.add_le_add_right hn 7) hq)

#print axioms parsed_val
#print axioms lift_residual
#print axioms project_residual
#print axioms raw_residual_sat_iff
#print axioms residual_polynomial
end ATG.PaperII.BatchModel
