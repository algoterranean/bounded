/-!
L1034: abstract actual-witness case analysis AFTER bounded predictor and
self-indexed existential raw query have been supplied. No claim here about
the recursion theorem, selector ordinal, blacklist, guard evaluator,
native compiler, U or existence of any coatom. All structures below
consist of genuinely valid represented words and actual transformations.
-/

namespace WitnessGateDiagonal

universe u v w
variable {WB : Type u} {WF : Type v} {WA : Type w}
variable {B : WB → Prop} {F : WF → Prop} {A : WA → Prop}

abbrev BW (B : WB → Prop) := {w : WB // B w}
abbrev FW (F : WF → Prop) := {w : WF // F w}
abbrev AW (A : WA → Prop) := {w : WA // A w}

/-- A valid real B core whose predictor-selected valid upper map can take
    any genuine F witness and produce a genuine anchor witness. -/
structure UpperCore (B : WB → Prop) (F : WF → Prop) (A : WA → Prop) where
  core : BW B
  solve : FW F → AW A

/-- In the lower case the true lower candidate produces a genuine F word.
    Actual disjunction decoding supplies A directly or an extracted real
    upper-selected B core. Its valid upper map can use the SAME F word. -/
def lowerCase
    (lower : BW B → FW F)
    (decode : FW F → Sum (AW A) (UpperCore B F A))
    (bw : BW B) : AW A :=
  let fw := lower bw
  match decode fw with
  | Sum.inl aw => aw
  | Sum.inr upper => upper.solve fw

/-- In the upper case an actual predictor yields an F word (lower choice)
    or a genuine upper-selected B core (upper choice). Inject that core
    into the self-indexed existential disjunct, then apply the true upper
    candidate to the ORIGINAL B core and genuine F witness. -/
def upperCase
    (upper : BW B → FW F → AW A)
    (predict : BW B → Sum (FW F) (UpperCore B F A))
    (inject : UpperCore B F A → FW F)
    (bw : BW B) : AW A :=
  let fw :=
    match predict bw with
    | Sum.inl fw => fw
    | Sum.inr h => inject h
  upper bw fw

/-- Existential form of the lower-branch map contradiction. -/
theorem lowerSolvesAll
    (lower : BW B → FW F)
    (decode : FW F → Sum (AW A) (UpperCore B F A)) :
    ∀ bw : WB, B bw → ∃ aw : WA, A aw := by
  intro bw valid
  let ans := lowerCase lower decode ⟨bw, valid⟩
  exact ⟨ans.val, ans.property⟩

/-- Existential form of the upper-branch map contradiction. -/
theorem upperSolvesAll
    (upper : BW B → FW F → AW A)
    (predict : BW B → Sum (FW F) (UpperCore B F A))
    (inject : UpperCore B F A → FW F) :
    ∀ bw : WB, B bw → ∃ aw : WA, A aw := by
  intro bw valid
  let ans := upperCase upper predict inject ⟨bw, valid⟩
  exact ⟨ans.val, ans.property⟩

#print axioms lowerCase
#print axioms upperCase
#print axioms lowerSolvesAll
#print axioms upperSolvesAll

end WitnessGateDiagonal
