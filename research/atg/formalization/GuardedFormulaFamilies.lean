import GuardedGateFamilies
import ChoiceHull
import CoordinateResourceModel

namespace ATG.GuardedGateCompiler
open ATG.CoordinateResourcePrograms ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.BoundedFormulaCircuit ATG.BoundedCircuitComposition ATG.BoundedSelectorEval ATG.TwoSorted
noncomputable section

theorem termBound_mono {a b : Nat} (h : a≤b) (t : NTerm) :
    termBound a t≤termBound b t := by
  induction t with
  | var | length => exact h
  | zero | one => rfl
  | add x y hx hy => exact Nat.add_le_add hx hy
  | mul x y hx hy => exact Nat.mul_le_mul hx hy

theorem widthBound_mono (p : Formula) {a b : Nat} (h : a≤b) :
    widthBound a p≤widthBound b p := by
  induction p generalizing a b with
  | truth | falsum | eq | le | bit => rfl
  | strEq => exact Nat.add_le_add_right h _
  | not p hp => exact Nat.add_le_add_right (hp h) _
  | and p q hp hq | or p q hp hq | implies p q hp hq =>
    exact Nat.add_le_add_right (Nat.add_le_add (hp h) (hq h)) _
  | allLE t p hp | someLE t p hp =>
    have ht := termBound_mono h t
    exact Nat.add_le_add (Nat.add_le_add_right ht _) (hp (Nat.add_le_add_right (Nat.add_le_add h ht) 1))

theorem widthBound_growth (p : Formula) {B : Nat→Nat} (hB : Growth B) :
    Growth (fun n=>widthBound (B n) p) := by
  induction p generalizing B with
  | truth | falsum | eq | le | bit => exact growth_const 2
  | strEq => exact growth_add hB (growth_const 2)
  | not p hp => exact growth_add (hp hB) (growth_const 2)
  | and p q hp hq | or p q hp hq | implies p q hp hq =>
    exact growth_add (growth_add (hp hB) (hq hB)) (growth_const 2)
  | allLE t p hp | someLE t p hp =>
    have ht := termBound_growth hB t
    exact growth_add (growth_add ht (growth_const 1))
      (hp (growth_add (growth_add hB ht) (growth_const 1)))

abbrev NumF (m : Nat) (H : Nat→Nat) (N : Nat→List Bool→Nat→Nat) :=
  Family m H (fun n X (q : Nat×Nat)=>q.2=N n X q.1)
abbrev StrF (m : Nat) (H : Nat→Nat) (S : Nat→List Bool→Nat→List Bool) :=
  Family m H (fun n X (q : Nat×Nat)=>rawBit q.2 (S n X q.1))

def augmentedF {m : Nat} {H : Nat→Nat} {N : Nat→List Bool→Nat→Nat} {S : Nat→List Bool→Nat→List Bool}
    (A : NumF m H N) (B : StrF m H S) (l : Nat) :
    Family m H (fun n X (q : Nat×Nat)=>bits (augmented l (N n X) (S n X)) q.1 q.2) := by
  let F := Family.choose (fun _ (q : Nat×Nat)=>decide (q.1<l)) B
    (A.reindex (fun _ (q : Nat×Nat)=>(q.1-l,q.2)))
  apply F.congr
  intro n X hx q
  change (if decide (q.1<l) then rawBit q.2 (S n X q.1) else q.2=N n X (q.1-l)) ↔ _
  by_cases h : q.1<l
  · simp [h,bits,augmented,rawBit]
  · simp [h,bits,augmented,numWord_bit]

theorem subst_read_eq (g : Gate) :
    substGate (fun j i=>Gate.read j i) g=g := by
  induction g with
  | const | read => rfl
  | neg g ih => simp [substGate,ih]
  | all k f ih | any k f ih => simp [substGate,ih]

/-- Actual variable numeric and string families plug into the ordinary
bounded formula circuit with computed canonical string lengths. -/
def evalF {m : Nat} {H : Nat→Nat} {N : Nat→List Bool→Nat→Nat} {S : Nat→List Bool→Nat→List Bool}
    (A : NumF m H N) (B : StrF m H S) (p : Formula)
    (L : Nat→Nat) (hL : Growth L)
    (hn : ∀ n X,X.length≤n+2→∀ j,N n X j≤L n)
    (hs : ∀ n X,X.length≤n+2→∀ j,Canon (S n X j) ∧ (S n X j).length≤L n) :
    Family m H (fun n X (_ : Unit)=>Eval raw (N n X) (S n X) p) := by
  classical
  let k := Classical.choose (ATG.TwoSorted.ChoiceHull.formula_has_scope p)
  have hk := Classical.choose_spec (ATG.TwoSorted.ChoiceHull.formula_has_scope p)
  let C n := L n+2+widthBound (L n) p
  let F := augmentedF A B k
  refine F.compose (fun n (_ : Unit)=>variableFormula (L n) k k (numTag k) p)
    (max 3 (formulaDepth p)+2*k+2*k) C
    (growth_add (growth_add hL (growth_const 2)) (widthBound_growth p hL)) ?_ ?_ ?_
  · intro n a
    exact variableFormula_depth p _ _ _ _ _ (fun _ _=>by cases max 3 (formulaDepth p) <;> trivial)
      (Nat.le_max_left ..) (Nat.le_max_right ..)
  · intro n a
    apply variableFormula_fan
    · intro j v; trivial
    · dsimp [C]; omega
    · dsimp [C]; omega
    · dsimp [C]; omega
  · intro n X hx a
    have hh := composedFormula_correct (bits (augmented k (N n X) (S n X)))
      (fun j i=>Gate.read j i) p (L n) k k (N n X) (S n X) hk
      (fun j _=>hn n X hx j) (fun j _=>(hs n X hx j).1) (fun j _=>(hs n X hx j).2)
      (fun _ _=>Iff.rfl)
    rwa [subst_read_eq] at hh

def selectF {m : Nat} {H : Nat→Nat} {N : Nat→List Bool→Nat→Nat} {S : Nat→List Bool→Nat→List Bool}
    (A : NumF m H N) (B : StrF m H S) (t : NTerm) (p : Formula)
    (L : Nat→Nat) (hL : Growth L)
    (hn : ∀ n X,X.length≤n+2→∀ j,N n X j≤L n)
    (hs : ∀ n X,X.length≤n+2→∀ j,Canon (S n X j) ∧ (S n X j).length≤L n) :
    Family m H (fun n X w=>w=select t p (N n X) (S n X)) := by
  classical
  let k := Classical.choose (ATG.TwoSorted.ChoiceHull.formula_has_scope (.someLE t p))
  have hk := Classical.choose_spec (ATG.TwoSorted.ChoiceHull.formula_has_scope (.someLE t p))
  let W n := termBound (L n) t
  let C n := L n+W n+2+widthBound (L n+W n) p+widthBound (L n) (.someLE t p)
  let D := max 3 (formulaDepth p+5)
  let F := augmentedF A B k
  have hW : Growth W := termBound_growth hL t
  refine F.compose (fun n w=>if w≤W n then variableSelector t p (L n) k k (numTag k) w else .const false)
    (D+2*k+2*k) C
    (growth_add (growth_add (growth_add (growth_add hL hW) (growth_const 2))
      (widthBound_growth p (growth_add hL hW))) (widthBound_growth (.someLE t p) hL)) ?_ ?_ ?_
  · intro n w
    by_cases hw : w≤W n
    · simp only [hw,if_true]
      exact variableSelector_depth t p _ _ _ _ _ w (fun _ _=>by cases D <;> trivial)
        (Nat.le_max_left ..) (Nat.le_max_right ..)
    · simp only [hw,if_false]
      cases D <;> cases k <;> trivial
  · intro n w
    by_cases hw : w≤W n
    · simp only [hw,if_true]
      have hh := widthBound_mono p (Nat.add_le_add_left hw (L n))
      apply variableSelector_fan
      · intro j v; trivial
      · dsimp [C]; omega
      · dsimp [C]; omega
      · dsimp [C] at *; omega
      · dsimp [C]; omega
      · dsimp [C]; omega
    · simp only [hw,if_false]
      trivial
  · intro n X hx w
    by_cases hw : w≤W n
    · simp only [hw,if_true]
      have hh := composedSelector_correct (bits (augmented k (N n X) (S n X)))
        (fun j i=>Gate.read j i) t p (L n) k k w (N n X) (S n X) hk
        (fun j _=>hn n X hx j) (fun j _=>(hs n X hx j).1) (fun j _=>(hs n X hx j).2)
        (fun _ _=>Iff.rfl)
      rw [subst_read_eq] at hh
      exact hh.trans eq_comm
    · simp only [hw,if_false]
      have hb : select t p (N n X) (S n X)≤W n := (select_fits t p (N n X) (S n X)).trans (by
        rw [←tv_correct]
        exact tv_bound (hn n X hx) (fun j=>(hs n X hx j).2) t)
      simp only [ATG.BoundedFormulaCircuit.holds,Bool.false_eq_true]
      constructor
      · exact False.elim
      · intro h; omega

#print axioms termBound_mono
#print axioms widthBound_mono
#print axioms widthBound_growth
end
end ATG.GuardedGateCompiler

namespace ATG.GuardedGateCompiler
open ATG.CoordinateResourcePrograms ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.BoundedFormulaCircuit ATG.BoundedCircuitComposition ATG.BoundedSelectorEval ATG.TwoSorted
noncomputable section

def compF {m : Nat} {H : Nat→Nat} {N : Nat→List Bool→Nat→Nat} {S : Nat→List Bool→Nat→List Bool}
    {b : Nat→List Bool→Nat}
    (A : NumF m H N) (B : StrF m H S) (V : Family m H (fun n X w=>w=b n X)) (p : Formula)
    (L : Nat→Nat) (hL : Growth L)
    (hn : ∀ n X,X.length≤n+2→∀ j,N n X j≤L n)
    (hs : ∀ n X,X.length≤n+2→∀ j,Canon (S n X j) ∧ (S n X j).length≤L n)
    (hb : ∀ n X,X.length≤n+2→b n X≤L n) :
    Family m H (fun n X w=>rawBit w (trim (ATG.BoundedSelectorEval.comp p (N n X) (S n X) (b n X)))) := by
  classical
  let k := Classical.choose (ATG.TwoSorted.ChoiceHull.formula_has_scope p)
  have hk := Classical.choose_spec (ATG.TwoSorted.ChoiceHull.formula_has_scope p)
  let N' (n : Nat) (X : List Bool) (j : Nat) := if j=k then b n X else N n X j
  let A' : NumF m H N' := (Family.choose (fun _ (q : Nat×Nat)=>decide (q.1=k))
    (V.reindex (fun _ (q : Nat×Nat)=>q.2)) A).congr
      (fun n X hx q=>by unfold N'; by_cases h : q.1=k <;> simp [h])
  let F := augmentedF A' B k
  let t : NTerm := .var k
  let C n := L n+2+widthBound (L n+L n) p
  let D := max 3 (formulaDepth p+1)
  have hscope : formulaScoped (k+1) k (.someLE t p) := by
    refine ⟨by simp [t,termScoped], ATG.TwoSorted.ChoiceHull.formula_scope_mono p (by omega) (by omega) hk⟩
  have hn' (n : Nat) (X : List Bool) (hx : X.length≤n+2) (j : Nat) : N' n X j≤L n := by
    unfold N'; split <;> first | exact hb n X hx | exact hn n X hx j
  -- Must place string slots first, then k+1 number slots: augmentedF uses k string slots.
  refine F.compose (fun n w=>if w≤L n then variableComp t p (L n) (k+1) k (numTag k) w else .const false)
    (D+2*k+2*(k+1)) C
    (growth_add (growth_add hL (growth_const 2)) (widthBound_growth p (growth_add hL hL))) ?_ ?_ ?_
  · intro n w
    by_cases hw : w≤L n
    · simp only [hw,if_true]
      exact variableComp_depth t p _ _ _ _ _ w (fun _ _=>by cases D <;> trivial)
        (Nat.le_max_left ..) (Nat.le_max_right ..)
    · simp only [hw,if_false]
      cases D <;> cases k <;> trivial
  · intro n w
    by_cases hw : w≤L n
    · simp only [hw,if_true]
      have hh := widthBound_mono p (Nat.add_le_add_left hw (L n))
      apply variableComp_fan
      · intro j v; trivial
      · dsimp [C]; omega
      · dsimp [C]; omega
      · dsimp [C]; omega
    · simp only [hw,if_false]; trivial
  · intro n X hx w
    rw [ATG.CoordinateResourcePrograms.comp_word_bit]
    by_cases hw : w≤L n
    · simp only [hw,if_true]
      have hh := composedComp_correct (bits (augmented k (N' n X) (S n X)))
        (fun j i=>Gate.read j i) t p (L n) (k+1) k w (N' n X) (S n X) hscope
        (fun j _=>hn' n X hx j) (fun j _=>(hs n X hx j).1) (fun j _=>(hs n X hx j).2)
        (fun _ _=>Iff.rfl)
      rw [subst_read_eq] at hh
      rw [hh]
      have ht : tn (N' n X) (S n X) t=b n X := by simp [t,tn,N']
      rw [ht]
      apply and_congr_right
      intro _
      have he : Agree k (N' n X) (N n X) := by
        intro j hj; simp [N',show j≠k by omega]
      exact formula_local p (ATG.TwoSorted.ChoiceHull.formula_scope_mono p (k':=k+1) (l':=k) (by omega) le_rfl hk)
        (agree_push he w) (fun _ _=>rfl)
    · simp only [hw,if_false,ATG.BoundedFormulaCircuit.holds,Bool.false_eq_true]
      have h := hb n X hx
      constructor
      · exact False.elim
      · intro h'; omega

end
end ATG.GuardedGateCompiler
