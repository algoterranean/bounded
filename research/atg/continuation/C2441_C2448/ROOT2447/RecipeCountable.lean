import AdviceRosterFinite
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Countable.Basic
import Mathlib.Data.List.OfFn

/-! Countably many actual finite formed-code recipe trees, despite
uncountably many possible coordinate advice sequences. This is a
mathematical enumeration, not a uniformly paid evaluator. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation
noncomputable section
set_option maxHeartbeats 1600000

mutual
inductive TreeCode where
  | node : Nat → TreeForest → TreeCode
inductive TreeForest where
  | nil
  | cons : TreeCode → TreeForest → TreeForest
end

deriving instance Countable for TreeCode, TreeForest

def forestList : List TreeCode → TreeForest
  | [] => .nil
  | x::xs => .cons x (forestList xs)

theorem forestList_injective : Function.Injective forestList := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [forestList]
  | cons a as ih =>
    intro b h
    cases b with
    | nil => contradiction
    | cons b bs =>
      simp only [forestList,TreeForest.cons.injEq] at h
      rw [h.1,ih h.2]

def forestFin {n : Nat} (f : Fin n → TreeCode) : TreeForest :=
  forestList (List.ofFn f)

theorem forestFin_injective {n : Nat} : Function.Injective (@forestFin n) := by
  intro a b h
  have hh := forestList_injective h
  exact List.ofFn_injective hh

mutual
def codeTree : {n : Nat} → Code n → TreeCode
  | _,.zero => .node 0 .nil
  | _,.succ => .node 1 .nil
  | _,.add => .node 2 .nil
  | _,.mul => .node 3 .nil
  | _,.len => .node 4 .nil
  | _,.msp => .node 5 .nil
  | _,.smash => .node 6 .nil
  | _,.compose t => .node 7 (.cons (termTree t) .nil)
  | _,.notation g h0 h1 b => .node 8 (.cons (codeTree g) (.cons (codeTree h0) (.cons (codeTree h1) (.cons (codeTree b) .nil))))
def termTree : {n : Nat} → Term n → TreeCode
  | _,.var j => .node 0 (.cons (.node j.val .nil) .nil)
  | _, @Term.app m n c ts => .node 1 (.cons (.node n .nil) (.cons (codeTree c) (forestFin (fun j => termTree (ts j)))))
end

mutual
theorem codeTree_inj : {n : Nat} → (a b : Code n) → codeTree a=codeTree b → a=b
  | _,.zero,b,h => by cases b <;> simp_all [codeTree]
  | _,.succ,b,h => by cases b <;> simp_all [codeTree]
  | _,.add,b,h => by cases b <;> simp_all [codeTree]
  | _,.mul,b,h => by cases b <;> simp_all [codeTree]
  | _,.len,b,h => by cases b <;> simp_all [codeTree]
  | _,.msp,b,h => by cases b <;> simp_all [codeTree]
  | _,.smash,b,h => by cases b <;> simp_all [codeTree]
  | _,.compose t,b,h => by
    cases b <;> simp_all [codeTree]
    rename_i u
    exact termTree_inj t u h
  | _,.notation g h0 h1 b,c,h => by
    cases c <;> simp_all [codeTree]
    rename_i G H0 H1 B
    exact ⟨codeTree_inj g G h.1,codeTree_inj h0 H0 h.2.1,codeTree_inj h1 H1 h.2.2.1,codeTree_inj b B h.2.2.2⟩
theorem termTree_inj : {n : Nat} → (a b : Term n) → termTree a=termTree b → a=b
  | _,.var i,b,h => by
    cases b <;> simp_all [termTree]
    exact Fin.ext h
  | _,@Term.app m n c ts,b,h => by
    cases b with
    | var i => simp [termTree] at h
    | @app _ k d us =>
      simp only [termTree,TreeCode.node.injEq,TreeForest.cons.injEq,true_and,and_true] at h
      obtain ⟨hArity,hCode,hForest⟩ := h
      subst k
      have hc := codeTree_inj c d hCode
      subst d
      have htrees := forestFin_injective hForest
      congr 1
      funext j
      exact termTree_inj (ts j) (us j) (congrFun htrees j)
end

instance codeCountable (n : Nat) : Countable (Code n) :=
  (show Function.Injective (@codeTree n) from fun _ _ => codeTree_inj _ _).countable
instance termCountable (n : Nat) : Countable (Term n) :=
  (show Function.Injective (@termTree n) from fun _ _ => termTree_inj _ _).countable

def recipeTreeCode : RecipeTree → TreeCode
  | .seed => .node 0 .nil
  | .advice k => .node 1 (.cons (.node k .nil) .nil)
  | @RecipeTree.formed n c rs =>
      .node 2 (.cons (.node n .nil) (.cons (codeTree c) (forestFin (fun j => recipeTreeCode (rs j)))))

theorem recipeTreeCode_inj : (a b : RecipeTree) → recipeTreeCode a=recipeTreeCode b → a=b
  | .seed,b,h => by cases b <;> simp_all [recipeTreeCode]
  | .advice k,b,h => by cases b <;> simp_all [recipeTreeCode]
  | @RecipeTree.formed n c rs,b,h => by
    cases b with
    | seed => simp [recipeTreeCode] at h
    | advice k => simp [recipeTreeCode] at h
    | @formed k d us =>
      simp only [recipeTreeCode,TreeCode.node.injEq,TreeForest.cons.injEq,true_and,and_true] at h
      obtain ⟨hArity,hCode,hForest⟩ := h
      subst k
      have hc := codeTree_inj c d hCode
      subst d
      have htrees := forestFin_injective hForest
      congr 1
      funext j
      exact recipeTreeCode_inj (rs j) (us j) (congrFun htrees j)

instance : Countable RecipeTree :=
  (show Function.Injective recipeTreeCode from fun _ _ => recipeTreeCode_inj _ _).countable

theorem recipe_enumeration : ∃ g : Nat → RecipeTree, Function.Surjective g := by
  letI : Nonempty RecipeTree := ⟨.seed⟩
  exact exists_surjective_nat RecipeTree

#print axioms codeTree_inj
#print axioms termTree_inj
#print axioms recipeTreeCode_inj
#print axioms recipe_enumeration
end
end ATG.AdviceNative2431
