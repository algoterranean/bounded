import RecipePhysicalSize
import BinaryPVFOL
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin

/-! Every full numerical-advice term can be flattened to one fixed
formed term with the seed and finitely many independently bounded
numeric advice coordinates. The dependent sum of child advice slots
is reindexed into a finite tuple. No computability of the chosen
advice functions is required. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation ATG.BinaryPVFOL Filter
noncomputable section
set_option maxHeartbeats 1800000

structure FlatRecipe where
  n : Nat
  term : Term (n+1)
  exp : Fin n → Nat

def evalFlat (f : FlatRecipe) (m : Nat) (a : Fin f.n→Nat) : Nat :=
  evalTerm f.term (push (seed m) a)

def FlatNames (x : Seq) : Prop :=
  ∃ f : FlatRecipe, ∃ a : Fin f.n → Seq,
    (∀ j m,a j m≤(m+2)^(f.exp j)) ∧
    ∀ m,x m=evalFlat f m (fun j=>a j m)

theorem eval_rename_exact {n m : Nat} (r : Fin n→Fin m) (t : Term n) (x : Args m) :
    evalTerm (renameTerm r t) x=evalTerm t (x∘r) := by
  rw [←standard_value, value_rename,standard_value]

def childSlots {n : Nat} (f : Fin n→FlatRecipe) := Σ j : Fin n, Fin (f j).n

instance {n : Nat} (f : Fin n→FlatRecipe) : Fintype (childSlots f) := by
  unfold childSlots
  infer_instance

def slotCount {n : Nat} (f : Fin n→FlatRecipe) : Nat := Fintype.card (childSlots f)
def slotEquiv {n : Nat} (f : Fin n→FlatRecipe) : childSlots f ≃ Fin (slotCount f) :=
  Fintype.equivFin (childSlots f)

def childRename {n : Nat} (f : Fin n→FlatRecipe) (j : Fin n) :
    Fin ((f j).n+1)→Fin (slotCount f+1) :=
  Fin.cases 0 (fun k=>((slotEquiv f) ⟨j,k⟩).succ)

def combineFlat {n : Nat} (c : Code n) (f : Fin n→FlatRecipe) : FlatRecipe where
  n := slotCount f
  term := .app c (fun j=>renameTerm (childRename f j) (f j).term)
  exp := fun i=>let s:childSlots f := (slotEquiv f).symm i; (f s.1).exp s.2

def combineAdvice {n : Nat} (f : Fin n→FlatRecipe) (a : (j:Fin n)→Fin (f j).n→Seq) :
    Fin (slotCount f)→Seq :=
  fun i=>let s:childSlots f := (slotEquiv f).symm i; a s.1 s.2

theorem combineAdvice_bound {n : Nat} (c : Code n) (f : Fin n→FlatRecipe)
    (a : (j:Fin n)→Fin (f j).n→Seq) (ha:∀ j k m,a j k m≤(m+2)^((f j).exp k)) :
    ∀ i m,combineAdvice f a i m≤(m+2)^((combineFlat c f).exp i) := by
  intro i m
  exact ha ((slotEquiv f).symm i).1 ((slotEquiv f).symm i).2 m

theorem combineFlat_exact {n : Nat} (c : Code n) (f : Fin n→FlatRecipe)
    (a : (j:Fin n)→Fin (f j).n→Seq) (m : Nat) :
    evalFlat (combineFlat c f) m (fun i=>combineAdvice f a i m) =
      evalCode c (fun j=>evalFlat (f j) m (fun k=>a j k m)) := by
  unfold evalFlat combineFlat
  rw [evalTerm]
  congr 1
  funext j
  rw [eval_rename_exact]
  congr 1
  funext i
  cases i using Fin.cases
  · rfl
  · rename_i k
    change combineAdvice f a ((slotEquiv f) ⟨j,k⟩) m=a j k m
    unfold combineAdvice
    rw [Equiv.symm_apply_apply]

theorem core_flat {x : Seq} (h : CoreRep x) : FlatNames x := by
  induction h with
  | seed =>
    exact ⟨⟨0,.var 0,Fin.elim0⟩,Fin.elim0,fun j=>Fin.elim0 j,fun _=>rfl⟩
  | advice a ha =>
    obtain ⟨k,hk⟩:=ha
    exact ⟨⟨1,.var 1,fun _=>k⟩,fun _=>a,fun _=>hk,fun _=>rfl⟩
  | formed c r h ih =>
    choose f a ha he using ih
    refine ⟨combineFlat c f,combineAdvice f a,combineAdvice_bound c f a ha,?_⟩
    intro m
    rw [combineFlat_exact]
    exact congrArg (evalCode c) (funext (fun j=>he j m))

/-- Each represented element is one fixed formed term applied to seed
and arbitrary polynomial numeric advice. This assertion is modulo the
actual chosen ultrafilter, and is not a uniform interpreter. -/
theorem represented_flat (U : Ultrafilter Nat) {x : Seq} (h : represented U x) :
    ∃ f : FlatRecipe, ∃ a : Fin f.n→Seq,
      (∀ j m,a j m≤(m+2)^(f.exp j)) ∧
      ∀ᶠ m in (U : Filter Nat), x m=evalFlat f m (fun j=>a j m) := by
  obtain ⟨r,hr,he⟩:=h
  obtain ⟨f,a,ha,hr⟩:=core_flat hr
  exact ⟨f,a,ha,he.mono (fun m h=>h.trans (hr m))⟩

#print axioms eval_rename_exact
#print axioms combineAdvice_bound
#print axioms combineFlat_exact
#print axioms core_flat
#print axioms represented_flat
end
end ATG.AdviceNative2431
