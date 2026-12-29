import AdviceRosterFinite
import NativeQuotient

/-! Instantiates the actual syntax adapter by the exact full advice hull;
no assumed numeric closure or quotient interface remains. SAT witness
compilation and packing remain independent obligations. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation ATG.BinaryPVCut Filter
open G2428
noncomputable section
set_option maxHeartbeats 1200000

def toLarge (U : Ultrafilter Nat) : G2420.Large where
  mem := fun p => ∀ᶠ m in (U : Filter Nat), p m
  whole := Filter.Eventually.of_forall (fun _ => trivial)
  proper := fun h => Filter.eventually_const.mp h
  mono := fun h hp => hp.mono h
  inter := fun hp hq => hp.and hq
  split := fun p => by
    by_cases h : ∀ᶠ m in (U : Filter Nat), p m
    · exact Or.inl h
    · exact Or.inr (Ultrafilter.eventually_not.mpr h)

theorem rep_const (U : Ultrafilter Nat) (c : Nat) : represented U (fun _ => c) :=
  core_represented U (.advice _ (PolyMag.constant c))

theorem rep_msp (U : Ultrafilter Nat) {x y : Seq} (hx : represented U x) (hy : represented U y) :
    represented U (fun m => x m / 2^(y m)) := by
  let r : Fin 2 → Seq := ![x,y]
  have hr : ∀ j, represented U (r j) := by
    intro j
    cases j using Fin.cases
    · exact hx
    · rename_i k
      rw [Fin.eq_zero k]
      exact hy
  exact formed_rep U .msp r hr

def toGHull (U : Ultrafilter Nat) : G2420.Hull where
  U := toLarge U
  rep := represented U
  const := rep_const U
  equiv := fun h e => represented_equiv U h (e.mono (fun _ h => h.symm))
  half := fun h => by simpa using rep_msp U h (rep_const U 1)
  length := fun {x} h => by
    have hs := formed_rep U .len (fun _ => x) (fun _ => h)
    simpa [evalCode,size_bits] using hs
  succ := fun {x} h => formed_rep U .succ (fun _ => x) (fun _ => h)
  prefixRep := fun {x i} hx _ => by
    let d : Seq := fun m => G2420.bits (x m) - i m
    have hd : represented U d := small_index U hx
      (Filter.Eventually.of_forall (fun m => by simp only [d, size_bits]; omega))
    exact rep_msp U hx hd
  small := fun hx h => small_index U hx (h.mono (fun _ h => by simpa only [size_bits] using h))

def nativeBridge (U : Ultrafilter Nat) : G2428.Bridge (toGHull U) where
  M := (fullHull U).model
  q := fun x => (fullHull U).qmk x.val x.property
  surj := fun x => ⟨(fullHull U).pick x,(fullHull U).pick_mk x⟩
  eqv := fun a b => (fullHull U).mk_eq a.val b.val a.property b.property
  lev := fun a b => (fullHull U).le_coord a.val b.val a.property b.property
  formed := fun t x => (fullHull U).term_rep t (fun j => (x j).val) (fun j => (x j).property)
  term := fun t x => (fullHull U).value_coord t (fun j => (x j).val) (fun j => (x j).property)

#print axioms rep_const
#print axioms rep_msp
#print axioms toGHull
#print axioms nativeBridge
end
end ATG.AdviceNative2431
