import AdviceInductionBridge

namespace ATG.KeyedNative2615
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVCut Filter
open G2428
noncomputable section
set_option maxHeartbeats 2000000

/-- One extra polynomial-size but not necessarily computable public-key
sequence. Arbitrary advice remains polynomial *magnitude*, not all bitstrings. -/
inductive Core (key : Seq) : Seq → Prop
  | seed : Core key seed
  | key : Core key key
  | advice (x : Seq) : PolyMag x → Core key x
  | formed {n : Nat} (c : Code n) (r : Fin n → Seq) :
      (∀ j, Core key (r j)) → Core key (fun m => evalCode c (fun j => r j m))

theorem core_poly {key x : Seq} (hk : PolySize key) (hx : Core key x) : PolySize x := by
  induction hx with
  | seed => exact seed_size
  | key => exact hk
  | advice x hx => exact size_le_of_mag hx
  | formed c r h ih => exact code_size c r ih

def Rep (key : Seq) (U : Ultrafilter Nat) (x : Seq) : Prop :=
  ∃ r, Core key r ∧ ∀ᶠ m in (U : Filter Nat), x m = r m

theorem rep_core (key : Seq) (U : Ultrafilter Nat) {x : Seq} (hx : Core key x) :
    Rep key U x := ⟨x,hx,Filter.Eventually.of_forall (fun _ => rfl)⟩

theorem rep_equiv {key : Seq} {U : Ultrafilter Nat} {x y : Seq}
    (hx : Rep key U x) (h : ∀ᶠ m in (U : Filter Nat), y m = x m) : Rep key U y := by
  obtain ⟨r,hr,he⟩ := hx
  exact ⟨r,hr,(h.and he).mono (fun _ h => h.1.trans h.2)⟩

theorem rep_formed (key : Seq) (U : Ultrafilter Nat) {n : Nat} (c : Code n)
    (r : Fin n → Seq) (hr : ∀ j, Rep key U (r j)) :
    Rep key U (fun m => evalCode c (fun j => r j m)) := by
  choose s hs he using hr
  refine ⟨fun m => evalCode c (fun j => s j m),Core.formed c s hs,?_⟩
  exact (Filter.eventually_all.mpr he).mono (fun _ h => congrArg (evalCode c) (funext h))

def keyedHull (key : Seq) (U : Ultrafilter Nat) : ATG.AdviceNative2431.Hull where
  U := U
  rep := Rep key U
  formed := rep_formed key U

theorem rep_size {key : Seq} {U : Ultrafilter Nat} {x : Seq}
    (hk : PolySize key) (hx : Rep key U x) :
    ∃ j : Nat, ∀ᶠ m in (U : Filter Nat), (x m).size ≤ (m+2)^j := by
  obtain ⟨r,hr,he⟩ := hx
  obtain ⟨j,hj⟩ := core_poly hk hr
  exact ⟨j,he.mono (fun m h => by rw [h]; exact hj m)⟩

theorem small_index {key : Seq} {U : Ultrafilter Nat} {x i : Seq}
    (hk : PolySize key) (hx : Rep key U x)
    (hi : ∀ᶠ m in (U : Filter Nat), i m ≤ (x m).size) :
    Rep key U i := by
  obtain ⟨j,hj⟩ := rep_size hk hx
  let v : Seq := fun m => min (i m) ((m+2)^j)
  have hrep : Rep key U v :=
    rep_core key U (.advice v ⟨j,fun _ => Nat.min_le_right _ _⟩)
  exact rep_equiv hrep ((hi.and hj).mono (fun m h => (Nat.min_eq_left (h.1.trans h.2)).symm))

theorem rep_const (key : Seq) (U : Ultrafilter Nat) (c : Nat) :
    Rep key U (fun _ => c) := rep_core key U (.advice _ (PolyMag.constant c))

theorem rep_msp {key : Seq} {U : Ultrafilter Nat} {x y : Seq}
    (hx : Rep key U x) (hy : Rep key U y) :
    Rep key U (fun m => x m / 2^(y m)) := by
  let r : Fin 2 → Seq := ![x,y]
  have hr : ∀ j, Rep key U (r j) := by
    intro j
    cases j using Fin.cases
    · exact hx
    · rename_i k
      rw [Fin.eq_zero k]
      exact hy
  exact rep_formed key U .msp r hr

def keyedG (key : Seq) (U : Ultrafilter Nat) (hk : PolySize key) : G2420.Hull where
  U := ATG.AdviceNative2431.toLarge U
  rep := Rep key U
  const := rep_const key U
  equiv := fun h e => rep_equiv h (e.mono (fun _ h => h.symm))
  half := fun h => by simpa using rep_msp h (rep_const key U 1)
  length := fun {x} h => by
    have hs := rep_formed key U .len (fun _ => x) (fun _ => h)
    simpa [evalCode,size_bits] using hs
  succ := fun {x} h => rep_formed key U .succ (fun _ => x) (fun _ => h)
  prefixRep := fun {x i} hx _ => by
    let d : Seq := fun m => G2420.bits (x m) - i m
    have hd : Rep key U d := small_index hk hx
      (Filter.Eventually.of_forall (fun m => by simp only [d, size_bits]; omega))
    exact rep_msp hx hd
  small := fun hx h => small_index hk hx (h.mono (fun _ h => by simpa only [size_bits] using h))

def keyedBridge (key : Seq) (U : Ultrafilter Nat) (hk : PolySize key) :
    G2428.Bridge (keyedG key U hk) where
  M := (keyedHull key U).model
  q := fun x => (keyedHull key U).qmk x.val x.property
  surj := fun x => ⟨(keyedHull key U).pick x,(keyedHull key U).pick_mk x⟩
  eqv := fun a b => (keyedHull key U).mk_eq a.val b.val a.property b.property
  lev := fun a b => (keyedHull key U).le_coord a.val b.val a.property b.property
  formed := fun t x => (keyedHull key U).term_rep t (fun j => (x j).val) (fun j => (x j).property)
  term := fun t x => (keyedHull key U).value_coord t (fun j => (x j).val) (fun j => (x j).property)

#print axioms core_poly
#print axioms rep_formed
#print axioms rep_size
#print axioms small_index
#print axioms keyedG
#print axioms keyedBridge
end
end ATG.KeyedNative2615
