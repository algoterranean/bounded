import AdviceNativeQuotient

/-! The exact full numeric advice hull for the BRCP proof. Unary seed
has length m. Advice is any sequence of polynomially bounded *numerical
values*, not arbitrary polynomial-bit strings. Formation uses only the
archived Cobham-style Code constructors. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation ATG.BinaryPVCut Filter
noncomputable section
set_option maxHeartbeats 1500000

def PolyMag (x : Seq) : Prop := ∃ k : Nat, ∀ m, x m ≤ (m+2)^k
def PolySize (x : Seq) : Prop := PolyMag (fun m => (x m).size)

namespace PolyMag

theorem down {x y : Seq} (hy : PolyMag y) (h : ∀ m, x m ≤ y m) : PolyMag x := by
  obtain ⟨k,hk⟩ := hy
  exact ⟨k,fun m => (h m).trans (hk m)⟩

theorem constant (x : Nat) : PolyMag (fun _ => x) := by
  refine ⟨x,fun m => ?_⟩
  have h : x < 2^x := Nat.lt_two_pow_self
  exact h.le.trans (Nat.pow_le_pow_left (by omega) _)

theorem succ {x : Seq} (hx : PolyMag x) : PolyMag (fun m => x m+1) := by
  obtain ⟨k,hk⟩ := hx
  refine ⟨k+1,fun m => ?_⟩
  rw [Nat.pow_succ]
  have h1 : 1 ≤ (m+2)^k := Nat.one_le_pow _ _ (by omega)
  calc
    x m+1 ≤ (m+2)^k*2 := by have := hk m; omega
    _ ≤ (m+2)^k*(m+2) := Nat.mul_le_mul_left _ (by omega)

theorem add {x y : Seq} (hx : PolyMag x) (hy : PolyMag y) : PolyMag (fun m => x m+y m) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  refine ⟨k+l+1,fun m => ?_⟩
  have hk' : (m+2)^k ≤ (m+2)^(k+l) := Nat.pow_le_pow_right (by omega) (by omega)
  have hl' : (m+2)^l ≤ (m+2)^(k+l) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ]
  calc
    x m+y m ≤ (m+2)^(k+l)*2 := by have := hk m; have := hl m; omega
    _ ≤ (m+2)^(k+l)*(m+2) := Nat.mul_le_mul_left _ (by omega)

theorem mul {x y : Seq} (hx : PolyMag x) (hy : PolyMag y) : PolyMag (fun m => x m*y m) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  exact ⟨k+l,fun m => by rw [Nat.pow_add]; exact Nat.mul_le_mul (hk m) (hl m)⟩
end PolyMag

theorem size_le_of_mag {x : Seq} (h : PolyMag x) : PolySize x :=
  h.down (fun m => size_self_le (x m))

theorem polySize_down {x y : Seq} (hy : PolySize y) (h : ∀ m, x m≤y m) : PolySize x :=
  hy.down (fun m => Nat.size_le_size (h m))

mutual
theorem code_size : {n : Nat} → (c : Code n) → (r : Fin n → Seq) →
    (∀ j, PolySize (r j)) → PolySize (fun m => evalCode c (fun j => r j m))
  | _,.zero,_,_ => by simpa [PolySize,evalCode] using PolyMag.constant 0
  | _,.succ,r,hr => (hr 0).succ.down (fun m => size_succ_bound (r 0 m))
  | _,.add,r,hr => ((hr 0).add (hr 1)).succ.down (fun m => size_add_bound (r 0 m) (r 1 m))
  | _,.mul,r,hr => ((hr 0).add (hr 1)).down (fun m => size_mul_bound (r 0 m) (r 1 m))
  | _,.len,r,hr => size_le_of_mag (hr 0)
  | _,.msp,r,hr => polySize_down (hr 0) (fun _ => Nat.div_le_self _ _)
  | _,.smash,r,hr => ((hr 0).mul (hr 1)).succ.down (fun m => by simp [evalCode,smash,Nat.size_pow])
  | _,.compose t,r,hr => term_size t r hr
  | _,.notation g h0 h1 b,r,hr => polySize_down (code_size b r hr)
      (fun m => notation_bound g h0 h1 b (fun j => r j m))
theorem term_size : {n : Nat} → (t : Term n) → (r : Fin n → Seq) →
    (∀ j, PolySize (r j)) → PolySize (fun m => evalTerm t (fun j => r j m))
  | _,.var j,r,hr => hr j
  | _,.app c ts,r,hr => code_size c _ (fun j => term_size (ts j) r hr)
end

-- Actual full unary seed, canonical binary word of m ones.
def seed : Seq := fun m => 2^m-1

theorem seed_size : PolySize seed := by
  refine ⟨1,fun m => ?_⟩
  have hs : (seed m).size ≤ m := Nat.size_le.mpr (by
    unfold seed
    have := Nat.two_pow_pos m
    omega)
  exact hs.trans (by simp)

inductive CoreRep : Seq → Prop
  | seed : CoreRep seed
  | advice (x : Seq) : PolyMag x → CoreRep x
  | formed {n : Nat} (c : Code n) (r : Fin n → Seq) :
      (∀ j, CoreRep (r j)) → CoreRep (fun m => evalCode c (fun j => r j m))

theorem core_poly {x : Seq} (hx : CoreRep x) : PolySize x := by
  induction hx with
  | seed => exact seed_size
  | advice x hx => exact size_le_of_mag hx
  | formed c r h ih => exact code_size c r ih

def represented (U : Ultrafilter Nat) (x : Seq) : Prop :=
  ∃ r, CoreRep r ∧ ∀ᶠ m in (U : Filter Nat), x m = r m

theorem core_represented (U : Ultrafilter Nat) {x : Seq} (hx : CoreRep x) :
    represented U x := ⟨x,hx,Filter.Eventually.of_forall (fun _ => rfl)⟩

theorem represented_equiv (U : Ultrafilter Nat) {x y : Seq}
    (hx : represented U x) (h : ∀ᶠ m in (U : Filter Nat), y m = x m) :
    represented U y := by
  obtain ⟨r,hr,he⟩ := hx
  exact ⟨r,hr,(h.and he).mono (fun _ h => h.1.trans h.2)⟩

theorem formed_rep (U : Ultrafilter Nat) {n : Nat} (c : Code n) (r : Fin n → Seq)
    (hr : ∀ j, represented U (r j)) :
    represented U (fun m => evalCode c (fun j => r j m)) := by
  choose s hs he using hr
  refine ⟨fun m => evalCode c (fun j => s j m),CoreRep.formed c s hs,?_⟩
  exact (Filter.eventually_all.mpr he).mono (fun _ h => congrArg (evalCode c) (funext h))

def fullHull (U : Ultrafilter Nat) : Hull where
  U := U
  rep := represented U
  formed := formed_rep U

theorem represented_size (U : Ultrafilter Nat) {x : Seq} (hx : represented U x) :
    ∃ k : Nat, ∀ᶠ m in (U : Filter Nat), (x m).size ≤ (m+2)^k := by
  obtain ⟨r,hr,he⟩ := hx
  obtain ⟨k,hk⟩ := core_poly hr
  exact ⟨k,he.mono (fun m h => by rw [h]; exact hk m)⟩

/-- Genuine arbitrary small-index closure (no computability of index
sequence). Clipping supplies an actual polynomial-magnitude advice
sequence equal on the large set, rather than using a search oracle. -/
theorem small_index (U : Ultrafilter Nat) {x i : Seq} (hx : represented U x)
    (hi : ∀ᶠ m in (U : Filter Nat), i m ≤ (x m).size) :
    represented U i := by
  obtain ⟨k,hk⟩ := represented_size U hx
  let j : Seq := fun m => min (i m) ((m+2)^k)
  have hrep : represented U j :=
    core_represented U (.advice j ⟨k,fun _ => Nat.min_le_right _ _⟩)
  exact represented_equiv U hrep ((hi.and hk).mono (fun m h => (Nat.min_eq_left (h.1.trans h.2)).symm))

#print axioms PolyMag.constant
#print axioms PolyMag.add
#print axioms code_size
#print axioms seed_size
#print axioms core_poly
#print axioms formed_rep
#print axioms represented_size
#print axioms small_index
end
end ATG.AdviceNative2431
