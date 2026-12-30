import Std
namespace L2230

-- Every message has a public speaker; the private tests can depend
-- arbitrarily on that party's local record and the public prefix.
inductive Side where | row | col deriving DecidableEq
structure Test (R C : Type) where
  side : Side
  localR : R → Bool
  localC : C → Bool

def rowOK {R C} (r : R) : List (Test R C) → Bool
  | [] => true
  | t::ts => (if t.side = .row then t.localR r else true) && rowOK r ts

def colOK {R C} (c : C) : List (Test R C) → Bool
  | [] => true
  | t::ts => (if t.side = .col then t.localC c else true) && colOK c ts

def jointOK {R C} (r : R) (c : C) : List (Test R C) → Bool
  | [] => true
  | t::ts => (if t.side = .row then t.localR r else t.localC c) && jointOK r c ts

theorem transcript_rectangle {R C} (r : R) (c : C) (ts : List (Test R C)) :
    jointOK r c ts = (rowOK r ts && colOK c ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : t.side <;> simp [jointOK,rowOK,colOK,h,ih] <;>
      cases t.localR r <;> cases t.localC c <;>
      cases rowOK r ts <;> cases colOK c ts <;> decide

def count {A : Type} (q : A → Bool) : List A → Nat
  | [] => 0
  | a::as => (if q a then 1 else 0) + count q as

theorem count_fixed {R C} (r : R) (q : R → Bool) (s : C → Bool)
    (cs : List C) :
    count (fun c => q r && s c) cs = (if q r then 1 else 0)*count s cs := by
  induction cs with
  | nil => simp [count]
  | cons c cs ih =>
    rw [count,count,ih]
    cases q r <;> cases s c <;> simp

def pairsCount {R C} (q : R → Bool) (s : C → Bool) (cs : List C) :
    List R → Nat
  | [] => 0
  | r::rs => count (fun c => q r && s c) cs + pairsCount q s cs rs

theorem private_product {R C} (q : R → Bool) (s : C → Bool)
    (rs : List R) (cs : List C) :
    pairsCount q s cs rs = count q rs * count s cs := by
  induction rs with
  | nil => simp [pairsCount,count]
  | cons r rs ih =>
    rw [pairsCount,count_fixed,ih,count,Nat.add_mul]

-- Pick one actual column from each nonempty accepting rectangle.
theorem representative_valid {R C T : Type} (V : R → C → Prop)
    (row : T → R → Prop) (col : T → C → Prop)
    (sound : ∀ t r c, row t r → col t c → V r c)
    (pick : T → C) (hp : ∀ t, (∃ c, col t c) → col t (pick t))
    (t : T) (r : R) (c : C) (hr : row t r) (hc : col t c) : V r (pick t) :=
  sound t r (pick t) hr (hp t ⟨c,hc⟩)

theorem advice_union {R C T : Type} (V : R → C → Prop)
    (row : T → R → Prop) (col : T → C → Prop)
    (sound : ∀ t r c, row t r → col t c → V r c)
    (pick : T → C) (hp : ∀ t, (∃ c, col t c) → col t (pick t))
    (ts : List T) (r : R)
    (cover : ∀ c, V r c → ∃ t ∈ ts, row t r ∧ ∃ v, col t v) :
    (∃ t ∈ ts, V r (pick t)) ↔ ∃ c, V r c := by
  constructor
  · rintro ⟨t,_,ht⟩; exact ⟨pick t,ht⟩
  · rintro ⟨c,hc⟩
    obtain ⟨t,ht,hr,v,hv⟩ := cover c hc
    exact ⟨t,ht,sound t r (pick t) hr (hp t ⟨v,hv⟩)⟩

-- Per-row expected communication can yield short transcript mass,
-- without a bound on global expected chart width.
theorem short_mass (total long short threshold : Nat)
    (h : 2*threshold ≤ total) (hbound : long ≤ threshold)
    (hs : total ≤ short + long) : threshold ≤ short := by omega

-- Independently dropping only one baseline mode may forge support.
theorem truncated_mismatch : (1 + 4 - 2*0 : Nat) % 4 ≠ 0 := by decide

#print axioms transcript_rectangle
#print axioms count_fixed
#print axioms private_product
#print axioms representative_valid
#print axioms advice_union
#print axioms short_mass
#print axioms truncated_mismatch
end L2230
