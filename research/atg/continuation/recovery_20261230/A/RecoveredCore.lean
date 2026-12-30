import Lean
/-! Reconstructed core lemmas from the A-role reports.
Not asserted byte-identical or freshly verified until a Lean replay.
The external theory, time and EF compiler arguments are in the MD files. -/

namespace ATG.RecoveryA2478

theorem remove_true_guard (A : Nat → Prop) (H : Nat → Nat → Prop)
    (h : (∀ z, A z) → ∀ a, ∃ t, H a t) :
    ∀ a, ∃ u, ¬ A u ∨ H a u := by
  classical
  intro a
  by_cases hA : ∀ z, A z
  · obtain ⟨t,ht⟩:=h hA a
    exact ⟨t,Or.inr ht⟩
  · obtain ⟨u,hu⟩:= Classical.not_forall.mp hA
    exact ⟨u,Or.inl hu⟩

theorem true_guard_majorant (A : Nat → Prop) (H : Nat → Nat → Prop)
    (tau g : Nat → Nat) (hA : ∀ u,A u)
    (hH : ∀ a u,H a u ↔ tau a ≤ u)
    (hg : ∀ a,¬ A (g a) ∨ H a (g a)) :
    ∀ a,tau a ≤ g a := by
  intro a
  exact (hH _ _).mp ((hg a).resolve_left (fun h => h (hA _)))

theorem length_to_time (size len time : Nat → Nat)
    (B : Nat → Nat → Nat) (g : Nat → Nat)
    (hBound : ∀ a,time a ≤ B (size a) (len a))
    (hMono : ∀ s x y,x≤y → B s x≤B s y)
    (hLen : ∀ a,len a ≤ g (size a)) :
    ∀ a,time a ≤ B (size a) (g (size a)) := by
  intro a
  exact Nat.le_trans (hBound a) (hMono _ _ _ (hLen a))

theorem time_to_length (size len time g : Nat→Nat) (c:Nat)
    (hLen : ∀ a,len a≤time a+c)
    (hTime : ∀ a,time a≤g (size a)) :
    ∀ a,len a≤g (size a)+c := by
  intro a
  exact Nat.le_trans (hLen a) (Nat.add_le_add_right (hTime a) _)

#print axioms remove_true_guard
#print axioms true_guard_majorant
#print axioms length_to_time
#print axioms time_to_length
end ATG.RecoveryA2478

namespace ATG.RecoveryA2486

def firstVerified {W : Type} (verify : W → Bool) : List (Option W) → Option W
  | [] => none
  | none :: xs => firstVerified verify xs
  | some w :: xs => if verify w then some w else firstVerified verify xs

theorem firstVerified_sound {W : Type} (verify : W → Bool)
    (xs : List (Option W)) (w : W) (h : firstVerified verify xs = some w) :
    verify w = true := by
  induction xs with
  | nil => simp [firstVerified] at h
  | cons x xs ih =>
    cases x with
    | none => exact ih h
    | some v =>
      by_cases hv : verify v = true
      · simp [firstVerified,hv] at h
        subst w
        exact hv
      · exact ih (by simpa [firstVerified,hv] using h)

theorem firstVerified_complete {W : Type} (verify : W → Bool)
    (xs : List (Option W)) (w : W) (hm : some w ∈ xs)
    (hv : verify w = true) :
    ∃ z, firstVerified verify xs = some z := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    cases x with
    | none =>
      apply ih
      simpa using hm
    | some v =>
      by_cases ht : verify v = true
      · exact ⟨v, by simp [firstVerified,ht]⟩
      · cases List.mem_cons.mp hm with
        | inl he =>
          have eqv : w = v := Option.some.inj he
          subst v
          exact False.elim (ht hv)
        | inr hs =>
          obtain ⟨z,hz⟩ := ih hs
          exact ⟨z,by simpa [firstVerified,ht] using hz⟩

def tower : Nat → Nat
  | 0 => 2
  | s+1 => 2 ^ tower s

theorem tower_strict (s : Nat) : tower s < tower (s+1) := by
  change tower s < 2 ^ tower s
  exact Nat.lt_two_pow_self

theorem tower_ge (s : Nat) : s+2 ≤ tower s := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h := tower_strict s
    omega

theorem query_window_bound
    (size firstBad : Nat → Nat) (rank pay q : Nat → Nat)
    (admissible : Nat → Prop) (successAll : Nat → Prop)
    (limit : Nat)
    (hard : ∀ k, limit ≤ k → ¬ successAll k)
    (payge : ∀ s, s ≤ pay s)
    (rankpay : ∀ s, s ≤ rank (pay s))
    (attack : ∀ a k, admissible a → size a ≤ rank k →
      q k < firstBad a → successAll k) :
    ∀ a, admissible a → limit ≤ size a → firstBad a ≤ q (pay (size a)) := by
  intro a ha hs
  by_cases h : firstBad a ≤ q (pay (size a))
  · exact h
  · exact False.elim
      (hard _ (Nat.le_trans hs (payge _)) (attack a _ ha (rankpay _) (by omega)))

#print axioms firstVerified_sound
#print axioms firstVerified_complete
#print axioms tower_strict
#print axioms tower_ge
#print axioms query_window_bound
end ATG.RecoveryA2486

namespace ATG.RecoveryA2494

inductive Span {R V : Type} (z : V) (add : V → V → V)
    (smul : R → V → V) (S : List V) : V → Prop
  | zero : Span z add smul S z
  | gen {v} : v ∈ S → Span z add smul S v
  | sum {v w} : Span z add smul S v → Span z add smul S w →
      Span z add smul S (add v w)
  | scale {a v} : Span z add smul S v → Span z add smul S (smul a v)

theorem span_trans {R V : Type} {z : V} {add : V → V → V}
    {smul : R → V → V} {S T : List V} {v : V}
    (h : Span z add smul S v)
    (hh : ∀ x ∈ S, Span z add smul T x) :
    Span z add smul T v := by
  induction h with
  | zero => exact Span.zero
  | gen hm => exact hh _ hm
  | sum _ _ ih1 ih2 => exact Span.sum ih1 ih2
  | scale _ ih => exact Span.scale ih

theorem span_map {R V W : Type}
    (z : V) (add : V → V → V) (smul : R → V → V)
    (z' : W) (add' : W → W → W) (smul' : R → W → W)
    (f : V → W) (hz : f z = z')
    (ha : ∀ v w, f (add v w) = add' (f v) (f w))
    (hs : ∀ a v, f (smul a v) = smul' a (f v))
    {S : List V} {v : V} (h : Span z add smul S v) :
    Span z' add' smul' (S.map f) (f v) := by
  induction h with
  | zero => rw [hz]; exact Span.zero
  | gen hm => exact Span.gen (List.mem_map.mpr ⟨_,hm,rfl⟩)
  | sum _ _ ih1 ih2 => rw [ha]; exact Span.sum ih1 ih2
  | scale _ ih => rw [hs]; exact Span.scale ih

theorem remove_redundant {R V : Type} {z : V} {add : V → V → V}
    {smul : R → V → V} {S : List V} {a v : V}
    (ha : Span z add smul S a) (hv : Span z add smul (a::S) v) :
    Span z add smul S v := by
  apply span_trans hv
  intro x hx
  rcases List.mem_cons.mp hx with h|h
  · simpa [h] using ha
  · exact Span.gen h

theorem zero_on_span {R V W : Type}
    (z : V) (add : V → V → V) (smul : R → V → V)
    (z' : W) (add' : W → W → W) (smul' : R → W → W)
    (f : V → W) (hz : f z = z')
    (ha : ∀ v w, f (add v w) = add' (f v) (f w))
    (hs : ∀ a v, f (smul a v) = smul' a (f v))
    (hadd : add' z' z' = z') (hscale : ∀ a, smul' a z' = z')
    {S : List V} {v : V}
    (h : Span z add smul S v) (hzero : ∀ x ∈ S, f x = z') :
    f v = z' := by
  induction h with
  | zero => exact hz
  | gen hm => exact hzero _ hm
  | sum _ _ ih1 ih2 => rw [ha,ih1,ih2,hadd]
  | scale _ ih => rw [hs,ih,hscale]

theorem nonzero_cover {R V W : Type}
    (z : V) (add : V → V → V) (smul : R → V → V)
    (z' : W) (add' : W → W → W) (smul' : R → W → W)
    (f : V → W) (hz : f z = z')
    (ha : ∀ v w, f (add v w) = add' (f v) (f w))
    (hs : ∀ a v, f (smul a v) = smul' a (f v))
    (hadd : add' z' z' = z') (hscale : ∀ a, smul' a z' = z')
    {S : List V} {v : V}
    (h : Span z add smul S v) (hn : f v ≠ z') :
    ∃ x ∈ S, f x ≠ z' := by
  classical
  by_cases hsome : ∃ x ∈ S, f x ≠ z'
  · exact hsome
  have hzS : ∀ x ∈ S, f x = z' := by
    intro x hx
    by_cases hxx : f x = z'
    · exact hxx
    · exact False.elim (hsome ⟨x,hx,hxx⟩)
  exact False.elim (hn (zero_on_span z add smul z' add' smul' f hz ha hs hadd hscale h hzS))

def next (K : List (List Bool)) : List (List Bool) :=
  K.flatMap (fun w => [w++[false], w++[true]])

theorem next_mem (K : List (List Bool)) (w : List Bool) (b : Bool)
    (h : w ∈ K) : w++[b] ∈ next K := by
  simp only [next,List.mem_flatMap]
  refine ⟨w,h,?_⟩
  cases b <;> simp

def eval {V : Type} (init : V) (step : Nat → Bool → V → V) (w : List Bool) : V :=
  match w with
  | [] => init
  | b::ws => eval (step 0 b init) (fun k => step (k+1)) ws

theorem eval_append {V : Type} (init : V) (step : Nat → Bool → V → V)
    (w : List Bool) (b : Bool) :
    eval init step (w++[b]) = step w.length b (eval init step w) := by
  induction w generalizing init step with
  | nil => rfl
  | cons a w ih =>
    simp only [List.cons_append,eval,List.length_cons]
    exact ih (step 0 a init) (fun k => step (k+1))

theorem extend_span {R V : Type}
    (z : V) (add : V → V → V) (smul : R → V → V)
    (init : V) (step : Nat → Bool → V → V) (n : Nat)
    (hz : ∀ b, step n b z = z)
    (ha : ∀ b v w, step n b (add v w) = add (step n b v) (step n b w))
    (hs : ∀ b a v, step n b (smul a v) = smul a (step n b v))
    (K : List (List Bool)) (hK : ∀ w ∈ K, w.length = n)
    (w : List Bool) (hw : w.length = n) (b : Bool)
    (h : Span z add smul (K.map (eval init step)) (eval init step w)) :
    Span z add smul ((next K).map (eval init step)) (eval init step (w++[b])) := by
  rw [eval_append,hw]
  have mapped := span_map z add smul z add smul (step n b) (hz b) (ha b) (hs b) h
  apply span_trans mapped
  intro x hx
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hx
  obtain ⟨p,hp,hev⟩ := List.mem_map.mp hv
  exact Span.gen (List.mem_map.mpr ⟨p++[b],next_mem K p b hp,by
    rw [eval_append,hK p hp,hev,he]⟩)

theorem actual_witness_cover {R V W : Type}
    (z : V) (add : V → V → V) (smul : R → V → V)
    (z' : W) (add' : W → W → W) (smul' : R → W → W)
    (f : V → W) (hz : f z = z')
    (ha : ∀ v w, f (add v w) = add' (f v) (f w))
    (hs : ∀ a v, f (smul a v) = smul' a (f v))
    (hadd : add' z' z' = z') (hscale : ∀ a, smul' a z' = z')
    (E : List Bool → V) (K : List (List Bool)) (Val : List Bool → Prop)
    (sound : ∀ w, f (E w) ≠ z' → Val w) (w : List Bool)
    (h : Span z add smul (K.map E) (E w)) (hn : f (E w) ≠ z') :
    ∃ p ∈ K, Val p := by
  obtain ⟨x,hx,hne⟩ := nonzero_cover z add smul z' add' smul' f hz ha hs hadd hscale h hn
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hx
  exact ⟨p,hp,sound p (by simpa [he] using hne)⟩

#print axioms span_trans
#print axioms span_map
#print axioms remove_redundant
#print axioms zero_on_span
#print axioms nonzero_cover
#print axioms next_mem
#print axioms eval_append
#print axioms extend_span
#print axioms actual_witness_cover
end ATG.RecoveryA2494

namespace ATG.RecoveryA2502

def weight : List Bool → Nat
 | [] => 0
 | b::bs => b.toNat + weight bs

def independentPairs : List Bool → List Bool → Bool
 | [], [] => true
 | x::xs, y::ys => (!(x && y)) && independentPairs xs ys
 | _,_ => false

def subsetBits : List Bool → List Bool → Bool
 | [], [] => true
 | x::xs, y::ys => (!(x && !y)) && subsetBits xs ys
 | _,_ => false

theorem pair_complement (x y : List Bool) :
    independentPairs x (y.map Bool.not) = subsetBits x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons b xs ih =>
    cases y with
    | nil => rfl
    | cons c ys => simp only [List.map_cons,independentPairs,subsetBits,ih]

theorem subsetBits_refl (x : List Bool) : subsetBits x x = true := by
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [subsetBits,ih]

theorem subsetBits_weight (x y : List Bool) (h : subsetBits x y = true) :
    weight x ≤ weight y := by
  induction x generalizing y with
  | nil => simp [weight]
  | cons b xs ih =>
    cases y with
    | nil => simp [subsetBits] at h
    | cons c ys =>
      have hs : subsetBits xs ys = true := by
        cases b <;> cases c <;> simp [subsetBits] at h ⊢ <;> assumption
      have htail := ih ys hs
      cases b <;> cases c <;> simp [subsetBits,weight] at h ⊢ <;> omega

theorem subsetBits_eq (x y : List Bool) (h : subsetBits x y = true)
    (hw : weight x = weight y) : x=y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons c ys => simp [subsetBits] at h
  | cons b xs ih =>
    cases y with
    | nil => simp [subsetBits] at h
    | cons c ys =>
      have hs : subsetBits xs ys = true := by
        cases b <;> cases c <;> simp [subsetBits] at h ⊢ <;> assumption
      have htail := subsetBits_weight xs ys hs
      cases b <;> cases c <;> simp [subsetBits,weight] at h hw ⊢
      · exact ih _ hs hw
      · omega
      · exact ih _ hs (by omega)

theorem identity_minor (x y : List Bool)
    (hw : weight x = weight y) :
    independentPairs x (y.map Bool.not) = true ↔ x=y := by
  rw [pair_complement]
  constructor
  · intro h
    exact subsetBits_eq x y h hw
  · intro h
    subst y
    exact subsetBits_refl x

theorem actual_column_required (layer reps : List (List Bool))
    (k : Nat) (hL : ∀ x∈layer,weight x=k)
    (hR : ∀ y∈reps,weight y=k)
    (cover : ∀ x∈layer, ∃ y∈reps, independentPairs x (y.map Bool.not)=true) :
    ∀ x∈layer,x∈reps := by
  intro x hx
  obtain ⟨y,hy,hxy⟩:=cover x hx
  have eq := (identity_minor x y (by rw [hL x hx,hR y hy])).mp hxy
  simpa [eq] using hy

#print axioms pair_complement
#print axioms subsetBits_refl
#print axioms subsetBits_weight
#print axioms subsetBits_eq
#print axioms identity_minor
#print axioms actual_column_required
end ATG.RecoveryA2502

namespace ATG.RecoveryA2510

def sumBit (a b c : Bool) : Bool := xor (xor a b) c
def carryBit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem full_adder (a b c : Bool) :
    a.toNat+b.toNat+c.toNat =
      (sumBit a b c).toNat+2*(carryBit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem full_comm (a b c : Bool) :
    sumBit a b c=sumBit b a c ∧ carryBit a b c=carryBit b a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem doubling_bit (a c : Bool) :
    sumBit a a c=c ∧ carryBit a a c=a := by
  cases a <;> cases c <;> decide

def leftSum (x y z c₁ c₂ : Bool) : Bool := sumBit (sumBit x y c₁) z c₂
def rightSum (x y z d₁ d₂ : Bool) : Bool := sumBit x (sumBit y z d₁) d₂
def leftCarry (x y z c₁ c₂ : Bool) : Nat :=
  (carryBit x y c₁).toNat+(carryBit (sumBit x y c₁) z c₂).toNat
def rightCarry (x y z d₁ d₂ : Bool) : Nat :=
  (carryBit y z d₁).toNat+(carryBit x (sumBit y z d₁) d₂).toNat

theorem assoc_bit (x y z c₁ c₂ d₁ d₂ : Bool) :
    c₁.toNat+c₂.toNat=d₁.toNat+d₂.toNat →
    leftSum x y z c₁ c₂=rightSum x y z d₁ d₂ ∧
    leftCarry x y z c₁ c₂=rightCarry x y z d₁ d₂ := by
  cases x <;> cases y <;> cases z <;> cases c₁ <;> cases c₂ <;>
    cases d₁ <;> cases d₂ <;> decide

def run {V : Type} (s : Nat → Bool → V → V) (j : Nat) (initial : V)
    (bits : List Bool) : V :=
  match bits with
  | [] => initial
  | b::bs => run s (j+1) (s j b initial) bs

theorem certificate_transfer {V C : Type}
    (T : Nat → Bool → V → V) (E : Nat → Bool → C → C)
    (B : Nat → C → V)
    (h : ∀ j b c,T j b (B j c)=B (j+1) (E j b c))
    (j : Nat) (c : C) (bits : List Bool) :
    run T j (B j c) bits=B (j+bits.length) (run E j c bits) := by
  induction bits generalizing j c with
  | nil => simp [run]
  | cons b bs ih =>
    simp only [run,List.length_cons]
    rw [h,ih]
    congr 1
    omega

theorem certificate_final_zero {V C R : Type}
    (T : Nat → Bool → V → V) (E : Nat → Bool → C → C)
    (B : Nat → C → V) (z : R) (u : V → R)
    (h : ∀ j b c,T j b (B j c)=B (j+1) (E j b c))
    (init : V) (ci : C) (hi : init=B 0 ci) (L : Nat)
    (last : ∀ c,u (B L c)=z) (bits : List Bool) (hl : bits.length=L) :
    u (run T 0 init bits)=z := by
  rw [hi,certificate_transfer T E B h,hl]
  simpa using last (run E 0 ci bits)

theorem checked_negative {V C R : Type}
    (T : Nat → Bool → V → V) (E : Nat → Bool → C → C)
    (B : Nat → C → V) (z : R) (u : V → R)
    (h : ∀ j b c,T j b (B j c)=B (j+1) (E j b c))
    (init : V) (ci : C) (hi : init=B 0 ci) (L : Nat)
    (last : ∀ c,u (B L c)=z) (Val : List Bool → Prop)
    (coverage : ∀ w,w.length=L → Val w → u (run T 0 init w) ≠ z) :
    ∀ w,w.length=L → ¬ Val w := by
  intro w hw hv
  exact coverage w hw hv (certificate_final_zero T E B z u h init ci hi L last w hw)

theorem zero_support_sound (Val : List Bool → Prop) :
    ∀ w : List Bool, (0 : Nat) ≠ 0 → Val w := by
  intro w h
  exact False.elim (h rfl)

#print axioms full_adder
#print axioms full_comm
#print axioms doubling_bit
#print axioms assoc_bit
#print axioms certificate_transfer
#print axioms certificate_final_zero
#print axioms checked_negative
#print axioms zero_support_sound
end ATG.RecoveryA2510
