import Std
namespace C1192

-- Arithmetic core of the dual-distance support induction.
theorem twoSlices (t a b : Nat) (ha : 2^(t+1) ≤ a)
    (hb : 2^(t+1) ≤ b) : 2^(t+2) ≤ a+b := by
  rw [show t+2 = (t+1)+1 by omega, Nat.pow_succ]
  omega

theorem parityBase (n : Nat) (hpos : 0 < n) (heven : n % 2 = 0) :
    2 ≤ n := by omega

theorem relationTooSmall (R t support : Nat)
    (hrel : 2^(t+1) ≤ support) (hsize : support ≤ R+1)
    (hsmall : R+1 < 2^(t+1)) : False := by omega

-- Degree-filtered test spaces, specialized to Boolean polynomial moments in the note.
def Balanced {A : Type} (tests : Nat → (A → Bool) → Prop)
    (t : Nat) (s : List A) :=
  ∀ p, tests t p → (s.filter p).length % 2 = 0

theorem splitLengths {A : Type} (p : A → Bool) (s : List A) :
    (s.filter p).length + (s.filter (fun x => !p x)).length = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases h : p a <;> simp [h] <;> omega

theorem allTrueFilter {A : Type} (s : List A) :
    s.filter (fun _ => true) = s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [ih]

theorem dualSupportBound {A : Type} (tests : Nat → (A → Bool) → Prop)
    (one : ∀ t, tests t (fun _ => true))
    (split : ∀ x y : A, x ≠ y → ∃ q : A → Bool,
      q x = true ∧ q y = false ∧
      ∀ t p, tests t p →
        tests (t+1) (fun a => p a && q a) ∧
        tests (t+1) (fun a => p a && !q a))
    (t : Nat) (s : List A) (hn : s.Nodup) (hp : s ≠ [])
    (hb : Balanced tests t s) : 2^(t+1) ≤ s.length := by
  have heven : s.length % 2 = 0 := by simpa [allTrueFilter] using hb _ (one t)
  have htwo : 2 ≤ s.length := parityBase _ (List.ne_nil_iff_length_pos.mp hp) heven
  induction t generalizing s with
  | zero => simpa using htwo
  | succ t ih =>
    obtain ⟨x,y,rest,eq⟩ : ∃ x y rest, s = x :: y :: rest := by
      cases s with
      | nil => simp at htwo
      | cons x xs =>
        cases xs with
        | nil => simp at htwo
        | cons y rest => exact ⟨x,y,rest,rfl⟩
    subst s
    have hxy : x ≠ y := by
      intro h
      subst y
      exact (List.nodup_cons.mp hn).1 (by simp)
    obtain ⟨q,hqx,hqy,hprod⟩ := split x y hxy
    let s0 := (x :: y :: rest).filter q
    let s1 := (x :: y :: rest).filter (fun a => !q a)
    have hn0 : s0.Nodup := List.Pairwise.filter q hn
    have hn1 : s1.Nodup := List.Pairwise.filter (fun a => !q a) hn
    have hp0 : s0 ≠ [] := by
      intro h
      have hm : x ∈ s0 := List.mem_filter.mpr ⟨by simp,hqx⟩
      rw [h] at hm
      simp at hm
    have hp1 : s1 ≠ [] := by
      intro h
      have hm : y ∈ s1 := List.mem_filter.mpr ⟨by simp,by simp [hqy]⟩
      rw [h] at hm
      simp at hm
    have hb0 : Balanced tests t s0 := by
      intro p h
      simpa [s0,List.filter_filter] using hb _ (hprod t p h).1
    have hb1 : Balanced tests t s1 := by
      intro p h
      simpa [s1,List.filter_filter] using hb _ (hprod t p h).2
    have he0 : s0.length % 2 = 0 := by simpa [allTrueFilter] using hb0 _ (one t)
    have he1 : s1.length % 2 = 0 := by simpa [allTrueFilter] using hb1 _ (one t)
    have h0 := ih s0 hn0 hp0 hb0 he0 (parityBase _ (List.ne_nil_iff_length_pos.mp hp0) he0)
    have h1 := ih s1 hn1 hp1 hb1 he1 (parityBase _ (List.ne_nil_iff_length_pos.mp hp1) he1)
    have hs := splitLengths q (x :: y :: rest)
    change s0.length + s1.length = _ at hs
    rw [← hs]
    exact twoSlices t _ _ h0 h1

-- Full evaluation span is represented by its equivalent vanishing criterion.
def Full {X : Type} (W : X → Prop) (P : (X → Bool) → Prop) :=
  ∀ f, P f → (∀ x, W x → f x = false) → ∀ x, f x = false

theorem imageClosure {X Y : Type} {W : X → Prop}
    {P : (X → Bool) → Prop} {Q : (Y → Bool) → Prop}
    (g : X → Y) (hfull : Full W P)
    (compose : ∀ q, Q q → P (fun x => q (g x)))
    (separate : ∀ y, (¬ ∃ w, W w ∧ g w = y) →
      ∃ q, Q q ∧ (∀ w, W w → q (g w) = false) ∧ q y = true)
    (x : X) : ∃ w, W w ∧ g w = g x := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨q,hq,hzero,hone⟩ := separate (g x) h
  have hz := hfull (fun x => q (g x)) (compose q hq) hzero x
  simp [hone] at hz

theorem decoderTransfer {X Y Z : Type} {W : X → Prop} {Valid : Z → Prop}
    (g : X → Y) (dec : Y → Z)
    (sound : ∀ w, W w → Valid (dec (g w)))
    (x : X) (h : ∃ w, W w ∧ g w = g x) : Valid (dec (g x)) := by
  obtain ⟨w,hw,he⟩ := h
  rw [← he]
  exact sound w hw

def iter {A : Type} (f : A → A) : Nat → A → A
| 0, a => a
| n+1, a => f (iter f n a)

theorem iterClosed {A : Type} (f : A → A) (S : A → Prop)
    (closed : ∀ a, S a → S (f a)) (n : Nat) (a : A) (ha : S a) :
    S (iter f n a) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact closed _ ih

theorem iterAdd {A : Type} (f : A → A) (m n : Nat) (a : A) :
    iter f (m+n) a = iter f n (iter f m a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih]

theorem repeatedCreatesCycle {A : Type} (f : A → A) (a : A) (i j : Nat)
    (h : iter f i a = iter f (i+j) a) :
    iter f j (iter f i a) = iter f i a := by
  rw [← iterAdd]
  exact h.symm

theorem cycleCertificateSound {A B : Type} (g : A → B) (dec : B → A)
    (W : A → Prop) (u : B) (n : Nat)
    (h : 0 < n)
    (valid : ∀ i, i < n → W (dec (iter (fun z => g (dec z)) i u)))
    (cyclic : iter (fun z => g (dec z)) n u = u) :
    ∃ w, W w ∧ g w = u := by
  have hi : n-1 < n := by omega
  refine ⟨dec (iter (fun z => g (dec z)) (n-1) u), valid _ hi, ?_⟩
  have eq : n = (n-1)+1 := by omega
  rw [eq] at cyclic
  exact cyclic

#print axioms splitLengths
#print axioms dualSupportBound
#print axioms twoSlices
#print axioms parityBase
#print axioms relationTooSmall
#print axioms imageClosure
#print axioms decoderTransfer
#print axioms iterClosed
#print axioms iterAdd
#print axioms repeatedCreatesCycle
#print axioms cycleCertificateSound
end C1192
