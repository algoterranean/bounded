import Std
namespace C1195

theorem nodupSubsetLen {A : Type} [BEq A] [LawfulBEq A]
    (xs ys : List A) (hn : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha : a ∈ ys := hs (by simp)
    have hna := (List.nodup_cons.mp hn).1
    have hsub : xs ⊆ ys.erase a := by
      intro z hz
      have hza : z ≠ a := by
        intro eq
        subst z
        exact hna hz
      exact (List.mem_erase_of_ne hza).mpr (hs (by simp [hz]))
    have h := ih (ys.erase a) (List.nodup_cons.mp hn).2 hsub
    rw [List.length_erase_of_mem ha] at h
    have hp : ys.length > 0 := by
      apply List.ne_nil_iff_length_pos.mp
      intro e
      rw [e] at ha
      simp at ha
    simp
    omega

theorem freshIndex (xs : List Nat) (n : Nat) (h : xs.length < n) :
    ∃ i, i < n ∧ i ∉ xs := by
  classical
  apply Classical.byContradiction
  intro hno
  have hs : List.range n ⊆ xs := by
    intro a ha
    apply Classical.byContradiction
    intro hn
    exact hno ⟨a,List.mem_range.mp ha,hn⟩
  have hl := nodupSubsetLen (List.range n) xs List.nodup_range hs
  simp at hl
  omega

def MatchOK (p : List (Nat × Nat)) (N M : Nat) :=
  (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
  (∀ a, a ∈ p → a.1 < N ∧ a.2 < M)

theorem lookupFunctional (p : List (Nat × Nat)) (N M : Nat)
    (h : MatchOK p N M) (x y z : Nat)
    (ha : (x,y) ∈ p) (hb : (x,z) ∈ p) : y=z := by
  induction p with
  | nil => simp at ha
  | cons a p ih =>
    have hp : MatchOK p N M := by
      exact ⟨(List.nodup_cons.mp h.1).2,
        (List.nodup_cons.mp h.2.1).2,
        fun b hb => h.2.2 b (by simp [hb])⟩
    by_cases hea : (x,y)=a
    · subst a
      by_cases heab : (x,z)=(x,y)
      · exact (congrArg Prod.snd heab).symm
      · have hmem : (x,z) ∈ p := by simpa [List.mem_cons, heab] using hb
        exact False.elim ((List.nodup_cons.mp h.1).1 (List.mem_map.mpr ⟨(x,z),hmem,rfl⟩))
    · have ham : (x,y) ∈ p := by simpa [List.mem_cons, hea] using ha
      by_cases heb : (x,z)=a
      · subst a
        exact False.elim ((List.nodup_cons.mp h.1).1 (List.mem_map.mpr ⟨(x,y),ham,rfl⟩))
      · have hbm : (x,z) ∈ p := by simpa [List.mem_cons, heb] using hb
        exact ih hp ham hbm

theorem extendMatch (p : List (Nat × Nat)) (N M x y : Nat)
    (h : MatchOK p N M) (hx : x < N) (hy : y < M)
    (hxf : x ∉ p.map Prod.fst) (hyf : y ∉ p.map Prod.snd) :
    MatchOK ((x,y)::p) N M := by
  refine ⟨List.nodup_cons.mpr ⟨hxf,h.1⟩, List.nodup_cons.mpr ⟨hyf,h.2.1⟩, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with he | hm
  · subst a
    exact ⟨hx,hy⟩
  · exact h.2.2 a hm

theorem replyCompressor (p : List (Nat × Nat)) (N M x : Nat)
    (h : MatchOK p N M) (hlen : p.length < M)
    (hx : x < N) (hxf : x ∉ p.map Prod.fst) :
    ∃ y, MatchOK ((x,y)::p) N M := by
  obtain ⟨y,hy,hyf⟩ := freshIndex (p.map Prod.snd) M (by simpa using hlen)
  exact ⟨y, extendMatch p N M x y h hx hy hxf hyf⟩

theorem replyDecompressor (p : List (Nat × Nat)) (N M y : Nat)
    (h : MatchOK p N M) (hlen : p.length < N)
    (hy : y < M) (hyf : y ∉ p.map Prod.snd) :
    ∃ x, MatchOK ((x,y)::p) N M := by
  obtain ⟨x,hx,hxf⟩ := freshIndex (p.map Prod.fst) N (by simpa using hlen)
  exact ⟨x, extendMatch p N M x y h hx hy hxf hyf⟩

-- A final output can be matched as long as the table is not saturated.
theorem protectFinal (p : List (Nat × Nat)) (N M x : Nat)
    (h : MatchOK p N M) (hlen : p.length < M) (hx : x < N) :
    ∃ p' y, MatchOK p' N M ∧ (x,y) ∈ p' ∧ p ⊆ p' := by
  classical
  by_cases hm : x ∈ p.map Prod.fst
  · obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
    exact ⟨p,a.2,h,by cases a; simp at he; simp [← he,ha],fun _ h => h⟩
  · obtain ⟨y,hy⟩ := replyCompressor p N M x h hlen hx hm
    exact ⟨(x,y)::p,y,hy,by simp,fun _ h => by simp [h]⟩

-- Monotone success implies simultaneous failure at smaller horizons.
theorem lowerHorizon {E : Type} (S : E → Nat → Prop)
    (mono : ∀ e a b, a ≤ b → S e a → S e b)
    (e : E) (T : Nat) (h : ¬S e T) :
    ∀ t, t ≤ T → ¬S e t :=
  fun t ht hsmall => h (mono e t T ht hsmall)

theorem tupleFailure {E : Type} (S : E → Nat → Prop)
    (mono : ∀ e a b, a ≤ b → S e a → S e b)
    (e : E) (m K : Nat) (h : ¬S e ((m+2)^K)) :
    ∀ k, k ≤ K → ¬S e ((m+2)^k) := by
  intro k hk
  apply lowerHorizon S mono e _ h
  exact Nat.pow_le_pow_right (by omega) hk

-- The two-sided local Q check: terminal verdict and real witness (YES)
-- or exclusion of the submitted witness (NO).
def LocalQ (sat : Bool) (validSubmitted : Bool) (verdict : Bool)
    (positiveWitness : Bool) : Prop :=
  (verdict = true ∧ positiveWitness = true ∧ sat = true) ∨
  (verdict = false ∧ validSubmitted = false)

theorem wrongNoBlocked (sat verdict positiveWitness : Bool)
    (hn : verdict = false) :
    ¬ LocalQ sat true verdict positiveWitness := by
  simp [LocalQ,hn]

theorem wrongYesBlocked (submitted verdict positiveWitness : Bool)
    (hy : verdict = true) :
    ¬ LocalQ false submitted verdict positiveWitness := by
  simp [LocalQ,hy]

theorem traceMustExceed (cap elapsed recordLength : Nat)
    (timeout : cap < elapsed) (actualBound : elapsed ≤ recordLength) :
    cap < recordLength :=
  Nat.lt_of_lt_of_le timeout actualBound

theorem forcedClock (cap n d elapsed : Nat)
    (timeout : cap < elapsed) (clock : elapsed ≤ (n+2)^d) :
    cap < (n+2)^d :=
  Nat.lt_of_lt_of_le timeout clock

#print axioms nodupSubsetLen
#print axioms freshIndex
#print axioms lookupFunctional
#print axioms extendMatch
#print axioms replyCompressor
#print axioms replyDecompressor
#print axioms protectFinal
#print axioms lowerHorizon
#print axioms tupleFailure
#print axioms wrongNoBlocked
#print axioms wrongYesBlocked
#print axioms traceMustExceed
#print axioms forcedClock
end C1195
