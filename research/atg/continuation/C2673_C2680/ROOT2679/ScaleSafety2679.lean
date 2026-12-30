import Std

namespace ScaleSafety2679

/-- The enumeration is finite and its cost is charged externally. -/
def scan (cap : Nat → Nat) (recover : Nat → Nat → Bool) (n : Nat) : Bool :=
  (List.range (cap n+1)).any (fun m => recover m n)

theorem scan_detect (cap : Nat → Nat) (recover : Nat → Nat → Bool)
    (m n : Nat) (hm : m ≤ cap n) (hr : recover m n = true) :
    scan cap recover n = true := by
  simp only [scan,List.any_eq_true,List.mem_range]
  exact ⟨m,by omega,hr⟩

/-- Increasing target scale and a sub-exponential inverse seed cap are
the interface for an eventually hard target search. -/
theorem adaptive_scale_global_safety
    (cap : Nat → Nat) (mono : ∀ n₁ n₂, n₁ ≤ n₂ → cap n₁ ≤ cap n₂)
    (recover : Nat → Nat → Bool)
    (R V : Nat → List Bool → List Bool → Prop)
    (H : Nat → Nat → List Bool) (adviceCap : Nat → Nat)
    (projection : ∀ m a f c, a ≤ adviceCap m → R m f c →
        V m f (H m a) → ∃ n, m ≤ cap n ∧ recover m n = true)
    (hard : ∃ T, ∀ n ≥ T, scan cap recover n = false) :
    ∃ S, ∀ m ≥ S, ∀ a ≤ adviceCap m, ∀ f c,
      R m f c → ¬ V m f (H m a) := by
  obtain ⟨T,hh⟩ := hard
  refine ⟨cap T+1,?_⟩
  intro m hm a ha f c hr hv
  obtain ⟨n,hn,hx⟩ := projection m a f c ha hr hv
  have ht : T ≤ n := by
    by_cases h : T ≤ n
    · exact h
    · have hn' : n ≤ T := by omega
      have hh' := mono n T hn'
      omega
  have hc := scan_detect cap recover m n hn hx
  rw [hh n ht] at hc
  contradiction

/-- If the scale is below every tested hard-search index then an
accepted conflict would be a successful bounded enumeration. -/
theorem scan_cutoff_excludes (cap : Nat → Nat) (recover : Nat → Nat → Bool)
    (n : Nat) (hn : scan cap recover n = false) :
    ∀ m, m ≤ cap n → recover m n = false := by
  intro m hm
  cases hr : recover m n with
  | false => rfl
  | true =>
    have h := scan_detect cap recover m n hm hr
    rw [hn] at h
    contradiction

/-- Arithmetic inverse guard: unary source seed is bounded by the
exponential of its certified logarithmic scale. -/
theorem inverse_seed_bound (m b t : Nat) (hm : m+2 ≤ 2^b) (hbt : b ≤ t) :
    m ≤ 2^t := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hbt
  omega

/-- Fixed finite anchor extractors cannot transport a satisfiable source
when each has no valid target output. -/
theorem no_finite_transport {W T : Type} (source : W → Prop)
    (valid : T → Prop) (extract : Nat → W → T)
    (r : Nat) (w : W) (hw : source w)
    (none : ∀ i < r, ¬ valid (extract i w)) :
    ¬ (∀ v, source v → ∃ i < r, valid (extract i v)) := by
  intro h
  obtain ⟨i,hi,hv⟩ := h w hw
  exact none i hi hv

#print axioms scan_detect
#print axioms adaptive_scale_global_safety
#print axioms scan_cutoff_excludes
#print axioms inverse_seed_bound
#print axioms no_finite_transport
end ScaleSafety2679

namespace DecoderLibrary2679

/-- A finite prefix of individually eventual safe relations has a common
eventual cutoff. No effective bound on the cutoff is asserted. -/
theorem finite_prefix_cutoff
    (good : Nat → Nat → Prop)
    (each : ∀ i, ∃ N, ∀ m ≥ N, good i m) :
    ∀ k, ∃ N, ∀ m ≥ N, ∀ i < k, good i m := by
  intro k
  induction k with
  | zero =>
    exact ⟨0,by intro m hm i hi; omega⟩
  | succ k ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := each k
    refine ⟨max N M,?_⟩
    intro m hm i hi
    by_cases h : i < k
    · exact hN m (Nat.le_trans (Nat.le_max_left _ _) hm) i h
    · have he : i = k := by omega
      subst i
      exact hM m (Nat.le_trans (Nat.le_max_right _ _) hm)

/-- Arbitrarily chosen decoder index is safe when each fixed decoder is
eventually safe and a paid prefix guard checks every lower-index witness
routine. The verification of paid histories is a separate compiler obligation. -/
theorem indexed_global_safety
    (accept : Nat → Nat → List Bool → List Bool → Prop)
    (V : Nat → List Bool → List Bool → Prop)
    (H : Nat → Nat → Nat → List Bool)
    (cap : Nat → Nat → Nat)
    (individual : ∀ i j, ∃ N, ∀ m ≥ N, ∀ a ≤ cap j m, ∀ f c,
        accept i m f c → ¬V m f (H j m a))
    (guarded : Nat → Nat → List Bool → List Bool → Prop)
    (verify : ∀ i m f c, guarded i m f c → accept i m f c)
    (prefix_guard : ∀ i j m f c, j ≤ i → guarded i m f c →
        ∀ a ≤ cap j m, ¬V m f (H j m a)) :
    ∀ j, ∃ N, ∀ m ≥ N, ∀ a ≤ cap j m, ∀ i f c,
        guarded i m f c → ¬V m f (H j m a) := by
  intro j
  let good : Nat → Nat → Prop := fun i m =>
    ∀ a ≤ cap j m, ∀ f c, accept i m f c → ¬V m f (H j m a)
  obtain ⟨N,hN⟩ := finite_prefix_cutoff good (fun i => individual i j) j
  refine ⟨N,?_⟩
  intro m hm a ha i f c hg
  by_cases h : i < j
  · exact hN m hm i h a ha f c (verify i m f c hg)
  · exact prefix_guard i j m f c (by omega) hg a ha

#print axioms finite_prefix_cutoff
#print axioms indexed_global_safety

end DecoderLibrary2679
