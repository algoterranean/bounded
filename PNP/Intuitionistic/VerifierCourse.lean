import PNP.Intuitionistic.VerifierTransition
import PNP.Intuitionistic.PackedCourse

/-! Packed parser certificates and finite executions have the same meaning. -/
namespace PNP.Intuitionistic.SATArithmetic

def courseRow (course width i : Nat) : Nat := course / 2 ^ (i * width) % 2 ^ width

def PackedAt (course width i value : Nat) : Prop :=
  2 ^ (i * width) ≤ 2 * course + 2 ∧ 2 ^ width ≤ 2 * course + 2 ∧
    value = courseRow course width i

theorem field_packedAt (c i d v : ATerm) (ρ : NEnv) :
    (field c i d v).truth ρ ↔ PackedAt (c.eval ρ) (d.eval ρ) (i.eval ρ) (v.eval ρ) :=
  field_truth c i d v ρ

theorem courseRow_le (c d i : Nat) : courseRow c d i ≤ c :=
  Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)

def CourseEdge (x a n m c i : Nat) : Prop :=
  PackedAt c (verifierWidth n) i (courseRow c (verifierWidth n) i) ∧
  PackedAt c (verifierWidth n) (i + 1) (courseRow c (verifierWidth n) (i + 1)) ∧
  ParserStep n m a (x / 2 ^ (n - i - 1) % 2)
    (courseRow c (verifierWidth n) i) (courseRow c (verifierWidth n) (i + 1))

private theorem edge_certificate (x a n m c i : Nat) (hnx : n ≤ x) (hi : i < n) :
    (∃ before, before ≤ c + x + a + 16 ∧ ∃ after, after ≤ c + x + a + 16 ∧
      ∃ digit, digit ≤ c + x + a + 16 ∧ ∃ off, off ≤ c + x + a + 16 ∧
      PackedAt c (verifierWidth n) i before ∧ PackedAt c (verifierWidth n) (i + 1) after ∧
      off + i + 1 = n ∧ digit = x / 2 ^ off % 2 ∧ ParserStep n m a digit before after) ↔
    CourseEdge x a n m c i := by
  constructor
  · rintro ⟨before, _, after, _, digit, _, off, _, hb, ha, he, hd, hs⟩
    have hoff : off = n - i - 1 := by omega
    subst off
    rw [hb.2.2, ha.2.2, hd] at hs
    exact ⟨⟨hb.1, hb.2.1, rfl⟩, ⟨ha.1, ha.2.1, rfl⟩, hs⟩
  · rintro ⟨hb, ha, hs⟩
    have hb' := courseRow_le c (verifierWidth n) i
    have ha' := courseRow_le c (verifierWidth n) (i + 1)
    have hd := Nat.mod_lt (x / 2 ^ (n - i - 1)) (by decide : 0 < 2)
    exact ⟨_, by omega, _, by omega, _, by omega, n - i - 1, by omega,
      hb, ha, by omega, rfl, hs⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem verifierEdge_truth (x a n m c i : ATerm) (ρ : NEnv)
    (hm : m.eval ρ ≤ n.eval ρ) (hnx : n.eval ρ ≤ x.eval ρ) (hi : i.eval ρ < n.eval ρ) :
    (verifierEdge x a n m c i).truth ρ ↔
      CourseEdge (x.eval ρ) (a.eval ρ) (n.eval ρ) (m.eval ρ) (c.eval ρ) (i.eval ρ) := by
  let ts := (c + x + a + 16) :: [x, a, n, m, c, i]
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v k : Nat) (hv : fresh ts ≤ v) :
      t.eval (σ.set v k) = t.eval σ := eval_set_ge_fresh h σ v k hv
  have hx := ht x (by simp [ts])
  have ha := ht a (by simp [ts])
  have hn := ht n (by simp [ts])
  have hm' := ht m (by simp [ts])
  have hc := ht c (by simp [ts])
  have hi' := ht i (by simp [ts])
  dsimp only [ts] at hx ha hn hm' hc hi'
  simp (disch := (simp (disch := omega) only [hn, hm']; exact hm)) only
    [verifierEdge, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, ands_cons_truth, ands_nil_truth, and_true,
    field_packedAt, bit_truth, verifierStep_truth, ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hx, ha, hn, hm', hc, hi', NEnv.set, if_neg]
  simp only [ite_true]
  exact edge_certificate _ _ _ _ _ _ hnx hi

theorem verifierFinal_truth (x a n m c : ATerm) (ρ : NEnv) :
    (verifierFinal x a n m c).truth ρ ↔
      ∃ seen, seen ≤ n.eval ρ ∧ PackedAt (c.eval ρ) (verifierWidth (n.eval ρ)) (n.eval ρ)
        ((ParserState.final seen).code (n.eval ρ)) := by
  let ts := n :: [x, a, n, m, c]
  have hn (σ : NEnv) (v k : Nat) (hv : fresh ts ≤ v) :
      n.eval (σ.set v k) = n.eval σ := eval_set_ge_fresh (by simp [ts]) σ v k hv
  have hc (σ : NEnv) (v k : Nat) (hv : fresh ts ≤ v) :
      c.eval (σ.set v k) = c.eval σ := eval_set_ge_fresh (by simp [ts]) σ v k hv
  dsimp only [ts] at hn hc
  simp only [verifierFinal, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, Nat.add_zero,
    Formula.bEx, Formula.truth, field_packedAt, verifierRow_eval, ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hn, hc]
  rfl

def PackedRun (x a n m c : Nat) : Prop :=
  PackedAt c (verifierWidth n) 0 (ParserState.initial.code n) ∧
  (∃ seen, seen ≤ n ∧ PackedAt c (verifierWidth n) n ((ParserState.final seen).code n)) ∧
  ∀ i, i < n → CourseEdge x a n m c i

def ParserRun (x a n m : Nat) : Prop :=
  ∃ trace : Nat → Nat, trace 0 = ParserState.initial.code n ∧
    (∃ seen, seen ≤ n ∧ trace n = (ParserState.final seen).code n) ∧
    ∀ i, i < n → ParserStep n m a (x / 2 ^ (n - i - 1) % 2) (trace i) (trace (i + 1))

theorem packedRun_iff (x a n m : Nat) (hn : 1 ≤ n) (hlen : n + 1 ≤ bitLength x) (ρ : NEnv) :
    (∃ c, c ≤ (certificateBound (.num x) (.num a)).eval ρ ∧ PackedRun x a n m c) ↔
      ParserRun x a n m := by
  constructor
  · rintro ⟨c, _, hfirst, ⟨seen, hseen, hlast⟩, hs⟩
    exact ⟨courseRow c (verifierWidth n), hfirst.2.2.symm,
      ⟨seen, hseen, hlast.2.2.symm⟩, fun i hi => (hs i hi).2.2⟩
  · rintro ⟨trace, hfirst, ⟨seen, hseen, hlast⟩, hs⟩
    have hfinal : (ParserState.final seen).Valid n := by
      simpa only [ParserState.final, ParserState.Valid, Nat.zero_le, Nat.le_refl, true_and, and_true]
        using hseen
    have hwidth (i : Nat) (hi : i ≤ n) : trace i < 2 ^ verifierWidth n := by
      by_cases hlt : i < n
      · obtain ⟨s, hv, he, _⟩ := hs i hlt
        rw [he]
        exact ParserState.code_width hv
      · have he : i = n := by omega
        rw [he, hlast]
        exact ParserState.code_width hfinal
    have hpos : 1 ≤ trace n := by rw [hlast]; simp only [ParserState.final, ParserState.code]; omega
    let c := packCourse (2 ^ verifierWidth n) trace (n + 1)
    have hf (i : Nat) (hi : i ≤ n) : PackedAt c (verifierWidth n) i (trace i) :=
      (field_packedAt _ _ _ _ ρ).mp (packCourse_field (verifierWidth n) n hn trace hwidth hpos i hi ρ)
    refine ⟨c, packCourse_certificateBound x a n hlen trace hwidth ρ, ?_, ?_, ?_⟩
    · rw [← hfirst]; exact hf 0 (by omega)
    · exact ⟨seen, hseen, by rw [← hlast]; exact hf n (Nat.le_refl _)⟩
    · intro i hi
      have hb := hf i (by omega)
      have ha := hf (i + 1) (by omega)
      refine ⟨⟨hb.1, hb.2.1, rfl⟩, ⟨ha.1, ha.2.1, rfl⟩, ?_⟩
      rw [← hb.2.2, ← ha.2.2]
      exact hs i hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem verifierCourse_truth (x a n m : ATerm) (ρ : NEnv)
    (hm : m.eval ρ ≤ n.eval ρ) (hn : 1 ≤ n.eval ρ) (hlen : n.eval ρ + 1 ≤ bitLength (x.eval ρ)) :
    (verifierCourse x a n m).truth ρ ↔ ParserRun (x.eval ρ) (a.eval ρ) (n.eval ρ) (m.eval ρ) := by
  let ts := certificateBound x a :: [x, a, n, m]
  let s := fresh ts
  let j := fresh (n :: [x, a, n, m, .var s])
  have hj : s < j := var_lt_fresh
    (by simp : ATerm.var s ∈ n :: [x, a, n, m, .var s]) (by simp [ATerm.vars])
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v k : Nat) (hv : s ≤ v) :
      t.eval (σ.set v k) = t.eval σ := eval_set_ge_fresh h σ v k hv
  have hx := ht x (by simp [ts])
  have ha := ht a (by simp [ts])
  have hn' := ht n (by simp [ts])
  have hm' := ht m (by simp [ts])
  have hbound := ht (certificateBound x a) (by simp [ts])
  have hnx : n.eval ρ ≤ x.eval ρ := by have := bitLength_le_self (x.eval ρ); omega
  have edges (c : Nat) :
      (∀ i, i < n.eval ρ → (verifierEdge x a n m (.var s) (.var j)).truth ((ρ.set s c).set j i)) ↔
      (∀ i, i < n.eval ρ → CourseEdge (x.eval ρ) (a.eval ρ) (n.eval ρ) (m.eval ρ) c i) := by
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro hi
    have he := verifierEdge_truth x a n m (.var s) (.var j) ((ρ.set s c).set j i)
    simp (disch := omega) only [ATerm.eval, hx, ha, hn', hm',
      NEnv.set, if_neg, ite_true] at he
    exact he hm hnx hi
  dsimp only [ts, s, j] at hx ha hn' hm' hbound hj
  dsimp only [ts, s, j] at edges
  simp only [verifierCourse, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, Nat.add_zero,
    Formula.bEx, Formula.truth, ands_cons_truth, ands_nil_truth, and_true,
    field_packedAt, verifierRow_eval, verifierFinal_truth, forallLt_truth,
    ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hn', hbound]
  simp only [edges]
  change (∃ c, c ≤ (certificateBound x a).eval ρ ∧
    PackedRun (x.eval ρ) (a.eval ρ) (n.eval ρ) (m.eval ρ) c) ↔ _
  have he : (certificateBound x a).eval ρ =
      (certificateBound (.num (x.eval ρ)) (.num (a.eval ρ))).eval ρ := by
    simp only [certificateBound_eval, ATerm.eval]
  rw [he]
  exact packedRun_iff _ _ _ _ hn hlen ρ

/-- Exact meaning of the frozen verifier, without arithmetic witnesses. -/
def Verified (x a : Nat) : Prop :=
  1 ≤ x ∧ 1 ≤ a ∧ ∃ n m, n + 1 = bitLength x ∧ m + 1 = bitLength a ∧
    2 ≤ n ∧ m ≤ n ∧ ParserRun x a n m

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem verifier_truth (x a : ATerm) (ρ : NEnv) :
    (verifier x a).truth ρ ↔ Verified (x.eval ρ) (a.eval ρ) := by
  let ts := (x + a + 16) :: [x, a]
  have ht (t : ATerm) (h : t ∈ ts) (σ : NEnv) (v k : Nat) (hv : fresh ts ≤ v) :
      t.eval (σ.set v k) = t.eval σ := eval_set_ge_fresh h σ v k hv
  have hx := ht x (by simp [ts])
  have ha := ht a (by simp [ts])
  dsimp only [ts] at hx ha
  have course (n m : Nat) := verifierCourse_truth x a
    (.var (fresh ts)) (.var (fresh ts + 1)) ((ρ.set (fresh ts) n).set (fresh ts + 1) m)
  dsimp only [ts] at course
  simp (disch := omega) only [ATerm.eval, hx, ha, NEnv.set, if_neg, ite_true] at course
  simp only [verifier, boundedN, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_cons, List.foldr_nil, List.foldr_append, Nat.add_zero,
    Formula.bEx, Formula.truth, ands_cons_truth, ands_nil_truth, and_true,
    ATerm.eval, NEnv.set_same]
  simp (disch := omega) only [hx, ha, NEnv.set, if_neg]
  simp only [ite_true]
  constructor
  · rintro ⟨n, _, m, _, hx, ha, hn, hm, h2, hmn, hr⟩
    exact ⟨hx, ha, n, m, hn, hm, h2, hmn, (course n m hmn (by omega) (by omega)).mp hr⟩
  · rintro ⟨hx, ha, n, m, hn, hm, h2, hmn, hr⟩
    have hxl := bitLength_le_self (x.eval ρ)
    have hal := bitLength_le_self (a.eval ρ)
    exact ⟨n, by omega, m, by omega, hx, ha, hn, hm, h2, hmn,
      (course n m hmn (by omega) (by omega)).mpr hr⟩

end PNP.Intuitionistic.SATArithmetic
