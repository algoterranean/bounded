import Std

/-! Coordinate semantics for binary numbers in a full polynomial numeric-advice
hull. The checker interface asks for actual terminal evidence and raw Val,
with fixed-query witness transport, not ambient SAT correctness.
No induction or collection field occurs in the model premises. -/
namespace G2420

abbrev Seq := Nat → Nat

structure Large where
  mem : (Nat → Prop) → Prop
  whole : mem (fun _ => True)
  proper : ¬mem (fun _ => False)
  mono : ∀ {p q : Nat → Prop}, (∀ n, p n → q n) → mem p → mem q
  inter : ∀ {p q : Nat → Prop}, mem p → mem q → mem (fun n => p n ∧ q n)
  split : ∀ p : Nat → Prop, mem p ∨ mem (fun n => ¬p n)

namespace Large

theorem not_both (U : Large) {p : Nat → Prop} (hp : U.mem p) (hn : U.mem (fun m => ¬p m)) : False :=
  U.proper (U.mono (fun _ h => h.2 h.1) (U.inter hp hn))

theorem neg_of_not (U : Large) {p : Nat → Prop} (h : ¬ U.mem p) :
    U.mem (fun m => ¬p m) := by
  exact (U.split p).resolve_left h

theorem congr (U : Large) {p q : Nat → Prop}
    (h : U.mem (fun n => p n ↔ q n)) : U.mem p ↔ U.mem q :=
  ⟨fun hp => U.mono (fun _ t => t.2.mp t.1) (U.inter hp h),
   fun hq => U.mono (fun _ t => t.2.mpr t.1) (U.inter hq h)⟩

theorem exists_choice (U : Large) {P : Nat → Nat → Prop}
    (h : U.mem (fun m => ∃ i, P m i)) : ∃ i : Seq, U.mem (fun m => P m (i m)) := by
  classical
  let i : Seq := fun m => if e : ∃ j, P m j then Classical.choose e else 0
  refine ⟨i, U.mono ?_ h⟩
  intro m h
  simp only [i, dif_pos h]
  exact Classical.choose_spec h

end Large

/-- Standard binary length, with zero of length zero. -/
def bits (t : Nat) : Nat := if t = 0 then 0 else t.log2 + 1

def pref (t i : Nat) : Nat := t / (2 ^ (bits t - i))

theorem bits_zero : bits 0 = 0 := rfl

theorem bits_half (t : Nat) (h : t > 0) : bits (t / 2) = bits t - 1 := by
  by_cases h2 : 2 ≤ t
  · have hq : t / 2 ≠ 0 := by omega
    have ht : t ≠ 0 := by omega
    simp only [bits, if_neg hq, if_neg ht]
    rw [Nat.log2_def t, if_pos h2]
    omega
  · have ht : t = 1 := by omega
    subst t
    decide

theorem prefix_zero (t : Nat) : pref t 0 = 0 := by
  by_cases h : t = 0
  · simp [pref,h]
  · have hp : t < 2 ^ (bits t) := by
      simp only [bits, if_neg h]
      exact Nat.lt_log2_self
    exact Nat.div_eq_of_lt (by simpa [pref] using hp)

theorem prefix_end (t : Nat) : pref t (bits t) = t := by simp [pref]

theorem prefix_parent (t i : Nat) (hi : i < bits t) :
    pref t (i+1) / 2 = pref t i := by
  unfold pref
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  rw [show (bits t - (i+1)).succ = bits t-i by omega]

structure Hull where
  U : Large
  rep : Seq → Prop
  const : ∀ n, rep (fun _ => n)
  equiv : ∀ {x y}, rep x → U.mem (fun m => x m = y m) → rep y
  half : ∀ {x}, rep x → rep (fun m => x m / 2)
  length : ∀ {x}, rep x → rep (fun m => bits (x m))
  succ : ∀ {x}, rep x → rep (fun m => x m + 1)
  prefixRep : ∀ {x i}, rep x → rep i → rep (fun m => pref (x m) (i m))
  /-- Full small-index advice closure; bounds are numerical magnitudes at
      most the binary length of a represented explicit word. -/
  small : ∀ {x i}, rep x → U.mem (fun m => i m ≤ bits (x m)) → rep i

namespace Hull

def Value (H : Hull) := {s : Seq // H.rep s}
def zero (H : Hull) : H.Value := ⟨fun _ => 0,H.const 0⟩
def halfV (H : Hull) (x : H.Value) : H.Value := ⟨fun m => x.val m / 2,H.half x.property⟩
def equivV (H : Hull) (x y : H.Value) : Prop := H.U.mem (fun m => x.val m = y.val m)

/-- Actual signed terminal evidence includes the fixed code, degree and
checked packed chronology in the predicate, with one immutable solver. 
The positive branch needs represented Val; only actual verdict functionality
is used in the ambient structure. -/
structure Solver (H : Hull) where
  terminal : Nat → Nat → Nat → Bool → Prop
  val : Nat → Nat → Prop
  unique : ∀ m f z z' b b', terminal m f z b → terminal m f z' b' → b = b'
  total : ∀ f : H.Value, ∃ z : H.Value, ∃ b : Bool,
    H.U.mem (fun m => terminal m (f.val m) (z.val m) b) ∧
    (b = true ↔ ∃ w : H.Value, H.U.mem (fun m => val (f.val m) (w.val m)))

def Solver.ambientYes {H : Hull} (D : Solver H) (m f : Nat) : Prop :=
  ∃ z, D.terminal m f z true

def Solver.representedSAT {H : Hull} (D : Solver H) (f : H.Value) : Prop :=
  ∃ w : H.Value, H.U.mem (fun m => D.val (f.val m) (w.val m))

theorem Solver.sign_agreement {H : Hull} (D : Solver H) (f : H.Value) :
    H.U.mem (fun m => D.ambientYes m (f.val m)) ↔ D.representedSAT f := by
  obtain ⟨z,b,ht,hb⟩ := D.total f
  cases b with
  | false =>
    have hn : H.U.mem (fun m => ¬D.ambientYes m (f.val m)) := by
      apply H.U.mono (fun m hz => ?_) ht
      rintro ⟨r,hr⟩
      cases D.unique m _ _ _ _ _ hz hr
    have hs : ¬D.representedSAT f := by
      intro h
      have e := hb.mpr h
      cases e
    exact ⟨fun hy => (H.U.not_both hy hn).elim, fun hs' => (hs hs').elim⟩
  | true =>
    have hy : H.U.mem (fun m => D.ambientYes m (f.val m)) :=
      H.U.mono (fun _ h => ⟨_,h⟩) ht
    exact ⟨fun _ => hb.mp rfl, fun _ => hy⟩

/-- One fixed raw compiler and witness transport for a strict bounded
existential formula at a fixed represented parameter tuple. The relation is
the standard finite verifier (including witness bound); its existential
semantics below ranges only over represented witnesses. -/
structure Strict (H : Hull) (D : Solver H) where
  test : Nat → Nat → Nat → Prop
  query : Nat → Nat → Nat
  queryRep : ∀ x : H.Value, H.rep (fun m => query m (x.val m))
  lift : Nat → Nat → Nat → Nat
  project : Nat → Nat → Nat → Nat
  liftRep : ∀ x w : H.Value, H.rep (fun m => lift m (x.val m) (w.val m))
  projectRep : ∀ x w : H.Value, H.rep (fun m => project m (x.val m) (w.val m))
  lift_correct : ∀ m x w, test m x w → D.val (query m x) (lift m x w)
  project_correct : ∀ m x w, D.val (query m x) w → test m x (project m x w)

def Strict.holds {H : Hull} {D : Solver H} (A : Strict H D) (x : H.Value) : Prop :=
  ∃ w : H.Value, H.U.mem (fun m => A.test m (x.val m) (w.val m))

def Strict.raw {H : Hull} {D : Solver H} (A : Strict H D) (x : H.Value) : H.Value :=
  ⟨fun m => A.query m (x.val m),A.queryRep x⟩

theorem Strict.holds_iff_raw {H : Hull} {D : Solver H} (A : Strict H D) (x : H.Value) :
    A.holds x ↔ D.representedSAT (A.raw x) := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨⟨fun m => A.lift m (x.val m) (w.val m),A.liftRep x w⟩,
      H.U.mono (fun m h => A.lift_correct m _ _ h) hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨⟨fun m => A.project m (x.val m) (w.val m),A.projectRep x w⟩,
      H.U.mono (fun m h => A.project_correct m _ _ h) hw⟩

theorem Strict.holds_ambient_sign {H : Hull} {D : Solver H} (A : Strict H D) (x : H.Value) :
    A.holds x ↔ H.U.mem (fun m => D.ambientYes m (A.query m (x.val m))) :=
  (A.holds_iff_raw x).trans (D.sign_agreement (A.raw x)).symm

theorem Strict.respects_equiv {H : Hull} {D : Solver H} (A : Strict H D) (x y : H.Value)
    (h : H.equivV x y) : A.holds x ↔ A.holds y := by
  rw [A.holds_ambient_sign, A.holds_ambient_sign]
  exact H.U.congr (H.U.mono (fun m e => by rw [e]) h)

theorem finite_edge (P : Nat → Prop) (n : Nat) (h0 : P 0) (hn : ¬P n) :
    ∃ i, i < n ∧ P i ∧ ¬P (i+1) := by
  classical
  induction n with
  | zero => exact (hn h0).elim
  | succ n ih =>
    by_cases h : P n
    · exact ⟨n,by omega,h,hn⟩
    · obtain ⟨i,hi,ha,hb⟩ := ih h
      exact ⟨i,by omega,ha,hb⟩

/-- The PIND boundary is derived from actual ambient terminal predicates
and full small-index representation; no ambient SAT absoluteness, no
witness collection and no PIND are premised. -/
theorem strict_PIND {H : Hull} {D : Solver H} (A : Strict H D)
    (base : A.holds H.zero)
    (step : ∀ x : H.Value, A.holds (H.halfV x) → A.holds x) :
    ∀ t : H.Value, A.holds t := by
  classical
  intro t
  apply Classical.byContradiction
  intro hbad
  have h0 := (A.holds_ambient_sign H.zero).mp base
  have hn := H.U.neg_of_not (fun h => hbad ((A.holds_ambient_sign t).mpr h))
  let P : Nat → Nat → Prop := fun m i => D.ambientYes m (A.query m (pref (t.val m) i))
  have he : H.U.mem (fun m => ∃ i, i < bits (t.val m) ∧ P m i ∧ ¬P m (i+1)) := by
    apply H.U.mono _ (H.U.inter h0 hn)
    intro m h
    apply finite_edge (P m) (bits (t.val m))
    · simpa [P,prefix_zero,zero] using h.1
    · simpa [P,prefix_end] using h.2
  obtain ⟨i,hi⟩ := H.U.exists_choice he
  have hrep : H.rep i := H.small t.property (H.U.mono (fun _ h => Nat.le_of_lt h.1) hi)
  have hsrep : H.rep (fun m => i m + 1) := H.succ hrep
  let p : H.Value := ⟨fun m => pref (t.val m) (i m),H.prefixRep t.property hrep⟩
  let q : H.Value := ⟨fun m => pref (t.val m) (i m+1),H.prefixRep t.property hsrep⟩
  have hp : A.holds p := (A.holds_ambient_sign p).mpr (H.U.mono (fun _ h => h.2.1) hi)
  have hq : ¬A.holds q := fun yes => H.U.not_both ((A.holds_ambient_sign q).mp yes)
    (H.U.mono (fun _ h => h.2.2) hi)
  have hpar : H.equivV (H.halfV q) p := H.U.mono (fun m h => prefix_parent (t.val m) (i m) h.1) hi
  exact hq (step q ((A.respects_equiv _ _ hpar).mpr hp))

end Hull

#print axioms bits_half
#print axioms prefix_parent
#print axioms Hull.Solver.sign_agreement
#print axioms Hull.Strict.holds_iff_raw
#print axioms Hull.strict_PIND
end G2420
