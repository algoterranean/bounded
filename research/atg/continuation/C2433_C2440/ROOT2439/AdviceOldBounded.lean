import AdviceOldBridge
import StandardV0

/-! Coordinate bounded truth on the genuine full old-language model.
Every old bounded number witness is a polynomial-magnitude sequence,
so arbitrary such choices are represented, not merely computable ones.
No analogous assertion for existential string quantification is made. -/
namespace ATG.AdviceNative2431
open ATG.TwoSorted ATG.StandardV0 ATG.BinaryPVGrammarBits ATG.BinaryPVCut Filter
noncomputable section
set_option maxHeartbeats 2500000

abbrev NR (U : Ultrafilter Nat) := {r : Seq // Small U r}
abbrev SR (U : Ultrafilter Nat) := {r : Seq // represented U r}
def oldN (U : Ultrafilter Nat) (r : Nat → NR U) : NEnv (oldModel U) :=
  fun j => oldNumMk U (r j).val (r j).property
def oldS (U : Ultrafilter Nat) (s : Nat → SR U) : SEnv (oldModel U) :=
  fun j => (fullHull U).qmk (s j).val (s j).property
def stdN {U : Ultrafilter Nat} (r : Nat → NR U) (m : Nat) : NEnv stdCanonical :=
  fun j => (r j).val m
def stdS {U : Ultrafilter Nat} (s : Nat → SR U) (m : Nat) : SEnv stdCanonical :=
  fun j => ⟨((s j).val m).bits,bits_canon _⟩

theorem oldN_surj (U : Ultrafilter Nat) (n : NEnv (oldModel U)) :
    ∃ r : Nat → NR U, oldN U r = n := by
  let H := fullHull U
  refine ⟨fun j => ⟨(H.pick (n j).val).val,(n j).property⟩,?_⟩
  funext j
  apply Subtype.ext
  exact H.pick_mk _
theorem oldS_surj (U : Ultrafilter Nat) (s : SEnv (oldModel U)) :
    ∃ r : Nat → SR U, oldS U r = s :=
  ⟨fun j => (fullHull U).pick (s j),funext (fun _ => (fullHull U).pick_mk _)⟩

theorem mk_eq_num (U : Ultrafilter Nat) (r s : Seq) (hr : Small U r) (hs : Small U s) :
    oldNumMk U r hr = oldNumMk U s hs ↔ (∀ᶠ m in (U : Filter Nat), r m=s m) := by
  constructor
  · intro h
    exact ((fullHull U).mk_eq _ _ _ _).mp (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    exact ((fullHull U).mk_eq _ _ _ _).mpr h

theorem old_le_coord (U : Ultrafilter Nat) (r s : Seq) (hr : Small U r) (hs : Small U s) :
    (oldModel U).le (oldNumMk U r hr) (oldNumMk U s hs) ↔
      (∀ᶠ m in (U : Filter Nat), r m≤s m) :=
  (fullHull U).le_coord _ _ _ _

theorem numOf_coord (U : Ultrafilter Nat) (s : Seq) (hs : represented U s) :
    numOf U ((fullHull U).qmk s hs) = oldNumMk U (fun m => (s m).size) (represented_size U hs) := by
  exact (mk_eq_num U _ _ _ _).mpr (((fullHull U).pick_coord s hs).mono (fun _ h => congrArg Nat.size h))

theorem add_coord (U : Ultrafilter Nat) (r s : NR U) :
    (oldModel U).add (oldNumMk U r.val r.property) (oldNumMk U s.val s.property) =
      oldNumMk U (fun m => r.val m+s.val m) (small_add U r.property s.property) := by
  apply (mk_eq_num U _ _ (small_add U (oldNumMk U r.val r.property).property (oldNumMk U s.val s.property).property) _).mpr
  exact ((((fullHull U).pick_coord r.val (small_rep U r.property)).and
      ((fullHull U).pick_coord s.val (small_rep U s.property))).mono (fun m h => by change _ + _ = _ + _; exact congrArg₂ Nat.add h.1 h.2))

theorem mul_coord (U : Ultrafilter Nat) (r s : NR U) :
    (oldModel U).mul (oldNumMk U r.val r.property) (oldNumMk U s.val s.property) =
      oldNumMk U (fun m => r.val m*s.val m) (small_mul U r.property s.property) := by
  apply (mk_eq_num U _ _ (small_mul U (oldNumMk U r.val r.property).property (oldNumMk U s.val s.property).property) _).mpr
  exact ((((fullHull U).pick_coord r.val (small_rep U r.property)).and
      ((fullHull U).pick_coord s.val (small_rep U s.property))).mono (fun m h => by change _ * _ = _ * _; exact congrArg₂ Nat.mul h.1 h.2))

def termSeq (U : Ultrafilter Nat) (r : Nat → NR U) (s : Nat → SR U) : NTerm → NR U
  | .var j => r j
  | .zero => ⟨fun _ => 0,small_const U 0⟩
  | .one => ⟨fun _ => 1,small_const U 1⟩
  | .length j => ⟨fun m => ((s j).val m).size,represented_size U (s j).property⟩
  | .add a b => ⟨fun m => (termSeq U r s a).val m+(termSeq U r s b).val m,
      small_add U (termSeq U r s a).property (termSeq U r s b).property⟩
  | .mul a b => ⟨fun m => (termSeq U r s a).val m*(termSeq U r s b).val m,
      small_mul U (termSeq U r s a).property (termSeq U r s b).property⟩

theorem termSeq_standard (U : Ultrafilter Nat) (r : Nat → NR U) (s : Nat → SR U)
    (t : NTerm) (m : Nat) :
    evalTerm stdCanonical (stdN r m) (stdS s m) t = (termSeq U r s t).val m := by
  induction t <;> simp_all [evalTerm,termSeq,stdN,stdS,stdCanonical,Nat.size_eq_bits_len]

theorem termSeq_model (U : Ultrafilter Nat) (r : Nat → NR U) (s : Nat → SR U) (t : NTerm) :
    evalTerm (oldModel U) (oldN U r) (oldS U s) t =
      oldNumMk U (termSeq U r s t).val (termSeq U r s t).property := by
  induction t with
  | var j => rfl
  | zero => rfl
  | one => rfl
  | length j => exact numOf_coord U (s j).val (s j).property
  | add a b ha hb =>
    simp only [evalTerm,ha,hb]
    exact add_coord U (termSeq U r s a) (termSeq U r s b)
  | mul a b ha hb =>
    simp only [evalTerm,ha,hb]
    exact mul_coord U (termSeq U r s a) (termSeq U r s b)

theorem bit_coord (U : Ultrafilter Nat) (a : NR U) (b : SR U) :
    (oldModel U).bit (oldNumMk U a.val a.property) ((fullHull U).qmk b.val b.property) ↔
     (∀ᶠ m in (U : Filter Nat), ATG.NonstandardStrings.rawBit (a.val m) (b.val m).bits) := by
  let H := fullHull U
  let r : Fin 2 → Seq := ![b.val,a.val]
  have hr : ∀ j, H.rep (r j) := by
    intro j
    cases j using Fin.cases
    · exact b.property
    · rename_i j
      rw [Fin.eq_zero j]
      exact small_rep U a.property
  change H.model.func bitCode ![H.qmk b.val b.property,H.qmk a.val (small_rep U a.property)] =
    H.qmk (fun _ => 1) (small_rep U (small_const U 1)) ↔ _
  have he : (![H.qmk b.val b.property,H.qmk a.val (small_rep U a.property)] : Fin 2 → H.Carrier) = H.env r hr := by
    funext j
    cases j using Fin.cases
    · rfl
    · rename_i j
      rw [Fin.eq_zero j]
      rfl
  rw [he,H.func_coord,H.mk_eq]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro m
  have he : (fun j => r j m) = ![b.val m,a.val m] := by
    funext j
    cases j using Fin.cases
    · rfl
    · rename_i j; rw [Fin.eq_zero j]; rfl
  rw [he,bitCode_exact,rawBit_numeric]

theorem push_oldN (U : Ultrafilter Nat) (y : NR U) (r : Nat → NR U) :
    push (oldNumMk U y.val y.property) (oldN U r) = oldN U (push y r) := by
  funext j; cases j <;> rfl
theorem push_stdN {U : Ultrafilter Nat} (y : NR U) (r : Nat → NR U) (m : Nat) :
    push (y.val m) (stdN r m) = stdN (push y r) m := by
  funext j; cases j <;> rfl

theorem small_choice (U : Ultrafilter Nat) (b : NR U) (p : Nat → Nat → Prop)
    (h : ∀ᶠ m in (U : Filter Nat), ∃ y ≤ b.val m, p m y) :
    ∃ y : NR U, ∀ᶠ m in (U : Filter Nat), y.val m≤b.val m ∧ p m (y.val m) := by
  classical
  let y : Seq := fun m => if e : ∃ j ≤ b.val m, p m j then Classical.choose e else 0
  have hy : ∀ᶠ m in (U : Filter Nat), y m≤b.val m ∧ p m (y m) := h.mono (fun m hm => by
    simp only [y,dif_pos hm]; exact Classical.choose_spec hm)
  obtain ⟨k,hk⟩ := b.property
  exact ⟨⟨y,⟨k,(hy.and hk).mono (fun m h => h.1.1.trans h.2)⟩⟩,hy⟩

theorem bounded_coord (U : Ultrafilter Nat) (p : Formula) :
    ∀ (r : Nat → NR U) (s : Nat → SR U),
      Eval (oldModel U) (oldN U r) (oldS U s) p ↔
        (∀ᶠ m in (U : Filter Nat), Eval stdCanonical (stdN r m) (stdS s m) p) := by
  induction p with
  | falsum => intros; exact ⟨False.elim,Filter.eventually_const.mp⟩
  | truth => intros; exact ⟨fun _ => Filter.Eventually.of_forall (fun _ => trivial),fun _ => trivial⟩
  | eq a b =>
    intro r s
    simp only [Eval,termSeq_model,termSeq_standard]
    exact mk_eq_num U _ _ _ _
  | le a b =>
    intro r s
    simp only [Eval,termSeq_model,termSeq_standard,old_le_coord]
    rfl
  | strEq i j =>
    intro r s
    simp only [Eval,oldS,stdS,(fullHull U).mk_eq]
    apply Filter.eventually_congr
    exact Filter.Eventually.of_forall (fun m => by
      change (s i).val m = (s j).val m ↔ _
      constructor
      · intro h; apply Subtype.ext; exact congrArg Nat.bits h
      · intro h
        have e := congrArg (fun x : stdCanonical.Str => decodeBits x.val) h
        simpa only [decode_bits] using e)
  | bit a j =>
    intro r s
    simp only [Eval,termSeq_model,termSeq_standard]
    exact bit_coord U (termSeq U r s a) (s j)
  | not p ih => intros; simp only [Eval,ih,Ultrafilter.eventually_not]
  | and p q hp hq => intros; simp only [Eval,hp,hq,Filter.eventually_and]
  | or p q hp hq => intros; simp only [Eval,hp,hq,Ultrafilter.eventually_or]
  | implies p q hp hq => intros; simp only [Eval,hp,hq,Ultrafilter.eventually_imp]
  | someLE t p ih =>
    intro r s
    constructor
    · rintro ⟨y,hy,hp⟩
      let Y : NR U := ⟨((fullHull U).pick y.val).val,y.property⟩
      have he : oldNumMk U Y.val Y.property = y := Subtype.ext ((fullHull U).pick_mk _)
      rw [←he,termSeq_model,old_le_coord] at hy
      rw [←he,push_oldN,ih] at hp
      exact (hy.and hp).mono (fun m h => ⟨Y.val m,by rw [termSeq_standard]; exact h.1,by rw [push_stdN]; exact h.2⟩)
    · intro h
      have he : ∀ᶠ m in (U : Filter Nat), ∃ y ≤ (termSeq U r s t).val m,
          Eval stdCanonical (push y (stdN r m)) (stdS s m) p := by
        exact h.mono (fun m h => by simpa only [Eval,termSeq_standard] using h)
      obtain ⟨y,hy⟩ := small_choice U (termSeq U r s t) _ he
      refine ⟨oldNumMk U y.val y.property,?_,?_⟩
      · rw [termSeq_model,old_le_coord]
        exact hy.mono (fun _ h => h.1)
      · rw [push_oldN,ih]
        exact hy.mono (fun m h => by rw [←push_stdN]; exact h.2)
  | allLE t p ih =>
    intro r s
    constructor
    · intro h
      by_contra hn
      have hn' := Ultrafilter.eventually_not.mpr hn
      have he : ∀ᶠ m in (U : Filter Nat), ∃ y ≤ (termSeq U r s t).val m,
          ¬Eval stdCanonical (push y (stdN r m)) (stdS s m) p := by
        apply hn'.mono
        intro m hm
        simp only [Eval,termSeq_standard,not_forall] at hm
        obtain ⟨y,hy,hp⟩ := hm
        exact ⟨y,hy,hp⟩
      obtain ⟨y,hy⟩ := small_choice U (termSeq U r s t) _ he
      have hb : (oldModel U).le (oldNumMk U y.val y.property) (evalTerm (oldModel U) (oldN U r) (oldS U s) t) := by
        rw [termSeq_model,old_le_coord]; exact hy.mono (fun _ h => h.1)
      have hp := h (oldNumMk U y.val y.property) hb
      rw [push_oldN,ih] at hp
      exact Filter.eventually_const.mp ((hp.and hy).mono (fun m h => h.2.2 (by rw [push_stdN]; exact h.1)))
    · intro h y hy
      let Y : NR U := ⟨((fullHull U).pick y.val).val,y.property⟩
      have he : oldNumMk U Y.val Y.property = y := Subtype.ext ((fullHull U).pick_mk _)
      rw [←he,termSeq_model,old_le_coord] at hy
      rw [←he,push_oldN,ih]
      exact (h.and hy).mono (fun m h => by rw [←push_stdN]; exact h.1 _ (by rw [termSeq_standard]; exact h.2))

#print axioms oldN_surj
#print axioms oldS_surj
#print axioms termSeq_standard
#print axioms termSeq_model
#print axioms bit_coord
#print axioms small_choice
#print axioms bounded_coord
end
end ATG.AdviceNative2431
