import TwoSortedSemantics

/-! Explicit bounded numerical selector and Boolean comprehension at ordinary
finite inputs. No arbitrary choice or string search in this implementation.
Complexity circuit realization / depth is separate from correctness. -/
namespace ATG.BoundedSelectorEval
open ATG.TwoSorted

def raw : Model where
  Num := Nat
  Str := List Bool
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  length := List.length
  le := Nat.le
  bit := fun j s => (s[j]?).getD false = true

def tn (n : Nat → Nat) (s : Nat → List Bool) : NTerm → Nat
  | .var i => n i
  | .zero => 0
  | .one => 1
  | .add a b => tn n s a + tn n s b
  | .mul a b => tn n s a * tn n s b
  | .length i => (s i).length

theorem tn_correct (n : Nat → Nat) (s : Nat → List Bool) (t : NTerm) :
    tn n s t = evalTerm raw n s t := by
  induction t with
  | var | zero | one | length => rfl
  | add a b ia ib => simp [tn,evalTerm,raw,ia,ib]
  | mul a b ia ib => simp [tn,evalTerm,raw,ia,ib]

def test (n : Nat → Nat) (s : Nat → List Bool) : Formula → Bool
  | .falsum => false
  | .truth => true
  | .eq a b => tn n s a == tn n s b
  | .strEq i j => s i == s j
  | .le a b => decide (tn n s a ≤ tn n s b)
  | .bit a i => ((s i)[tn n s a]?).getD false
  | .not p => !(test n s p)
  | .and p q => test n s p && test n s q
  | .or p q => test n s p || test n s q
  | .implies p q => !(test n s p) || test n s q
  | .allLE t p => (List.range (tn n s t+1)).all (fun i => test (push i n) s p)
  | .someLE t p => (List.range (tn n s t+1)).any (fun i => test (push i n) s p)

theorem test_correct (p : Formula) : ∀ n s, test n s p = true ↔ Eval raw n s p := by
  induction p with
  | falsum | truth => intros; simp [test,Eval]
  | eq | le | bit => intros; simp [test,Eval,raw,tn_correct]
  | strEq => intros; simp [test,Eval]
  | not p ih => intro n s; simp [test,Eval,← ih]
  | and p q ip iq => intro n s; simp [test,Eval,ip,iq]
  | or p q ip iq => intro n s; simp [test,Eval,ip,iq]
  | implies p q ip iq =>
    intro n s
    simp [test,Eval,← ip,← iq]
    cases test n s p <;> cases test n s q <;> decide
  | allLE t p ih =>
    intro n s
    simp [test,Eval,List.all_eq_true,ih,tn_correct,raw,Nat.lt_succ_iff]
  | someLE t p ih =>
    intro n s
    simp [test,Eval,List.any_eq_true,ih,tn_correct,raw,Nat.lt_succ_iff]

def select (t : NTerm) (p : Formula) (n : Nat → Nat) (s : Nat → List Bool) : Nat :=
  ((List.range (tn n s t+1)).find? (fun i => test (push i n) s p)).getD 0

theorem select_fits (t : NTerm) (p : Formula) (n : Nat → Nat) (s : Nat → List Bool) :
    select t p n s ≤ tn n s t := by
  unfold select
  cases h : (List.range (tn n s t+1)).find? (fun i => test (push i n) s p) with
  | none => simp
  | some a =>
    have hm := List.mem_of_find?_eq_some h
    simp only [List.mem_range,Nat.lt_succ_iff] at hm
    exact hm

theorem select_correct (t : NTerm) (p : Formula) (n : Nat → Nat) (s : Nat → List Bool)
    (h : Eval raw n s (.someLE t p)) :
    Eval raw (push (select t p n s) n) s p := by
  unfold select
  cases he : (List.range (tn n s t+1)).find? (fun i => test (push i n) s p) with
  | none =>
    obtain ⟨x,hx,hp⟩ := h
    have hm : x ∈ List.range (tn n s t+1) := by
      apply List.mem_range.mpr
      rw [tn_correct]
      exact Nat.lt_succ_of_le hx
    exact False.elim ((List.find?_eq_none.mp he x hm) ((test_correct p _ _).mpr hp))
  | some a =>
    change Eval raw (push a n) s p
    have htest := List.find?_some he
    exact (test_correct p _ _).mp htest

def comp (p : Formula) (n : Nat → Nat) (s : Nat → List Bool) (b : Nat) : List Bool :=
  (List.range b).map (fun i => test (push i n) s p)

theorem comp_length (p : Formula) (n : Nat → Nat) (s : Nat → List Bool) (b : Nat) :
    (comp p n s b).length = b := by simp [comp]

theorem comp_bit (p : Formula) (n : Nat → Nat) (s : Nat → List Bool) (b i : Nat)
    (hi : i < b) : raw.bit i (comp p n s b) ↔ Eval raw (push i n) s p := by
  change (((comp p n s b)[i]?).getD false = true) ↔ _
  simp [comp,hi,test_correct]

theorem find_range_min (f : Nat → Bool) (b w : Nat) :
    (List.range b).find? f = some w ↔
      w < b ∧ f w = true ∧ ∀ j < w, f j ≠ true := by
  induction b generalizing w with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ,List.find?_append]
    cases h : (List.range b).find? f with
    | none =>
      have hn := List.find?_eq_none.mp h
      have hn' : ∀ j < b, f j ≠ true := fun j hj => hn j (List.mem_range.mpr hj)
      constructor
      · intro he
        cases hf : f b
        · simp [hf] at he
        · have hw : b=w := by simpa [hf] using he
          subst w
          exact ⟨Nat.lt_succ_self b,hf,hn'⟩
      · rintro ⟨hw,hf,hm⟩
        have hbw : b=w := by
          by_cases hne : b=w
          · exact hne
          · have hh : w < b := by omega
            exact False.elim (hn' w hh hf)
        subst w
        simp [hf]
    | some x =>
      have hx := (ih x).mp h
      constructor
      · intro he
        have hxe : x=w := by simpa using he
        subst w
        exact ⟨by omega,hx.2.1,hx.2.2⟩
      · rintro ⟨hw,hf,hm⟩
        have hxe : x=w := by
          by_cases hn : x=w
          · exact hn
          · by_cases hlt : x<w
            · exact False.elim (hm x hlt hx.2.1)
            · exact False.elim (hx.2.2 w (by omega) hf)
        simp [hxe]

theorem select_min_or_default (t : NTerm) (p : Formula) (n : Nat → Nat)
    (s : Nat → List Bool) (w : Nat) :
    select t p n s = w ↔
      (w ≤ tn n s t ∧ Eval raw (push w n) s p ∧
        ∀ j < w, ¬ Eval raw (push j n) s p) ∨
      (w=0 ∧ ¬ Eval raw n s (.someLE t p)) := by
  unfold select
  cases h : (List.range (tn n s t+1)).find? (fun i => test (push i n) s p) with
  | none =>
    have hn : ¬ Eval raw n s (.someLE t p) := by
      rintro ⟨i,hi,hp⟩
      have hm : i ∈ List.range (tn n s t+1) := by
        apply List.mem_range.mpr
        rw [tn_correct]
        exact Nat.lt_succ_of_le hi
      exact List.find?_eq_none.mp h i hm ((test_correct p _ _).mpr hp)
    constructor
    · intro he
      exact Or.inr ⟨he.symm,hn⟩
    · rintro (⟨hw,hp,_⟩|⟨hw,_⟩)
      · exact False.elim (hn ⟨w,by simpa [tn_correct] using hw,hp⟩)
      · exact hw.symm
  | some a =>
    have ha := (find_range_min _ _ _).mp h
    have ha' : a ≤ tn n s t ∧ Eval raw (push a n) s p ∧
      ∀ j<a, ¬ Eval raw (push j n) s p :=
      ⟨Nat.le_of_lt_succ ha.1,(test_correct p _ _).mp ha.2.1,
        fun j hj hn => ha.2.2 j hj ((test_correct p _ _).mpr hn)⟩
    constructor
    · intro he
      change a = w at he
      subst w
      exact Or.inl ha'
    · rintro (⟨hw,hp,hm⟩|⟨hw,hn⟩)
      · change a=w
        by_cases hne : a=w
        · exact hne
        · by_cases hlt : a<w
          · exact False.elim (hm a hlt ha'.2.1)
          · exact False.elim (ha'.2.2 w (by omega) hp)
      · exact False.elim (hn ⟨a,by simpa [tn_correct] using ha'.1,ha'.2.1⟩)

#print axioms tn_correct
#print axioms test_correct
#print axioms select_fits
#print axioms select_correct
#print axioms comp_length
#print axioms comp_bit
#print axioms find_range_min
#print axioms select_min_or_default
end ATG.BoundedSelectorEval
