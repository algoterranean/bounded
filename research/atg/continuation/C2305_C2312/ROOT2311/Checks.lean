import Std
namespace Root2311

theorem projection_lower {F K W V : Type} (Kof : F → K)
    (VF : F → W → Prop) (VK : K → V → Prop) (lift : F → V → W)
    (sound : ∀ f v, VK (Kof f) v → VF f (lift f v))
    (f : F) (v : V) (missing : ¬ VF f (lift f v)) :
    ¬ VK (Kof f) v := fun hv => missing (sound f v hv)

theorem count_zero (m l c : Nat) (h : (m-l)*(m-l)+(l-m)*(l-m)+c=0) :
    m=l ∧ c=0 := by
  have hml : m-l=0 := by
    by_cases hz : m-l=0
    · exact hz
    · have hp : 0 < m-l := by omega
      have hpp := Nat.mul_pos hp hp
      omega
  have hlm : l-m=0 := by
    by_cases hz : l-m=0
    · exact hz
    · have hp : 0 < l-m := by omega
      have hpp := Nat.mul_pos hp hp
      omega
  omega

def annihilate : List Int → Int → Int
  | [], _ => 1
  | a::as, x => (a-x)*annihilate as x

theorem root_zero (roots : List Int) (x : Int) (hx : x ∈ roots) :
    annihilate roots x = 0 := by
  induction roots with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.mem_cons] at hx
    rcases hx with h|h
    · subst a
      simp [annihilate]
    · simp [annihilate, ih h]

theorem annihilator_positive (roots : List Int) (h : ∀ a∈roots, 0<a) :
    0 < annihilate roots 0 := by
  induction roots with
  | nil => simp [annihilate]
  | cons a as ih =>
    have ha : 0<a := h a List.mem_cons_self
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [annihilate,Int.sub_zero]
    exact Int.mul_pos ha hb

theorem core_lower {C W : Type} (valid : C → W → Prop)
    (core : List C) (w : W) (hit : ∃ c, c∈core ∧ ¬valid c w) :
    ¬ (∀ c∈core, valid c w) := by
  intro h
  obtain ⟨c,hc,hn⟩ := hit
  exact hn (h c hc)

theorem core_diagonal {C W : Type} (valid : C → W → Prop)
    (all : List C) (core : List C) (w : W)
    (sub : ∀ c∈core,c∈all) (hw : ∀ c∈all,valid c w) :
    ∀ c∈core,valid c w := fun c hc => hw c (sub c hc)

def spike (c : Int) (n : Nat) : Int :=
  if n=0 then c else 0

def diff (f : Nat → Int) (n : Nat) : Int := f (n+1) - f n

theorem diff_spike (c : Int) : diff (spike c) = spike (-c) := by
  funext n
  cases n with
  | zero => simp [diff,spike]
  | succ n => simp [diff,spike]

def iterDiff : Nat → (Nat → Int) → Nat → Int
  | 0,f => f
  | k+1,f => diff (iterDiff k f)

theorem iterate_spike (k : Nat) (c : Int) :
    iterDiff k (spike c) = spike ((-1)^k*c) := by
  induction k with
  | zero => simp [iterDiff]
  | succ k ih =>
    simp only [iterDiff,ih,diff_spike,Int.pow_succ,Int.mul_neg,Int.mul_one,Int.neg_mul]

#print axioms projection_lower
#print axioms count_zero
#print axioms root_zero
#print axioms annihilator_positive
#print axioms core_lower
#print axioms core_diagonal
#print axioms diff_spike
#print axioms iterate_spike
end Root2311
