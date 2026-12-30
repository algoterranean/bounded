import Std
namespace ATG.PA2532
abbrev Word := List Bool

/-- Explicit polynomial-in-n bounded syntactic proof scan.
The initial exemption preserves fixed yes/no words for reductions. -/
def active (proof : Nat→Bool) (K n : Nat) : Bool :=
  if n≤K then true else !((List.range (n+1)).any proof)

theorem active_if_no_proof {proof : Nat→Bool} (h : ∀ p,proof p=false)
    (K n : Nat) : active proof K n=true := by
  unfold active
  split
  · rfl
  · have hfalse : (List.range (n+1)).any proof=false :=
      List.any_eq_false.mpr (fun p _ hp => by simp [h p] at hp)
    simp [hfalse]

theorem active_off_after_proof {proof : Nat→Bool} {p K n : Nat}
    (hp : proof p=true) (hpn : p≤n) (hk : K<n) :
    active proof K n=false := by
  unfold active
  rw [if_neg (by omega)]
  have hyes : (List.range (n+1)).any proof=true :=
    List.any_eq_true.mpr ⟨p,List.mem_range.mpr (by omega),hp⟩
  simp [hyes]

def guarded (proof : Nat→Bool) (K : Nat) (sat : Word→Bool) (w : Word) :=
  active proof K w.length && sat w

theorem guarded_same {proof : Nat→Bool} (h : ∀ p,proof p=false)
    (K : Nat) (sat : Word→Bool) (w : Word) :
    guarded proof K sat w=sat w := by
  simp [guarded, active_if_no_proof h K w.length]

theorem guarded_cutoff {proof : Nat→Bool} {p K N : Nat}
    (hp : proof p=true) (hpn : p≤N) (hk : K≤N)
    (sat : Word→Bool) (w : Word) (hw : N<w.length) :
    guarded proof K sat w=false := by
  simp [guarded,active_off_after_proof hp (by omega : p≤w.length) (by omega : K<w.length)]

def wordsOf : Nat→List Word
  | 0 => [[]]
  | n+1 => (wordsOf n).flatMap (fun w=>[false::w,true::w])

theorem wordsOf_exact (n : Nat) (w : Word) :
    w∈wordsOf n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [wordsOf]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      have hvlen := (ih v).mp hv
      rcases hw with he|he <;> simp [he,hvlen]
    · cases w with
      | nil => simp
      | cons b w =>
        intro h
        have hw : w.length=n := by simp at h; exact h
        have hm := (ih w).mpr hw
        apply List.mem_flatMap.mpr
        refine ⟨w,hm,?_⟩
        cases b <;> simp

def wordsThrough (N : Nat) : List Word :=
  (List.range (N+1)).flatMap wordsOf

theorem wordsThrough_exact (N : Nat) (w : Word) :
    w∈wordsThrough N ↔ w.length≤N := by
  constructor
  · intro h
    obtain ⟨n,hn,hw⟩ := List.mem_flatMap.mp h
    have hnl := List.mem_range.mp hn
    have he := (wordsOf_exact n w).mp hw
    omega
  · intro h
    exact List.mem_flatMap.mpr ⟨w.length,List.mem_range.mpr (by omega),
      (wordsOf_exact _ _).mpr rfl⟩

def acceptTable (N : Nat) (f : Word→Bool) : List Word :=
  (wordsThrough N).filter f

theorem table_membership {N : Nat} {f : Word→Bool} {w : Word} :
    (acceptTable N f).contains w=true ↔ w.length≤N ∧ f w=true := by
  rw [List.contains_iff_mem]
  unfold acceptTable
  rw [List.mem_filter,wordsThrough_exact]

/-- Concrete finite state set: all words of length≤N and dead. The
transition merely walks the finite stored table, no SAT runtime call. -/
def step (N : Nat) (st : Option Word) (b : Bool) : Option Word :=
  match st with
  | none => none
  | some p => if p.length<N then some (p++[b]) else none

theorem fold_dead (N : Nat) (w : Word) :
    w.foldl (step N) none=none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem fold_prefix {N : Nat} (p w : Word) (hp : p.length≤N) :
    w.foldl (step N) (some p)=
      if p.length+w.length≤N then some (p++w) else none := by
  induction w generalizing p with
  | nil =>
    simp [hp]
  | cons b w ih =>
    by_cases h : p.length<N
    · simp only [List.foldl_cons,step,h,if_true]
      have hp' : (p++[b]).length≤N := by simp; omega
      rw [ih (p++[b]) hp']
      have he : (p++[b]).length+w.length=p.length+(b::w).length := by simp; omega
      rw [he]
      simp only [List.append_assoc,List.singleton_append]
    · have hn : ¬p.length+(b::w).length≤N := by simp; omega
      simp only [List.foldl_cons,step,h,if_false,hn]
      exact fold_dead N w

def tableRun (N : Nat) (f : Word→Bool) (w : Word) : Bool :=
  match w.foldl (step N) (some []) with
  | none => false
  | some p => (acceptTable N f).contains p

theorem tableRun_exact {N : Nat} {f : Word→Bool}
    (bounded : ∀ w, N<w.length→f w=false) (w : Word) :
    tableRun N f w=f w := by
  unfold tableRun
  rw [fold_prefix [] w (by simp)]
  simp only [List.length_nil,Nat.zero_add,List.nil_append]
  by_cases hw : w.length≤N
  · rw [if_pos hw]
    have ht := @table_membership N f w
    cases hf : f w
    · cases hg : (acceptTable N f).contains w
      · exact hg
      · have hh:=ht.mp hg; simp [hf] at hh
    · exact ht.mpr ⟨hw,hf⟩
  · rw [if_neg hw,bounded w (by omega)]

theorem guarded_table_exact {proof : Nat→Bool} {p K N : Nat}
    (hp : proof p=true) (hpn : p≤N) (hk : K≤N)
    (sat : Word→Bool) (w : Word) :
    tableRun N (guarded proof K sat) w=guarded proof K sat w :=
  tableRun_exact (guarded_cutoff hp hpn hk sat) w

/-- The exact propositional decomposition after proving the two
machine directions and the internal finite-table compiler. -/
theorem guard_disjunction (D Cons GuardD : Prop)
    (forward : D→GuardD) (trueGuardBack : Cons→GuardD→D)
    (falseGuardFinite : ¬Cons→GuardD) :
    GuardD ↔ D∨¬Cons := by
  constructor
  · intro h
    by_cases hc : Cons
    · exact Or.inl (trueGuardBack hc h)
    · exact Or.inr hc
  · rintro (h|hc)
    · exact forward h
    · exact falseGuardFinite hc

/-- Generic syntactic derivability consequence, with an explicit
separation between external proof predicate and internal box sentence. -/
theorem target_guard_no_refutation {S : Type}
    (Pr : S→Prop) (neg box : S→S) (orr : S→S→S) (D : S)
    (consistent : ∀ A, Pr A→Pr (neg A)→False)
    (extractLeft : Pr (neg (orr D (box (neg D))))→Pr (neg D))
    (extractRight : Pr (neg (orr D (box (neg D))))→Pr (neg (box (neg D))))
    (derivability : Pr (neg D)→Pr (box (neg D))) :
    ¬ Pr (neg (orr D (box (neg D)))) := by
  intro h
  exact consistent (box (neg D)) (derivability (extractLeft h)) (extractRight h)

#print axioms active_if_no_proof
#print axioms active_off_after_proof
#print axioms guarded_same
#print axioms guarded_cutoff
#print axioms wordsOf_exact
#print axioms wordsThrough_exact
#print axioms table_membership
#print axioms fold_dead
#print axioms fold_prefix
#print axioms tableRun_exact
#print axioms guarded_table_exact
#print axioms guard_disjunction
#print axioms target_guard_no_refutation
end ATG.PA2532
