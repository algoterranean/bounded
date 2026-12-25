import PaperIIIModEntail

namespace ATGPaperIIIV0Arith
open ATG.TwoSorted ATG.TwoSorted.FullFormula

def suc (M : Model) (a : M.Num) : M.Num := M.add a M.one
def strict (M : Model) (a b : M.Num) : Prop := M.le a b ∧ a≠b

structure BasicFacts (M : Model) : Prop where
  B1 : ∀ a,suc M a≠M.zero
  B2 : ∀ a b,suc M a=suc M b→a=b
  B3 : ∀ a,M.add a M.zero=a
  B4 : ∀ a b,M.add a (suc M b)=suc M (M.add a b)
  B5 : ∀ a,M.mul a M.zero=M.zero
  B6 : ∀ a b,M.mul a (suc M b)=M.add (M.mul a b) a
  B7 : ∀ a b,M.le a b→M.le b a→a=b
  B8 : ∀ a b,M.le a (M.add a b)
  B9 : ∀ a,M.le M.zero a
  B10 : ∀ a b,M.le a b∨M.le b a
  B11 : ∀ a b,M.le a b↔strict M a (suc M b)
  B12 : ∀ a,a≠M.zero→∃ b,M.le b a∧suc M b=a
  L1 : ∀ a z,M.bit a z→strict M a (M.length z)
  L2 : ∀ a z,suc M a=M.length z→M.bit a z

def pairEnv {α : Type u} (a b : α) : Nat→α := fun i=>if i=0 then a else b

theorem basic_facts (M : Model) (H : Satisfies M V0.Axiom) (s : SEnv M) : BasicFacts M := by
  have h (p : Formula) (hp : p∈V0.basic) (n : NEnv M) (s : SEnv M) :=
    H (.bounded p) (V0.Axiom.basicOf hp) n s
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a
    simpa [V0.B1,V0.succ,V0.x,Eval,evalTerm,pairEnv,suc] using h V0.B1 (by simp [V0.basic]) (pairEnv a a) s
  · intro a b
    simpa [V0.B2,V0.succ,V0.x,V0.y,Eval,evalTerm,pairEnv,suc] using h V0.B2 (by simp [V0.basic]) (pairEnv a b) s
  · intro a
    simpa [V0.B3,V0.x,Eval,evalTerm,pairEnv] using h V0.B3 (by simp [V0.basic]) (pairEnv a a) s
  · intro a b
    simpa [V0.B4,V0.succ,V0.x,V0.y,Eval,evalTerm,pairEnv,suc] using h V0.B4 (by simp [V0.basic]) (pairEnv a b) s
  · intro a
    simpa [V0.B5,V0.x,Eval,evalTerm,pairEnv] using h V0.B5 (by simp [V0.basic]) (pairEnv a a) s
  · intro a b
    simpa [V0.B6,V0.succ,V0.x,V0.y,Eval,evalTerm,pairEnv,suc] using h V0.B6 (by simp [V0.basic]) (pairEnv a b) s
  · intro a b ha hb
    exact h V0.B7 (by simp [V0.basic]) (pairEnv a b) s ⟨ha,hb⟩
  · intro a b
    simpa [V0.B8,V0.x,V0.y,Eval,evalTerm,pairEnv] using h V0.B8 (by simp [V0.basic]) (pairEnv a b) s
  · intro a
    simpa [V0.B9,V0.x,Eval,evalTerm,pairEnv] using h V0.B9 (by simp [V0.basic]) (pairEnv a a) s
  · intro a b
    simpa [V0.B10,V0.x,V0.y,Eval,evalTerm,pairEnv] using h V0.B10 (by simp [V0.basic]) (pairEnv a b) s
  · intro a b
    have h' := h V0.B11 (by simp [V0.basic]) (pairEnv a b) s
    exact ⟨h'.1,h'.2⟩
  · intro a
    simpa [V0.B12,V0.succ,V0.x,Eval,evalTerm,pairEnv,push,suc] using h V0.B12 (by simp [V0.basic]) (pairEnv a a) s
  · intro a z
    exact h V0.L1 (by simp [V0.basic]) (pairEnv a a) (fun _=>z)
  · intro a z
    exact h V0.L2 (by simp [V0.basic]) (pairEnv a a) (fun _=>z)

variable {M : Model} (F : BasicFacts M)
include F

theorem le_refl (a : M.Num) : M.le a a := by
  have h := F.B8 a M.zero; rwa [F.B3] at h

theorem le_suc (a b : M.Num) (h : M.le a b) : M.le a (suc M b) := ((F.B11 a b).mp h).1

theorem not_suc_le_self (a : M.Num) : ¬ M.le (suc M a) a := by
  intro h
  exact ((F.B11 _ _).mp h).2 rfl

theorem neq_suc_self (a : M.Num) : a≠suc M a := by
  intro h
  exact not_suc_le_self F a (by rw [← h]; exact le_refl F a)

theorem suc_le_of_strict (a b : M.Num) (h : strict M a b) : M.le (suc M a) b := by
  by_cases he : M.le (suc M a) b
  · exact he
  · have hb : M.le b (suc M a) := (F.B10 b (suc M a)).resolve_right he
    have hne : b≠suc M a := fun hh=>he (by rw [hh]; exact le_refl F _)
    have hb' := (F.B11 b a).mpr ⟨hb,hne⟩
    exact False.elim (h.2 (F.B7 a b h.1 hb'))

theorem suc_le_suc (a b : M.Num) (h : M.le a b) : M.le (suc M a) (suc M b) := by
  by_cases he : a=b
  · subst b; exact le_refl F _
  · exact le_suc F _ _ (suc_le_of_strict F a b ⟨h,he⟩)

theorem le_of_suc_le_suc (a b : M.Num) (h : M.le (suc M a) (suc M b)) : M.le a b := by
  by_cases he : M.le a b
  · exact he
  · have hb : M.le b a := (F.B10 a b).resolve_left he
    have hne : b≠a := fun hh=>he (by rw [hh]; exact le_refl F _)
    have hh := suc_le_suc F b a hb
    have hs := F.B7 (suc M a) (suc M b) h hh
    exact False.elim (hne (F.B2 a b hs).symm)

theorem le_suc_split (a b : M.Num) : M.le a (suc M b) ↔ M.le a b ∨ a=suc M b := by
  constructor
  · intro h
    by_cases he : a=suc M b
    · exact Or.inr he
    · exact Or.inl ((F.B11 _ _).mpr ⟨h,he⟩)
  · rintro (h|rfl)
    · exact le_suc F _ _ h
    · exact le_refl F _

/-- Bounded induction from actual comprehension and the last-bit axioms,
    with no order transitivity assumption or imported induction axiom. -/
theorem bounded_induction (H : Satisfies M V0.Axiom) (p : Formula)
    (n : NEnv M) (s : SEnv M) (a : M.Num)
    (h0 : Eval M (push M.zero n) s p)
    (hs : ∀ t, strict M t a → Eval M (push t n) s p → Eval M (push (suc M t) n) s p) :
    Eval M (push a n) s p := by
  by_cases hA : Eval M (push a n) s p
  · exact hA
  · obtain ⟨Z,hL,hbit⟩ := ATGPaperIIIModEntail.comprehension_of_satisfies M H p n s (suc M a)
    have hb0 := (hbit M.zero ⟨F.B9 _,(F.B1 a).symm⟩).mpr h0
    have hlen0 := (F.L1 M.zero Z hb0).2.symm
    obtain ⟨t,_,ht⟩ := F.B12 (M.length Z) hlen0
    have htA : M.le t a := le_of_suc_le_suc F t a (ht.symm ▸ hL)
    have hbt := F.L2 t Z ht
    have hp := (hbit t ((F.B11 t a).mp htA)).mp hbt
    have hne : t≠a := fun he=>hA (he ▸ hp)
    have hsucc := suc_le_of_strict F t a ⟨htA,hne⟩
    have hps := hs t ⟨htA,hne⟩ hp
    have hbs := (hbit (suc M t) ((F.B11 _ _).mp hsucc)).mpr hps
    exact False.elim ((F.L1 _ _ hbs).2 ht)

theorem induction_at (H : Satisfies M V0.Axiom) (p : Formula)
    (n : NEnv M) (s : SEnv M)
    (h0 : Eval M (push M.zero n) s p)
    (hs : ∀ t,Eval M (push t n) s p → Eval M (push (suc M t) n) s p)
    (a : M.Num) : Eval M (push a n) s p :=
  bounded_induction F H p n s a h0 (fun t _=>hs t)

section AddLaws
variable (H : Satisfies M V0.Axiom) (s : SEnv M)
include H s

theorem zero_add (a : M.Num) : M.add M.zero a=a := by
  let p : Formula := .eq (.add .zero (.var 0)) (.var 0)
  apply induction_at F H p (fun _=>M.zero) s
  · exact F.B3 _
  · intro t ht
    change M.add M.zero t=t at ht
    change M.add M.zero (suc M t)=suc M t
    rw [F.B4,ht]

theorem suc_add (a b : M.Num) : M.add (suc M a) b=suc M (M.add a b) := by
  let p : Formula := .eq (.add (.add (.var 1) .one) (.var 0)) (.add (.add (.var 1) (.var 0)) .one)
  apply induction_at F H p (fun _=>a) s
  · change M.add (suc M a) M.zero=suc M (M.add a M.zero)
    rw [F.B3,F.B3]
  · intro t ht
    change M.add (suc M a) t=suc M (M.add a t) at ht
    change M.add (suc M a) (suc M t)=suc M (M.add a (suc M t))
    rw [F.B4,F.B4,ht]

theorem add_comm (a b : M.Num) : M.add a b=M.add b a := by
  let p : Formula := .eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1))
  apply induction_at F H p (fun _=>a) s
  · change M.add a M.zero=M.add M.zero a
    rw [F.B3,zero_add F H s]
  · intro t ht
    change M.add a t=M.add t a at ht
    change M.add a (suc M t)=M.add (suc M t) a
    rw [F.B4,suc_add F H s,ht]

theorem add_assoc (a b c : M.Num) : M.add (M.add a b) c=M.add a (M.add b c) := by
  let p : Formula := .eq (.add (.add (.var 1) (.var 2)) (.var 0))
    (.add (.var 1) (.add (.var 2) (.var 0)))
  apply induction_at F H p (pairEnv a b) s
  · change M.add (M.add a b) M.zero=M.add a (M.add b M.zero)
    rw [F.B3,F.B3]
  · intro t ht
    change M.add (M.add a b) t=M.add a (M.add b t) at ht
    change M.add (M.add a b) (suc M t)=M.add a (M.add b (suc M t))
    rw [F.B4,F.B4,F.B4,ht]

theorem add_cancel_right (a b c : M.Num) (he : M.add a c=M.add b c) : a=b := by
  let p : Formula := .implies (.eq (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0))) (.eq (.var 1) (.var 2))
  have h := induction_at F H p (pairEnv a b) s
    (by change (M.add a M.zero=M.add b M.zero) → a=b; rw [F.B3,F.B3]; exact id)
    (by intro t ht he'; change (M.add a t=M.add b t)→a=b at ht
        change M.add a (suc M t)=M.add b (suc M t) at he'
        rw [F.B4,F.B4] at he'
        exact ht (F.B2 _ _ he')) c
  exact h he

theorem add_cancel_left (a b c : M.Num) (he : M.add a b=M.add a c) : b=c := by
  rw [add_comm F H s a b,add_comm F H s a c] at he
  exact add_cancel_right F H s _ _ _ he

theorem le_difference (a b : M.Num) :
    M.le a b ↔ ∃ c,M.add a c=b := by
  constructor
  · intro hab
    let p : Formula := .implies (.le (.var 1) (.var 0))
      (.someLE (.var 0) (.eq (.add (.var 2) (.var 0)) (.var 1)))
    have h := induction_at F H p (fun _=>a) s
      (by intro ha
          have he := F.B7 a M.zero ha (F.B9 a)
          refine ⟨M.zero,F.B9 _,?_⟩
          change M.add a M.zero=M.zero
          rw [F.B3,he])
      (by intro t ht hle
          change M.le a t → ∃ c,M.le c t ∧ M.add a c=t at ht
          change M.le a (suc M t) at hle
          change ∃ c,M.le c (suc M t) ∧ M.add a c=suc M t
          rcases (le_suc_split F a t).mp hle with h|hh
          · obtain ⟨c,hc,he⟩ := ht h
            exact ⟨suc M c,suc_le_suc F _ _ hc,by rw [F.B4,he]⟩
          · exact ⟨M.zero,F.B9 _,by rw [F.B3,hh]⟩) b hab
    obtain ⟨c,_,he⟩ := h
    exact ⟨c,he⟩
  · rintro ⟨c,rfl⟩
    exact F.B8 _ _

theorem le_trans (a b c : M.Num) (hab : M.le a b) (hbc : M.le b c) : M.le a c := by
  obtain ⟨d,hd⟩ := (le_difference F H s _ _).mp hab
  obtain ⟨e,he⟩ := (le_difference F H s _ _).mp hbc
  exact (le_difference F H s _ _).mpr ⟨M.add d e,by rw [← add_assoc F H s,hd,he]⟩

theorem add_le_add_right (a b c : M.Num) (hab : M.le a b) :
    M.le (M.add a c) (M.add b c) := by
  obtain ⟨d,hd⟩ := (le_difference F H s _ _).mp hab
  apply (le_difference F H s _ _).mpr
  refine ⟨d,?_⟩
  rw [add_assoc F H s,add_comm F H s c d,← add_assoc F H s,hd]

theorem add_le_add_left (a b c : M.Num) (hab : M.le a b) :
    M.le (M.add c a) (M.add c b) := by
  rw [add_comm F H s c a,add_comm F H s c b]
  exact add_le_add_right F H s _ _ _ hab

theorem add_strict_left (a b c : M.Num) (hab : strict M a b) :
    strict M (M.add c a) (M.add c b) :=
  ⟨add_le_add_left F H s _ _ _ hab.1,fun he=>hab.2 (add_cancel_left F H s _ _ _ he)⟩

theorem strict_le_trans (a b c : M.Num) (hab : strict M a b) (hbc : M.le b c) : strict M a c := by
  refine ⟨le_trans F H s _ _ _ hab.1 hbc,?_⟩
  intro he; subst c
  exact hab.2 (F.B7 _ _ hab.1 hbc)

theorem le_strict_trans (a b c : M.Num) (hab : M.le a b) (hbc : strict M b c) : strict M a c := by
  refine ⟨le_trans F H s _ _ _ hab hbc.1,?_⟩
  intro he; subst c
  exact hbc.2 (F.B7 _ _ hbc.1 hab)

end AddLaws

def nv (M : Model) := ATGPaperIIIModEntail.numValue M

omit F in
theorem nv_suc (n : Nat) : nv M (n+1)=suc M (nv M n) := rfl

theorem nv_le (a b : Nat) (h : a≤b) : M.le (nv M a) (nv M b) := by
  induction b with
  | zero =>
    have h' : a=0 := by omega
    subst a
    exact le_refl F _
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; exact le_refl F _
    · exact le_suc F _ _ (ih (by omega))

theorem nv_ne (a b : Nat) (h : a≠b) : nv M a≠nv M b := by
  intro he
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact h rfl
    | succ b => exact F.B1 (nv M b) he.symm
  | succ a ih =>
    cases b with
    | zero => exact F.B1 (nv M a) he
    | succ b => exact ih b (by omega) (F.B2 _ _ he)

theorem nv_strict (a b : Nat) (h : a<b) : strict M (nv M a) (nv M b) :=
  ⟨nv_le F a b (by omega),nv_ne F a b (by omega)⟩

theorem numeral_exhaust (a : M.Num) (k : Nat) (h : M.le a (nv M k)) :
    ∃ i≤k,a=nv M i := by
  induction k with
  | zero => exact ⟨0,by omega,F.B7 _ _ h (F.B9 _)⟩
  | succ k ih =>
    rcases (le_suc_split F a (nv M k)).mp h with ha|he
    · obtain ⟨i,hi,hei⟩ := ih ha
      exact ⟨i,by omega,hei⟩
    · exact ⟨k+1,by omega,he⟩

theorem numeral_strict_exhaust (a : M.Num) (k : Nat) (h : strict M a (nv M k)) :
    ∃ i<k,a=nv M i := by
  obtain ⟨i,hi,he⟩ := numeral_exhaust F a k h.1
  have hn : i≠k := fun hh=>h.2 (hh ▸ he)
  exact ⟨i,by omega,he⟩

section Scale
variable (H : Satisfies M V0.Axiom) (s : SEnv M)
include H s

omit H s in
theorem nv_add (a b : Nat) : M.add (nv M a) (nv M b)=nv M (a+b) := by
  induction b with
  | zero => exact F.B3 _
  | succ b ih =>
    change M.add (nv M a) (suc M (nv M b))=suc M (nv M (a+b))
    rw [F.B4,ih]

omit H s in
theorem nv_mul (a b : Nat) : M.mul (nv M a) (nv M b)=nv M (a*b) := by
  induction b with
  | zero => exact F.B5 _
  | succ b ih =>
    change M.mul (nv M a) (suc M (nv M b))=nv M (a*(b+1))
    rw [F.B6,ih,nv_add F,Nat.mul_succ]

theorem scale_add (a b : M.Num) (k : Nat) :
    M.mul (M.add a b) (nv M k)=M.add (M.mul a (nv M k)) (M.mul b (nv M k)) := by
  induction k with
  | zero => simp only [nv,ATGPaperIIIModEntail.numValue,F.B5,F.B3]
  | succ k ih =>
    change M.mul (M.add a b) (suc M (nv M k))=M.add (M.mul a (suc M (nv M k))) (M.mul b (suc M (nv M k)))
    rw [F.B6,F.B6,F.B6,ih]
    rw [add_assoc F H s,← add_assoc F H s (M.mul b (nv M k)) a b,add_comm F H s (M.mul b (nv M k)) a,
        add_assoc F H s a (M.mul b (nv M k)) b,← add_assoc F H s (M.mul a (nv M k)) a (M.add (M.mul b (nv M k)) b)]

omit H s in
theorem one_scale (k : Nat) : M.mul M.one (nv M k)=nv M k := by
  induction k with
  | zero=>exact F.B5 _
  | succ k ih => change M.mul M.one (suc M (nv M k))=suc M (nv M k); rw [F.B6,ih]; rfl

theorem suc_scale (a : M.Num) (k : Nat) :
    M.mul (suc M a) (nv M k)=M.add (M.mul a (nv M k)) (nv M k) := by
  unfold suc
  rw [scale_add F H s,one_scale F]

theorem scale_mono (a b : M.Num) (k : Nat) (h : M.le a b) :
    M.le (M.mul a (nv M k)) (M.mul b (nv M k)) := by
  obtain ⟨d,hd⟩ := (le_difference F H s _ _).mp h
  rw [← hd,scale_add F H s]
  exact F.B8 _ _

theorem rect_inside (i r z : M.Num) (k : Nat) (hi : M.le i r) (hz : strict M z (nv M k)) :
    strict M (M.add (M.mul i (nv M k)) z) (M.mul (suc M r) (nv M k)) := by
  have h := add_strict_left F H s z (nv M k) (M.mul i (nv M k)) hz
  rw [← suc_scale F H s] at h
  exact strict_le_trans F H s _ _ _ h (scale_mono F H s _ _ k (suc_le_suc F _ _ hi))

theorem rect_unique (i j a b : M.Num) (k : Nat)
    (ha : strict M a (nv M k)) (hb : strict M b (nv M k))
    (he : M.add (M.mul i (nv M k)) a=M.add (M.mul j (nv M k)) b) : i=j ∧ a=b := by
  have hi : i=j := by
    by_cases hij : i=j
    · exact hij
    · rcases F.B10 i j with h|h
      · have hl := suc_le_of_strict F _ _ ⟨h,hij⟩
        have h1 := rect_inside F H s i i a k (le_refl F _) ha
        have h2 := scale_mono F H s _ _ k hl
        have h3 := F.B8 (M.mul j (nv M k)) b
        have hn := strict_le_trans F H s _ _ _ h1 (le_trans F H s _ _ _ h2 h3)
        exact False.elim (hn.2 he)
      · have hl := suc_le_of_strict F _ _ ⟨h,Ne.symm hij⟩
        have h1 := rect_inside F H s j j b k (le_refl F _) hb
        have h2 := scale_mono F H s _ _ k hl
        have h3 := F.B8 (M.mul i (nv M k)) a
        have hn := strict_le_trans F H s _ _ _ h1 (le_trans F H s _ _ _ h2 h3)
        exact False.elim (hn.2 he.symm)
  subst j
  exact ⟨rfl,add_cancel_left F H s _ _ _ he⟩
end Scale

end ATGPaperIIIV0Arith
#print axioms ATGPaperIIIV0Arith.basic_facts
#print axioms ATGPaperIIIV0Arith.le_refl
#print axioms ATGPaperIIIV0Arith.le_suc
#print axioms ATGPaperIIIV0Arith.not_suc_le_self
#print axioms ATGPaperIIIV0Arith.neq_suc_self
#print axioms ATGPaperIIIV0Arith.suc_le_of_strict
#print axioms ATGPaperIIIV0Arith.suc_le_suc
#print axioms ATGPaperIIIV0Arith.le_of_suc_le_suc
#print axioms ATGPaperIIIV0Arith.le_suc_split
#print axioms ATGPaperIIIV0Arith.bounded_induction
#print axioms ATGPaperIIIV0Arith.induction_at
#print axioms ATGPaperIIIV0Arith.zero_add
#print axioms ATGPaperIIIV0Arith.suc_add
#print axioms ATGPaperIIIV0Arith.add_comm
#print axioms ATGPaperIIIV0Arith.add_assoc
#print axioms ATGPaperIIIV0Arith.add_cancel_right
#print axioms ATGPaperIIIV0Arith.add_cancel_left
#print axioms ATGPaperIIIV0Arith.le_difference
#print axioms ATGPaperIIIV0Arith.le_trans
#print axioms ATGPaperIIIV0Arith.add_le_add_right
#print axioms ATGPaperIIIV0Arith.add_le_add_left
#print axioms ATGPaperIIIV0Arith.add_strict_left
#print axioms ATGPaperIIIV0Arith.strict_le_trans
#print axioms ATGPaperIIIV0Arith.le_strict_trans
#print axioms ATGPaperIIIV0Arith.nv_suc
#print axioms ATGPaperIIIV0Arith.nv_le
#print axioms ATGPaperIIIV0Arith.nv_ne
#print axioms ATGPaperIIIV0Arith.nv_strict
#print axioms ATGPaperIIIV0Arith.numeral_exhaust
#print axioms ATGPaperIIIV0Arith.numeral_strict_exhaust
#print axioms ATGPaperIIIV0Arith.nv_add
#print axioms ATGPaperIIIV0Arith.nv_mul
#print axioms ATGPaperIIIV0Arith.scale_add
#print axioms ATGPaperIIIV0Arith.one_scale
#print axioms ATGPaperIIIV0Arith.suc_scale
#print axioms ATGPaperIIIV0Arith.scale_mono
#print axioms ATGPaperIIIV0Arith.rect_inside
#print axioms ATGPaperIIIV0Arith.rect_unique
