import PaperIVCRTOracleBit1089
namespace ATG.PaperIVUnaryPrime1090
open ATG.PaperIVSmallRemainder1088 ATG.PaperIVCRTBitFold1089 ATG.PaperIVPrimeSupply1079

/-- Repeated cancellation on actual unary buffers. The loop fuel is
unary and independent of the quotient. For positive divisor, one
iteration removes at least one cell. The cost counter charges both
scan and return; it is instrumentation, not a div/mod opcode. -/
def unaryMod (d : List Unit) : List Unit → List Unit → ResidueRun
  | [],r => ⟨r,1⟩
  | _::fs,r =>
    let c := 4*(d.length+r.length+1)+1
    match cancel d r with
    | none => ⟨r,c⟩
    | some z =>
      let next := unaryMod d fs z
      ⟨next.value,next.ticks+c⟩

theorem unaryMod_exact (d r fuel : List Unit) (hd : 0<d.length)
    (hf : r.length≤fuel.length) :
    (unaryMod d fuel r).value.length=r.length%d.length ∧
      (unaryMod d fuel r).ticks≤
        (fuel.length+1)*(4*(d.length+r.length+1)+1) := by
  induction fuel generalizing r with
  | nil =>
    have hlen : r.length=0 := by change r.length≤0 at hf; omega
    have he : r=[] := List.length_eq_zero_iff.mp hlen
    subst r; simp [unaryMod]
  | cons f fs ih =>
    unfold unaryMod
    cases hc : cancel d r with
    | none =>
      have hh := (cancel_none d r).1 hc
      refine ⟨(Nat.mod_eq_of_lt hh).symm,?_⟩
      simp only [hc,List.length_cons]
      have hmul := Nat.le_mul_of_pos_left (4*(d.length+r.length+1)+1) (show 0<fs.length+1+1 by omega)
      exact hmul
    | some z =>
      obtain ⟨hle,hz⟩ := cancel_some d r z hc
      have hzf : z.length≤fs.length := by simp only [List.length_cons] at hf; omega
      obtain ⟨hv,ht⟩ := ih z hzf
      refine ⟨?_,?_⟩
      · change (unaryMod d fs z).value.length=r.length%d.length
        rw [hv,hz,Nat.mod_eq_sub_mod hle]
      · simp only [hc,List.length_cons]
        have hh : (fs.length+1)*(4*(d.length+z.length+1)+1)≤
            (fs.length+1)*(4*(d.length+r.length+1)+1) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.add_mul,one_mul]
        omega

structure TrialRun where
  ok : Bool
  ticks : Nat

/-- Check every candidate divisor from d down to 2. Stop at 1 or 0.
The target input p is fixed, and all tested divisors are actual unary
buffers. Every call does repeated cancellation; there is no prime oracle. -/
def trial (p : List Unit) : List Unit → TrialRun
  | [] => ⟨true,1⟩
  | [_] => ⟨true,1⟩
  | a::b::ds =>
    let d := a::b::ds
    let modr := unaryMod d p p
    let next := trial p (b::ds)
    ⟨(!modr.value.isEmpty && next.ok),modr.ticks+next.ticks+2⟩

def trialBudget (B : Nat) : Nat := (B+1)*(4*(B+B+1)+1)+2

theorem trial_exact (p d : List Unit) (B : Nat) (hp : p.length≤B) (hd : d.length≤B) :
    ((trial p d).ok=true ↔
      ∀ j,2≤j → j≤d.length → ¬j ∣ p.length) ∧
      (trial p d).ticks≤d.length*trialBudget B+1 := by
  induction d with
  | nil => simp [trial]; omega
  | cons a ds ih =>
    cases ds with
    | nil =>
      simp [trial]; omega
    | cons b ds =>
      let d := a::b::ds
      have hdp : 0<d.length := by simp [d]
      have hbd : d.length≤B := hd
      have hsub : (b::ds).length≤B := by simp [d] at hd; simp; omega
      obtain ⟨hi,ht⟩ := ih hsub
      obtain ⟨hv,hm⟩ := unaryMod_exact d p p hdp le_rfl
      have hdiv : (!(unaryMod d p p).value.isEmpty)=true ↔ ¬d.length∣p.length := by
        rw [Bool.not_eq_true']
        have he : ∀ l : List Unit, l.isEmpty=false ↔ l.length≠0 := by
          intro l; cases l <;> simp
        rw [he,hv,Nat.dvd_iff_mod_eq_zero]
      change ((!((unaryMod d p p).value.isEmpty) && (trial p (b::ds)).ok)=true ↔ _) ∧ _
      rw [Bool.and_eq_true,hdiv,hi]
      refine ⟨?_,?_⟩
      · constructor
        · intro h j hj hle
          by_cases he:j=d.length
          · subst j; exact h.1
          · exact h.2 j hj (by simp [d] at he hle ⊢; omega)
        · intro h
          exact ⟨h _ (by simp [d]) le_rfl,fun j hj hle=>h j hj (by simp [d] at hle ⊢; omega)⟩
      · change (unaryMod d p p).ticks+(trial p (b::ds)).ticks+2≤(d.length)*trialBudget B+1
        have hm' : (unaryMod d p p).ticks≤(B+1)*(4*(B+B+1)+1) := by
          exact hm.trans (Nat.mul_le_mul (by omega) (by omega))
        have ht' : (trial p (b::ds)).ticks≤(b::ds).length*trialBudget B+1 := ht
        have he : d.length=(b::ds).length+1 := rfl
        rw [he,Nat.add_mul,one_mul]
        unfold trialBudget at *
        omega

def primeCheck (p : List Unit) : TrialRun :=
  match p with
  | [] => ⟨false,1⟩
  | [_] => ⟨false,1⟩
  | a::b::ps => trial p (b::ps)

theorem primeCheck_exact (p : List Unit) (B : Nat) (h : p.length≤B) :
    ((primeCheck p).ok=true ↔ p.length.Prime) ∧
      (primeCheck p).ticks≤B*trialBudget B+1 := by
  cases p with
  | nil => simp [primeCheck,Nat.not_prime_zero]
  | cons a ps =>
    cases ps with
    | nil => simp [primeCheck,Nat.not_prime_one]
    | cons b ps =>
      obtain ⟨he,ht⟩ := trial_exact (a::b::ps) (b::ps) B h (by simp at h ⊢; omega)
      refine ⟨?_,?_⟩
      · rw [primeCheck,Nat.prime_def_lt',he]
        constructor
        · intro h
          exact ⟨by simp,fun j hj hj' => h j hj (by simp at hj' ⊢; omega)⟩
        · rintro ⟨_,h⟩ j hj hj'
          exact h j hj (by simp at hj' ⊢; omega)
      · change (trial (a::b::ps) (b::ps)).ticks≤B*trialBudget B+1
        exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simp at h ⊢; omega)) _)

#print axioms unaryMod_exact
#print axioms trial_exact
#print axioms primeCheck_exact
end ATG.PaperIVUnaryPrime1090
