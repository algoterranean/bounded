import MonotoneTV0

/-! Paper I thm:pow2 arithmetic and actual-cut horizon bridge.
This file does not formalize the manuscript's ordinary grammar byte parser,
literal derivation tree checker or CYK array. -/
namespace ATG.PowerGrammarHorizon
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.CanonicalStrings Filter
noncomputable section

def odd (d : Nat) : Prop := ∃ t ≤ d, t+t+1=d
def divides (d n : Nat) : Prop := ∃ u≤n, d*u=n

theorem odd_divisor_of_power (k d : Nat) (ho : odd d) (hd : divides d (2^k)) :
    d=1 := by
  induction k with
  | zero =>
    obtain ⟨u,hu,hm⟩ := hd
    have : u ≤ 1 := by simpa using hu
    have hu' : u=0 ∨ u=1 := by omega
    rcases hu' with rfl|rfl <;> simp at hm ⊢ <;> exact hm
  | succ k ih =>
    obtain ⟨u,hu,hm⟩ := hd
    obtain ⟨t,ht,he⟩ := ho
    have hodd : d % 2 = 1 := by omega
    have hmod := congrArg (fun x : Nat => x % 2) hm
    change (d*u)%2 = (2^(k+1))%2 at hmod
    rw [Nat.mul_mod, hodd] at hmod
    simp [pow_succ] at hmod
    have hue : u = 2*(u/2) := by omega
    have hm' : (d*(u/2))*2 = (2^k)*2 := by
      calc
        (d*(u/2))*2 = d*(2*(u/2)) := by rw [Nat.mul_assoc,Nat.mul_comm (u/2) 2]
        _ = d*u := by rw [← hue]
        _ = 2^k * 2 := by simpa [pow_succ] using hm
    have hmul : d*(u/2)=2^k := Nat.mul_right_cancel (by decide : 0<2) hm' 
    have hdpos : 1≤d := by omega
    have hub : u/2 ≤ 2^k := by
      calc
        u/2 = 1*(u/2) := by simp
        _ ≤ d*(u/2) := Nat.mul_le_mul_right _ hdpos
        _ = 2^k := hmul
    exact ih ⟨u/2,hub,hmul⟩

theorem odd_divisor_characterization (n : Nat) :
    (0<n ∧ ∀ d≤n, odd d → divides d n → d=1) ↔ ∃ k, n=2^k := by
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro ⟨hn,hmax⟩
      by_cases hodd : n%2=1
      · have he := hmax n (Nat.le_refl _) ⟨n/2,by omega,by omega⟩ ⟨1,by omega,by simp⟩
        exact ⟨0,by simpa using he⟩
      · have hn2 : n=2*(n/2) := by omega
        have hp : 0<n/2 := by omega
        have hlt : n/2<n := by omega
        have hs : ∀ d≤n/2, odd d → divides d (n/2) → d=1 := by
          intro d hd ho hdiv
          obtain ⟨u,hu,hm⟩ := hdiv
          apply hmax d (by omega) ho
          refine ⟨2*u, by omega, ?_⟩
          calc d*(2*u) = 2*(d*u) := Nat.mul_left_comm .. 
            _ = n := by rw [hm,← hn2]
        obtain ⟨k,hk⟩ := ih (n/2) hlt ⟨hp,hs⟩
        exact ⟨k+1,by rw [hn2,hk,pow_succ,Nat.mul_comm]⟩
  · rintro ⟨k,rfl⟩
    refine ⟨Nat.two_pow_pos _,?_⟩
    intro d _ ho hd
    exact odd_divisor_of_power k d ho hd

/-- Literal old-language numeric P2 predicate, free number n at 0. -/
def P2num : Formula :=
  .and (V0.lt .zero (.var 0))
    (.allLE (.var 0) (.implies
      (.and
        (.someLE (.var 0) (.eq (.add (.add (.var 0) (.var 0)) .one) (.var 1)))
        (.someLE (.var 1) (.eq (.mul (.var 1) (.var 0)) (.var 2))))
      (.eq (.var 0) .one)))

theorem P2num_standard (n : Nat) : Eval stdModel (fun _ => n) (fun _ => []) P2num ↔
    ∃ k, n=2^k := by
  simp only [P2num,V0.lt,Eval,evalTerm,stdModel,push]
  rw [← odd_divisor_characterization n]
  unfold odd divides
  constructor
  · intro h; exact ⟨by omega,fun d hd ho hdv => h.2 d hd ⟨ho,hdv⟩⟩
  · intro h; exact ⟨Nat.lt_iff_le_and_ne.mp h.1,fun d hd hdv => h.2 d hd hdv.1 hdv.2⟩

/-- The grammar parameter can be polynomial in the base but much larger
than a fixed exponent k. This avoids needing an unproved asymptotic lemma. -/
def depth (i : Nat) := (i+2)^2

theorem self_le_two_pow (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have hp := Nat.two_pow_pos n
    omega

theorem polynomial_below_grammar_horizon (k : Nat) :
    ∀ᶠ i in (U : Filter Nat), (i+2)^k < 2^(depth i+1) := by
  apply (eventually_above k).mono
  intro i hi
  have h : (i+2)^k ≤ (2^(i+2))^k := Nat.pow_le_pow_left (self_le_two_pow _) _
  rw [← pow_mul] at h
  have he : (i+2)*k ≤ depth i := by
    unfold depth
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem cut_length_below_horizon (a : M) (h : Poly a) :
    leM a (ofSeq fun i => 2^(depth i)) := by
  obtain ⟨f,rfl⟩ := exists_seq a
  obtain ⟨k,hk⟩ := h
  apply (leM_seq _ _).mpr
  exact ((leM_seq _ _).mp hk).and (eventually_above k) |>.mono fun i hi => by
    have h1 : (i+2)^k ≤ (2^(i+2))^k := Nat.pow_le_pow_left (self_le_two_pow _) _
    rw [← pow_mul] at h1
    have he : (i+2)*k ≤ depth i := by
      unfold depth
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (by omega)
    exact hi.1.trans (h1.trans (Nat.pow_le_pow_right (by decide) he))

/-- The literal marked-raw P2 predicate, including the exact marker
and zero input bits. Free number n=0, string F=0. -/
def P2Raw : Formula :=
  .and (.eq (.length 0) (.add (.var 0) .one))
    (.and (.bit (.var 0) 0)
      (.and P2num (.allLE (.var 0) (.implies (.not (.eq (.var 0) (.var 1)))
        (.not (.bit (.var 0) 0))))))

theorem P2num_free (n : Nat) (F : List Bool) : Eval stdModel (fun _ => n) (fun _ => F) P2num ↔
    ∃ k, n=2^k := by
  exact P2num_standard n

theorem P2Raw_standard (n : Nat) (F : List Bool) :
    Eval stdModel (fun _ => n) (fun _ => F) P2Raw ↔
      F.length=n+1 ∧ rawBit n F ∧ (∃ k, n=2^k) ∧ ∀ i<n, ¬rawBit i F := by
  simp only [P2Raw,Eval,evalTerm,stdModel,push]
  change (F.length=n+1 ∧ rawBit n F ∧ Eval stdModel (fun _=>n) (fun _=>F) P2num ∧ _) ↔ _
  rw [P2num_free]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨h1,h2,h3,fun i hi => h4 i (Nat.le_of_lt hi) (Nat.ne_of_lt hi)⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨h1,h2,h3,fun i hi hi' => h4 i (Nat.lt_iff_le_and_ne.mpr ⟨hi,hi'⟩)⟩

/-- The real cut arithmetic/word predicate agrees with the coordinate
truncated doubling-language length test at polynomial grammar depth.
No claim that the right side is already the literal grammar parser. -/
theorem P2Raw_cut_horizon (a : canonicalCut.Num) (F : canonicalCut.Str)
    (f : Nat → Nat) (g : Nat → List Bool)
    (hf : ofSeq f = a.val) (hg : ofStrings g = F.val) :
    Eval canonicalCut (fun _ => a) (fun _ => F) P2Raw ↔
      ∀ᶠ i in (U : Filter Nat), (g i).length=f i+1 ∧ rawBit (f i) (g i) ∧
        (∃ k≤depth i, f i=2^k) ∧ ∀ j<f i, ¬rawBit j (g i) := by
  have he := canonical_absoluteness P2Raw (fun _ => a) (fun _ => F)
  change _ ↔ Eval ambient (fun _ => a.val) (fun _ => F.val) P2Raw at he
  rw [← hf,← hg] at he
  change _ ↔ Eval ambient (Nrep fun _ => f) (Srep fun _ => g) P2Raw at he
  rw [bounded_los] at he
  have hpoly : Poly (ofSeq f) := hf.symm ▸ a.property
  have hh := (leM_seq f _).mp (cut_length_below_horizon (ofSeq f) hpoly)
  rw [he]
  constructor
  · intro h
    exact (h.and hh).mono fun i hi => by
      obtain ⟨h1,h2,⟨k,hk⟩,h4⟩ := (P2Raw_standard (f i) (g i)).mp hi.1
      have hk' : k≤depth i := by
        by_contra hn
        have hs := Nat.pow_lt_pow_right (by decide : 1<2) (show depth i<k by omega)
        omega
      exact ⟨h1,h2,⟨k,hk',hk⟩,h4⟩
  · intro h
    exact h.mono fun i hi =>
      (P2Raw_standard (f i) (g i)).mpr ⟨hi.1,hi.2.1,by
        obtain ⟨k,_,hk⟩ := hi.2.2.1; exact ⟨k,hk⟩,hi.2.2.2⟩

/-- Auxiliary relational encoding of the ordinary finite doubling grammar:
S=0, A_i=i+1. This array is *not* claimed to be the manuscript record format. -/
def binaryRule (J a b c : Nat) : Prop :=
  b=c ∧ 0<b ∧ b≤J ∧ (a=0 ∨ (a=b+1 ∧ a≤J))

open ATG.MonotoneTV0

def binaryTable (J : Nat) : List Bool := by
  classical
  exact trim (List.ofFn (fun j : Fin (pairN (pairN J J) J+1) =>
    if ∃ a≤J, ∃ b≤J, ∃ c≤J, j.val=pairN (pairN a b) c ∧ binaryRule J a b c
    then true else false))

theorem binaryTable_length (J : Nat) :
    (binaryTable J).length ≤ pairN (pairN J J) J+1 := by
  unfold binaryTable
  exact (trim_length _).trans (le_of_eq (List.length_ofFn))

theorem binaryTable_rule (J a b c : Nat) (ha : a≤J) (hb : b≤J) (hc : c≤J) :
    rawBit (pairN (pairN a b) c) (binaryTable J) ↔ binaryRule J a b c := by
  classical
  have hlen : pairN (pairN a b) c < pairN (pairN J J) J+1 := by
    have h := pair_monotone (pair_monotone ha hb) hc
    omega
  unfold binaryTable
  rw [trim_bit]
  unfold rawBit
  rw [List.getElem?_ofFn]
  simp only [hlen,dif_pos,Option.getD_some]
  simp
  constructor
  · rintro ⟨a',ha',b',hb',c',hc',he,hr⟩
    obtain ⟨hpair,rfl⟩ := pair_injective he
    obtain ⟨rfl,rfl⟩ := pair_injective hpair
    exact hr
  · intro h
    exact ⟨a,ha,b,hb,c,hc,rfl,h⟩

theorem poly_pair_seq (f g : Nat → Nat) (hf : Poly (ofSeq f)) (hg : Poly (ofSeq g)) :
    Poly (ofSeq fun i => pairN (f i) (g i)) := by
  have hsum := poly_add hf hg
  rw [addM_seq] at hsum
  have hsucc := poly_add hsum (std_poly 1)
  rw [show standard 1 = ofSeq (fun _ => 1) by rfl,addM_seq] at hsucc
  have hm := poly_mul hsum hsucc
  rw [mulM_seq] at hm
  have h2 := poly_mul (std_poly 2) hg
  rw [show standard 2 = ofSeq (fun _ => 2) by rfl,mulM_seq] at h2
  have ht := poly_add hm h2
  rwa [addM_seq] at ht

theorem binary_table_retained :
    Poly (Len (ofStrings (fun i => binaryTable (depth i)))) := by
  have hdepth : Poly (ofSeq depth) := ⟨2,leM_refl _⟩
  have hp := poly_pair_seq _ _ (poly_pair_seq depth depth hdepth hdepth) hdepth
  have hbound := poly_add hp (std_poly 1)
  rw [show standard 1 = ofSeq (fun _ => 1) by rfl,addM_seq] at hbound
  apply poly_initial hbound
  exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun i => binaryTable_length (depth i))

#print axioms binaryTable_length
#print axioms binaryTable_rule
#print axioms poly_pair_seq
#print axioms binary_table_retained
#print axioms P2num_free
#print axioms P2Raw_standard
#print axioms P2Raw_cut_horizon
#print axioms odd_divisor_of_power
#print axioms odd_divisor_characterization
#print axioms P2num_standard
#print axioms self_le_two_pow
#print axioms polynomial_below_grammar_horizon
#print axioms cut_length_below_horizon
end
end ATG.PowerGrammarHorizon
