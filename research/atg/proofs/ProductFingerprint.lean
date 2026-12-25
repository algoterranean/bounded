import Std

namespace ATG.ProductFingerprint

/-- Nonnegative coefficient lists in increasing degree order. -/
def evalNat (B : Nat) : List Nat→Nat
  | [] => 0
  | c::rest => c+B*evalNat B rest

def evalInt (B : Int) : List Nat→Int
  | [] => 0
  | c::rest => Int.ofNat c+B*evalInt B rest

def coeffAdd : List Nat→List Nat→List Nat
  | [], ys => ys
  | xs, [] => xs
  | a::xs,b::ys => (a+b)::coeffAdd xs ys

def mulLinear (a : Nat) (xs : List Nat) : List Nat :=
  coeffAdd (xs.map (fun c => a*c)) (0::xs)

def coefficients : List Nat→List Nat
  | [] => [1]
  | a::xs => mulLinear a (coefficients xs)

/-- Actual product fingerprints, evaluated in naturals and integers. -/
def fingerprint (B : Nat) : List Nat→Nat
  | [] => 1
  | a::xs => (B+a)*fingerprint B xs

def intProduct (B : Int) : List Nat→Int
  | [] => 1
  | a::xs => (B+Int.ofNat a)*intProduct B xs

theorem evalNat_add (B : Nat) (xs ys : List Nat) :
    evalNat B (coeffAdd xs ys)=evalNat B xs+evalNat B ys := by
  induction xs generalizing ys with
  | nil => simp [coeffAdd,evalNat]
  | cons a xs ih =>
    cases ys with
    | nil => simp [coeffAdd,evalNat]
    | cons b ys =>
      simp only [coeffAdd,evalNat,ih,Nat.mul_add]
      omega

theorem evalNat_scale (B a : Nat) (xs : List Nat) :
    evalNat B (xs.map (fun c => a*c))=a*evalNat B xs := by
  induction xs with
  | nil => simp [evalNat]
  | cons c xs ih =>
    simp only [List.map_cons,evalNat,ih,Nat.mul_add]
    ac_rfl

theorem evalNat_mulLinear (B a : Nat) (xs : List Nat) :
    evalNat B (mulLinear a xs)=(B+a)*evalNat B xs := by
  rw [mulLinear,evalNat_add,evalNat_scale]
  simp only [evalNat,Nat.zero_add,Nat.add_mul]
  omega

theorem evalNat_coefficients (B : Nat) (xs : List Nat) :
    evalNat B (coefficients xs)=fingerprint B xs := by
  induction xs with
  | nil => simp [coefficients,evalNat,fingerprint]
  | cons a xs ih => rw [coefficients,evalNat_mulLinear,ih,fingerprint]

theorem evalInt_add (B : Int) (xs ys : List Nat) :
    evalInt B (coeffAdd xs ys)=evalInt B xs+evalInt B ys := by
  induction xs generalizing ys with
  | nil => simp [coeffAdd,evalInt]
  | cons a xs ih =>
    cases ys with
    | nil => simp [coeffAdd,evalInt]
    | cons b ys =>
      simp only [coeffAdd,evalInt,ih,Int.ofNat_eq_natCast,Int.natCast_add,Int.mul_add]
      omega

theorem evalInt_scale (B : Int) (a : Nat) (xs : List Nat) :
    evalInt B (xs.map (fun c => a*c))=Int.ofNat a*evalInt B xs := by
  induction xs with
  | nil => simp [evalInt]
  | cons c xs ih =>
    simp only [List.map_cons,evalInt,ih,Int.ofNat_eq_natCast,Int.natCast_mul,Int.mul_add]
    ac_rfl

theorem evalInt_mulLinear (B : Int) (a : Nat) (xs : List Nat) :
    evalInt B (mulLinear a xs)=(B+Int.ofNat a)*evalInt B xs := by
  rw [mulLinear,evalInt_add,evalInt_scale]
  simp only [evalInt,Int.ofNat_eq_natCast,Int.natCast_zero,Int.zero_add,Int.add_mul]
  omega

theorem evalInt_coefficients (B : Int) (xs : List Nat) :
    evalInt B (coefficients xs)=intProduct B xs := by
  induction xs with
  | nil => simp [coefficients,evalInt,intProduct]
  | cons a xs ih => rw [coefficients,evalInt_mulLinear,ih,intProduct]

theorem coeffAdd_length (xs ys : List Nat) :
    (coeffAdd xs ys).length=max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [coeffAdd]
  | cons a xs ih =>
    cases ys with
    | nil => simp [coeffAdd]
    | cons b ys =>
      simp only [coeffAdd,List.length_cons,ih]
      omega

theorem coefficients_length (xs : List Nat) :
    (coefficients xs).length=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [coefficients,mulLinear,coeffAdd_length,List.length_map,List.length_cons,
      Nat.max_eq_right (by omega),List.length_cons,ih]

/-- Every coefficient is bounded by the polynomial evaluation at 1:
all coefficients are nonnegative, so no hidden cancellation is used. -/
theorem coeff_le_eval_one (xs : List Nat) (c : Nat) (h : c∈xs) :
    c≤evalNat 1 xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with he|he
    · simp [evalNat,he]
    · have hh := ih he
      simp only [evalNat,Nat.one_mul]
      omega

/-- Explicit no-carry bound, using a digit's residue modulo the base. -/
theorem evalNat_fst_mod (B c : Nat) (xs : List Nat) (h : c<B) :
    evalNat B (c::xs)%B=c := by
  rw [evalNat,Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt h]
  simp [Nat.mod_eq_of_lt h]

/-- Same-length bounded coefficient lists have unique evaluations at
the sufficiently large integer base. -/
theorem evalNat_injective (B : Nat) (xs ys : List Nat) (hB : 0<B)
    (hlen : xs.length=ys.length)
    (hx : ∀ c, c∈xs→c<B) (hy : ∀ c, c∈ys→c<B)
    (he : evalNat B xs=evalNat B ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have hm := congrArg (fun n => n%B) he
      change evalNat B (a::xs)%B=evalNat B (b::ys)%B at hm
      rw [evalNat_fst_mod B a xs (hx a (by simp)),
        evalNat_fst_mod B b ys (hy b (by simp))] at hm
      have hm' : a=b := hm
      have hd : B*evalNat B xs=B*evalNat B ys := by
        simp only [evalNat] at he
        omega
      have ht := Nat.mul_left_cancel hB hd
      have hlen' : xs.length=ys.length := by simpa using hlen
      have heq := ih ys hlen' (fun c hc => hx c (List.mem_cons_of_mem _ hc))
        (fun c hc => hy c (List.mem_cons_of_mem _ hc)) ht
      rw [hm',heq]

/-- Coefficient dominance for actual product polynomials. The base
need only exceed both products evaluated at 1; no probabilistic
fingerprint or field-size assumption is used. -/
theorem fingerprint_coefficients (B : Nat) (xs ys : List Nat)
    (hlen : xs.length=ys.length)
    (hx : fingerprint 1 xs<B) (hy : fingerprint 1 ys<B)
    (he : fingerprint B xs=fingerprint B ys) :
    coefficients xs=coefficients ys := by
  apply evalNat_injective B _ _ (by omega)
  · rw [coefficients_length,coefficients_length,hlen]
  · intro c hc
    have h := coeff_le_eval_one (coefficients xs) c hc
    rw [evalNat_coefficients] at h
    omega
  · intro c hc
    have h := coeff_le_eval_one (coefficients ys) c hc
    rw [evalNat_coefficients] at h
    omega
  · rw [evalNat_coefficients,evalNat_coefficients]
    exact he

/-- Integer root of a product of shifted linear factors must be a
root of one actual factor, using the no-zero-divisors property. -/
theorem intProduct_zero_factor (B : Int) (xs : List Nat)
    (h : intProduct B xs=0) : ∃ a, a∈xs ∧ B+Int.ofNat a=0 := by
  induction xs with
  | nil => simp [intProduct] at h
  | cons a xs ih =>
    rw [intProduct,Int.mul_eq_zero] at h
    rcases h with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨b,hb,hz⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,hz⟩

/-- Equal coefficient lists expose each actual root multiplicity
one at a time; at least one matching occurrence exists. -/
theorem coefficient_root_mem (a : Nat) (xs ys : List Nat)
    (he : coefficients (a::xs)=coefficients ys) : a∈ys := by
  have h := congrArg (evalInt (-Int.ofNat a)) he
  rw [evalInt_coefficients,evalInt_coefficients,intProduct] at h
  have hl : intProduct (-Int.ofNat a) ys=0 := by
    have hz : -Int.ofNat a+Int.ofNat a=0 := by omega
    rw [hz,Int.zero_mul] at h
    exact h.symm
  obtain ⟨b,hb,heq⟩ := intProduct_zero_factor _ ys hl
  have hcast : Int.ofNat a=Int.ofNat b := by omega
  have hnat : a=b := Int.ofNat_inj.mp hcast
  simpa [hnat] using hb

/-- Product is invariant under a true list permutation, preserving
multiplicities rather than just membership. -/
theorem fingerprint_perm (B : Nat) {xs ys : List Nat} (p : xs.Perm ys) :
    fingerprint B xs=fingerprint B ys := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [fingerprint,ih]
  | swap a b l => simp only [fingerprint]; ac_rfl
  | trans p q ihp ihq => exact ihp.trans ihq

theorem fingerprint_erase (B a : Nat) (xs : List Nat) (h : a∈xs) :
    fingerprint B xs=(B+a)*fingerprint B (xs.erase a) := by
  exact fingerprint_perm B (List.perm_cons_erase h)

/-- Full deterministic unordered fingerprint theorem. A shared root
is removed once, the positive actual natural factor is cancelled,
and the same strict dominance bound remains true. Recursion therefore
preserves exact multiplicity even for repeated record codes. -/
theorem fingerprint_injective_perm (B : Nat) (xs ys : List Nat)
    (hlen : xs.length=ys.length)
    (hx : fingerprint 1 xs<B) (hy : fingerprint 1 ys<B)
    (he : fingerprint B xs=fingerprint B ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have h : ys=[] := by simpa using hlen.symm
    rw [h]
  | cons a xs ih =>
    have hcoeff := fingerprint_coefficients B (a::xs) ys hlen hx hy he
    have ha := coefficient_root_mem a xs ys hcoeff
    have he' := fingerprint_erase B a ys ha
    rw [fingerprint,he'] at he
    have hB : 0<B+a := by omega
    have ht := Nat.mul_left_cancel hB he
    have hlen' : xs.length=(ys.erase a).length := by
      rw [List.length_erase_of_mem ha]
      simp only [List.length_cons] at hlen
      omega
    have hx' : fingerprint 1 xs<B := by
      rw [fingerprint] at hx
      have hle := Nat.mul_le_mul_right (fingerprint 1 xs) (show 1≤1+a from by omega)
      simp only [Nat.one_mul] at hle
      omega
    have hy' : fingerprint 1 (ys.erase a)<B := by
      rw [fingerprint_erase 1 a ys ha] at hy
      have hle := Nat.mul_le_mul_right (fingerprint 1 (ys.erase a)) (show 1≤1+a from by omega)
      simp only [Nat.one_mul] at hle
      omega
    exact (List.Perm.cons a (ih (ys.erase a) hlen' hx' hy' ht)).trans
      (List.perm_cons_erase ha).symm

/-- Uniform coefficient bound for N records whose encoded keys are
at most U. -/
theorem fingerprint_one_bound (xs : List Nat) (U : Nat)
    (h : ∀ a, a∈xs→a≤U) :
    fingerprint 1 xs≤(U+1)^xs.length := by
  induction xs with
  | nil => simp [fingerprint]
  | cons a xs ih =>
    rw [fingerprint,List.length_cons,Nat.pow_succ,Nat.mul_comm ((U+1)^xs.length)]
    have ha := h a (by simp)
    exact Nat.mul_le_mul (by omega)
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Canonical deterministic base: (U+1)^N+1 is sufficient for every
pair of equal-size bounded-key record multisets. -/
theorem uniform_product_iff (xs ys : List Nat) (U N : Nat)
    (hx : xs.length=N) (hy : ys.length=N)
    (bx : ∀ a, a∈xs→a≤U) (by' : ∀ a, a∈ys→a≤U) :
    fingerprint ((U+1)^N+1) xs=fingerprint ((U+1)^N+1) ys ↔ xs.Perm ys := by
  constructor
  · intro he
    have h1 := fingerprint_one_bound xs U bx
    have h2 := fingerprint_one_bound ys U by'
    rw [hx] at h1
    rw [hy] at h2
    exact fingerprint_injective_perm _ xs ys (hx.trans hy.symm) (by omega) (by omega) he
  · exact fingerprint_perm _

/-- Product magnitude from the actual record-code bound. -/
theorem fingerprint_bound (B U : Nat) (xs : List Nat)
    (h : ∀ a, a∈xs→a≤U) :
    fingerprint B xs≤(B+U)^xs.length := by
  induction xs with
  | nil => simp [fingerprint]
  | cons a xs ih =>
    rw [fingerprint,List.length_cons,Nat.pow_succ,Nat.mul_comm ((B+U)^xs.length)]
    have ha := h a (by simp)
    exact Nat.mul_le_mul (by omega) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- If all codes fit w bits (U+1≤2^w) and N≥1, the selected base plus
each code is at most 2^(wN+1), and the product is at most
2^((wN+1)N). Thus at most one extra bit beyond this exponent suffices
for the entire exact natural product. -/
theorem uniform_product_magnitude (xs : List Nat) (U N w : Nat)
    (hN : 1≤N) (hlen : xs.length=N) (hU : U+1≤2^w)
    (bound : ∀ a, a∈xs→a≤U) :
    fingerprint ((U+1)^N+1) xs≤2^((w*N+1)*N) := by
  have hlarge := Nat.pow_le_pow_right (show 0<U+1 by omega) hN
  rw [Nat.pow_one] at hlarge
  have hpow : (U+1)^N≤2^(w*N) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hU N
  have hbase : (U+1)^N+1+U≤2^(w*N+1) := by
    rw [Nat.pow_succ]
    omega
  have h := fingerprint_bound ((U+1)^N+1) U xs bound
  rw [hlen] at h
  apply Nat.le_trans h
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left hbase N

/-- A faithful whole-record code with an explicit left decoder
transports a permutation of codes back to a permutation of records,
retaining all payload and provenance multiplicities. -/
theorem record_product_iff {R : Type} (encode : R→Nat) (decode : Nat→R)
    (recovers : ∀ a, decode (encode a)=a)
    (xs ys : List R) (U N : Nat)
    (hx : xs.length=N) (hy : ys.length=N)
    (bx : ∀ a, a∈xs→encode a≤U) (by' : ∀ a, a∈ys→encode a≤U) :
    fingerprint ((U+1)^N+1) (xs.map encode)=
      fingerprint ((U+1)^N+1) (ys.map encode) ↔ xs.Perm ys := by
  have h1 : (xs.map encode).length=N := by simpa using hx
  have h2 : (ys.map encode).length=N := by simpa using hy
  have b1 : ∀ a, a∈xs.map encode→a≤U := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact bx r hr
  have b2 : ∀ a, a∈ys.map encode→a≤U := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact by' r hr
  rw [uniform_product_iff (xs.map encode) (ys.map encode) U N h1 h2 b1 b2]
  constructor
  · intro p
    have h := p.map decode
    have hleft : (xs.map encode).map decode=xs := by
      rw [List.map_map]
      induction xs with
      | nil => rfl
      | cons a rest ih => simp [Function.comp_def,recovers,ih]
    have hright : (ys.map encode).map decode=ys := by
      rw [List.map_map]
      induction ys with
      | nil => rfl
      | cons a rest ih => simp [Function.comp_def,recovers,ih]
    rw [hleft,hright] at h
    exact h
  · intro p
    exact p.map encode

end ATG.ProductFingerprint
#print axioms ATG.ProductFingerprint.record_product_iff
#print axioms ATG.ProductFingerprint.uniform_product_magnitude
#print axioms ATG.ProductFingerprint.fingerprint_coefficients
#print axioms ATG.ProductFingerprint.fingerprint_injective_perm
#print axioms ATG.ProductFingerprint.uniform_product_iff
