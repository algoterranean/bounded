import Std
namespace D2210

def count {A : Type} (xs : List A) (P : A→Bool) : Nat :=
  (xs.filter P).length

theorem count_append {A : Type} (xs ys : List A) (P : A→Bool) :
    count (xs++ys) P=count xs P+count ys P := by
  simp [count,List.filter_append]

theorem count_map {A B : Type} (xs : List A) (f : A→B) (P : B→Bool) :
    count (xs.map f) P=count xs (fun x=>P (f x)) := by
  simp [count,List.filter_map,Function.comp_def]

theorem count_const_false {A : Type} (xs : List A) :
    count xs (fun _=>false)=0 := by simp [count]

theorem count_product {A B : Type} (xs : List A) (ys : List B)
    (P : A→Bool) (Q : B→Bool) :
    count (xs.flatMap (fun x=>ys.map (fun y=>(x,y))))
      (fun xy=>P xy.1 && Q xy.2) = count xs P * count ys Q := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    rw [List.flatMap_cons,count_append,count_map,ih]
    cases hp : P x
    · simp [count,hp]
    · simp only [hp,Bool.true_and]
      have h : count (x::xs) P=1+count xs P := by simp [count,hp]; omega
      rw [h,Nat.add_mul,Nat.one_mul]

-- Each (separator,left-private,right-private) assignment appears once
-- when its corresponding lists enumerate assignments without repetition.
def configurations {S A B : Type} (ss : List S) (as : List A) (bs : List B) :
    List (S×A×B) :=
  ss.flatMap (fun s=>as.flatMap (fun a=>bs.map (fun b=>(s,a,b))))

theorem config_pair_map {S A B : Type} (s : S) (as : List A) (bs : List B) :
    as.flatMap (fun a=>bs.map (fun b=>(s,a,b))) =
      (as.flatMap (fun a=>bs.map (fun b=>(a,b)))).map (fun ab=>(s,ab.1,ab.2)) := by
  induction as with
  | nil => rfl
  | cons a ar hr =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,←hr,List.map_map]
    rfl

-- Exact count factorization, no efficiency/counting oracle assumed.
-- For each separator s, constraints on the two private blocks separate.
theorem separated_count {S A B : Type} (ss : List S) (as : List A) (bs : List B)
    (P : S→A→Bool) (Q : S→B→Bool) :
    count (configurations ss as bs) (fun sab=>P sab.1 sab.2.1 && Q sab.1 sab.2.2)
      = (ss.map (fun s=>count as (P s)*count bs (Q s))).sum := by
  induction ss with
  | nil => simp [configurations,count]
  | cons s ss ih =>
    unfold configurations at *
    rw [List.flatMap_cons,count_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [config_pair_map s as bs,count_map]
    exact count_product as bs (P s) (Q s)

def binaryWords : Nat→List (List Bool)
  | 0 => [[]]
  | k+1 => (binaryWords k).map (false::·) ++ (binaryWords k).map (true::·)

theorem binaryWords_length (n : Nat) : (binaryWords n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binaryWords,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem bounded_count {A : Type} (xs : List A) (P : A→Bool) :
    count xs P≤xs.length := List.length_filter_le P xs

theorem binary_certificate_bound (n : Nat) (P : List Bool→Bool) :
    count (binaryWords n) P≤2^n := by
  rw [←binaryWords_length]
  exact bounded_count _ _

theorem exact_support_large_modulus (N M : Nat) (h : N<M) :
    N%M≠0 ↔ N≠0 := by rw [Nat.mod_eq_of_lt h]

theorem binary_certificate_support (n M : Nat) (P : List Bool→Bool) (hM : 2^n<M) :
    count (binaryWords n) P % M≠0 ↔ count (binaryWords n) P≠0 :=
  exact_support_large_modulus _ _ (Nat.lt_of_le_of_lt (binary_certificate_bound n P) hM)

-- Coprime smaller moduli have the same support jointly. Generic iterative
-- form assumes pairwise coprime product condition, verified separately
-- by choice of distinct primes.
def prod : List Nat→Nat
  | [] => 1
  | m::ms => m*prod ms

def coprimeChain : List Nat→Prop
  | [] => True
  | m::ms => m.Coprime (prod ms) ∧ coprimeChain ms

theorem prod_dvd_of_all {ms : List Nat} (N : Nat) (hc : coprimeChain ms)
    (h : ∀ m∈ms, m∣N) : prod ms∣N := by
  induction ms with
  | nil => simp [prod]
  | cons m ms ih =>
    exact hc.1.mul_dvd_of_dvd_of_dvd (h m (by simp)) (ih hc.2 (fun x hx=>h x (by simp [hx])))

theorem some_modulus_survives (N : Nat) (ms : List Nat)
    (hc : coprimeChain ms) (hn : 0<N) (hprod : N<prod ms) :
    ∃ m∈ms, N%m≠0 := by
  apply Classical.byContradiction
  intro h
  have hd : ∀ m∈ms, m∣N := by
    intro m hm
    apply Nat.dvd_iff_mod_eq_zero.mpr
    apply Classical.byContradiction
    intro he
    exact h ⟨m,hm,he⟩
  exact (Nat.not_le_of_lt hprod) (Nat.le_of_dvd hn (prod_dvd_of_all N hc hd))

-- Actual source-style one-bit conjunction accumulator over a paid sequence.
-- This is the simple Boolean specialization of the checked historical
-- flagScan: the state is only true/false, while inputs may vary per step.
def scanAnd : List Bool→Bool→Bool
  | [], z => z
  | a::as, z => scanAnd as (z&&a)

theorem scanAnd_eq (as : List Bool) (z : Bool) :
    scanAnd as z = (z && as.all id) := by
  induction as generalizing z with
  | nil => cases z <;> rfl
  | cons a as ih =>
    rw [scanAnd,ih]
    simp [Bool.and_assoc]

theorem single_bit_state_exact_equality (xs ys : List Bool) (h : xs.length=ys.length) :
    scanAnd (List.zipWith (fun x y=>x==y) xs ys) true = true ↔ xs=ys := by
  rw [scanAnd_eq]
  simp only [Bool.true_and]
  induction xs generalizing ys with
  | nil =>
    have he:ys=[]:=List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst ys; simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have hl : xs.length=ys.length := by simpa using h
      rw [List.zipWith,List.all_cons,Bool.and_eq_true,ih ys hl]
      simp [List.cons.injEq]

#print axioms count_append
#print axioms count_map
#print axioms count_product
#print axioms separated_count
#print axioms binaryWords_length
#print axioms binary_certificate_bound
#print axioms binary_certificate_support
#print axioms prod_dvd_of_all
#print axioms some_modulus_survives
#print axioms scanAnd_eq
#print axioms single_bit_state_exact_equality
end D2210
