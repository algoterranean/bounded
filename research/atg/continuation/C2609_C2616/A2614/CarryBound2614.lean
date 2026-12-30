import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace ATG.CarryBound2614


def horner (r : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::as => a+r*horner r as

theorem carry_free_zero (r : ℤ) (hr : r≠0) (cs : List ℤ)
    (hb : ∀ c∈cs,c.natAbs<r.natAbs)
    (hm : r^cs.length ∣ horner r cs) : ∀ c∈cs,c=0 := by
  induction cs with
  | nil => simp
  | cons a as ih =>
    rcases hm with ⟨k,hk⟩
    have had : r∣a := by
      refine ⟨r^as.length*k-horner r as,?_⟩
      calc
        a = horner r (a::as)-r*horner r as := by simp [horner]
        _ = r*(r^as.length*k-horner r as) := by
          rw [hk]
          simp only [List.length_cons,pow_succ]
          ring
    have ha := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs had (hb a (by simp))
    have htail : r^as.length∣horner r as := by
      refine ⟨k,?_⟩
      apply mul_left_cancel₀ hr
      calc
        r*horner r as = horner r (a::as) := by simp [horner,ha]
        _ = r*(r^as.length*k) := by
          rw [hk]
          simp only [List.length_cons,pow_succ]
          ring
    have hz := ih (fun c hc=>hb c (by simp [hc])) htail
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ha
    · exact hz c hc

theorem integer_root_free (r : ℤ) (hr : r≠0) (cs : List ℤ)
    (hb : ∀ c∈cs,c.natAbs<r.natAbs)
    (h : horner r cs=0) : ∀ c∈cs,c=0 := by
  apply carry_free_zero r hr cs hb
  rw [h]
  exact dvd_zero _

theorem prime_power_root_free (p : ℤ) (k : Nat) (hp : p≠0)
    (cs : List ℤ) (hb : ∀ c∈cs,c.natAbs<(p^k).natAbs)
    (h : p^(k*cs.length)∣horner (p^k) cs) : ∀ c∈cs,c=0 := by
  apply carry_free_zero (p^k) (pow_ne_zero _ hp) cs hb
  rwa [←pow_mul]

-- A perfectly tight envelope B=a does not suffice to choose small r:
-- competing polynomial coefficients fit a and match the reported aX² at r.
def rival (a r : ℤ) : List ℤ := [-r,2*r+1,a-2]

theorem rival_matches (a r : ℤ) : horner r (rival a r)=a*r*r := by
  simp [rival,horner]; ring

theorem rival_sum (a r : ℤ) : horner 0 (rival a r)+horner 1 (rival a r)=a-1 := by
  simp [rival,horner]; ring

theorem rival_height (a r : ℤ) (ha : 2≤a)
    (hr : 2*r+1≤a ∧ -a≤2*r+1) (hr' : -a≤r ∧ r≤a) :
    ∀ c∈rival a r, -a≤c ∧ c≤a := by
  intro c hc
  simp [rival] at hc
  rcases hc with rfl|rfl|rfl <;> omega

theorem endpoint_separation_implies_large (a r : ℤ) (ha : 2≤a)
    (sep : ∀ cs : List ℤ, cs.length=3 → (∀ c∈cs,-a≤c∧c≤a) →
      horner r cs=a*r*r → horner 0 cs+horner 1 cs=a) :
    a<2*r.natAbs+1 := by
  by_contra! hn
  have hr : -(r.natAbs:ℤ)≤r∧r≤(r.natAbs:ℤ) := by
    omega
  have hn' : 2*(r.natAbs:ℤ)+1≤a := by exact_mod_cast hn
  have he:=sep (rival a r) (by rfl)
    (rival_height a r ha (by omega) (by omega)) (rival_matches a r)
  rw [rival_sum] at he
  omega

theorem squared_scale_growth (a r : Nat) (ha : 6≤a) (hr : a<2*r+1) :
    a*a≤a*r*r := by
  have hr2 : 2≤r := by omega
  have h : 2*r≤r*r:=Nat.mul_le_mul_right r hr2
  have har : a≤r*r := by omega
  calc
    a*a≤a*(r*r):=Nat.mul_le_mul_left _ har
    _=a*r*r:=by ring

theorem repeated_square_bound (x : Nat→Nat) (hbase : 2≤x 0)
    (hstep : ∀ i,x i*x i≤x (i+1)) : ∀ i,2^(2^i)≤x i := by
  intro i
  induction i with
  | zero => simpa using hbase
  | succ i ih =>
    calc
      2^(2^(i+1))=2^(2^i)*2^(2^i):=by rw [pow_succ 2 i,pow_mul,pow_two]
      _≤x i*x i:=Nat.mul_le_mul ih ih
      _≤x (i+1):=hstep i

-- Below the exact carry-free precision, even one small monomial can
-- be invisible (the upper theorem above uses eta=k*(d+1)).
theorem lower_precision_monomial (p k d eta : Nat) (hp : 2≤p)
    (hk : 0<k) (he : eta<k*(d+1)) :
    ∃ c : Nat, 0<c ∧ c<p^k ∧ p^eta∣c*(p^k)^d := by
  let c:=p^(eta-k*d)
  refine ⟨c, Nat.pow_pos (by omega), ?_, ?_⟩
  · unfold c
    apply Nat.pow_lt_pow_right (by omega)
    rw [Nat.mul_succ] at he
    omega
  · unfold c
    rw [←pow_mul,←pow_add]
    exact Nat.pow_dvd_pow p (by omega)

-- Actual one-variable x^2 sum-check public-hash forgery candidates.
-- Every challenge r has a different message; each passes if challenge=r.
def pubCoeffs {K : Type} [CommRing K] (r:K) : K×K×K := (-r,2*r+1,-1)
def pubEval {K : Type} [CommRing K] (r x:K) : K :=
  (pubCoeffs r).1+(pubCoeffs r).2.1*x+(pubCoeffs r).2.2*x*x

theorem pubCoeffs_injective {K : Type} [CommRing K] :
    Function.Injective (@pubCoeffs K _) := by
  intro a b h
  have he:=congrArg Prod.fst h
  simp [pubCoeffs] at he
  exact he

theorem pubClaim_zero {K : Type} [CommRing K] (r:K) :
    pubEval r 0+pubEval r 1=0 := by
  simp [pubEval,pubCoeffs]
  ring

theorem pubEval_matches {K : Type} [CommRing K] (r:K) :
    pubEval r r=r*r := by
  simp [pubEval,pubCoeffs]
  ring

#print axioms lower_precision_monomial
#print axioms pubCoeffs_injective
#print axioms pubClaim_zero
#print axioms pubEval_matches
#print axioms carry_free_zero
#print axioms integer_root_free
#print axioms prime_power_root_free
#print axioms rival_matches
#print axioms rival_sum
#print axioms rival_height
#print axioms endpoint_separation_implies_large
#print axioms squared_scale_growth
#print axioms repeated_square_bound
end ATG.CarryBound2614
