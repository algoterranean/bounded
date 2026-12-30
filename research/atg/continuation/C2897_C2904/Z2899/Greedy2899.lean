import Std
namespace Z2899
-- Exact scores and approximation estimates at a common integral scale.
-- For an n-bit random experiment use a multiple of 2^n and denominators.
-- The search algorithm evaluates only Approx, not the exponentially
-- expensive Exact function.

def pick (a : List Bool → Int) (s : List Bool) : Bool :=
  decide (a (s++[false]) < a (s++[true]))

theorem greedy_step (e a : List Bool → Int) (s : List Bool) (δ : Int)
    (hbal:2*e s=e (s++[false])+e (s++[true]))
    (hlo:∀ b:Bool,e (s++[b])-δ≤a (s++[b]))
    (hhi:∀ b:Bool,a (s++[b])≤e (s++[b])+δ):
    e s-2*δ≤e (s++[pick a s]) := by
  unfold pick
  have hf:=hlo false
  have ht:=hlo true
  have gf:=hhi false
  have gt:=hhi true
  by_cases h:a (s++[false])<a (s++[true])
  · rw [decide_eq_true_eq.mpr h]
    omega
  · rw [decide_eq_false_iff_not.mpr h]
    omega

def greedy (a : List Bool → Int) (s : List Bool) : Nat → List Bool
  | 0 => s
  | r+1 => greedy a (s++[pick a s]) r

theorem greedy_length (a : List Bool → Int) (s : List Bool) (r:Nat):
    (greedy a s r).length=s.length+r := by
  induction r generalizing s with
  | zero => simp [greedy]
  | succ r ih => rw [greedy,ih];simp;omega

theorem greedy_bound (e a : List Bool → Int) (δ : Int)
    (hbal:∀ s,2*e s=e (s++[false])+e (s++[true]))
    (hlo:∀ s,e s-δ≤a s) (hhi:∀ s,a s≤e s+δ)
    (s:List Bool) (r:Nat):
    e s-2*δ*(r:Int)≤e (greedy a s r) := by
  induction r generalizing s with
  | zero => simp [greedy]
  | succ r ih =>
    have h:=greedy_step e a s δ (hbal s) (fun b=>hlo _) (fun b=>hhi _)
    have h':=ih (s++[pick a s])
    simp only [greedy]
    rw [Int.natCast_succ, Int.mul_add]
    omega

-- Bounded-depth local recurrence, the meaningful form for finite experiment.
theorem greedy_bound_bounded (e a : List Bool → Int) (δ : Int)
    (n:Nat)
    (hbal:∀ s,s.length<n→2*e s=e (s++[false])+e (s++[true]))
    (hlo:∀ s,s.length≤n→e s-δ≤a s)
    (hhi:∀ s,s.length≤n→a s≤e s+δ)
    (s:List Bool) (r:Nat)(hs:s.length+r≤n):
    e s-2*δ*(r:Int)≤e (greedy a s r) := by
  induction r generalizing s with
  | zero => simp [greedy]
  | succ r ih =>
    have h:=greedy_step e a s δ (hbal s (by omega))
      (fun b=>hlo _ (by simp;omega)) (fun b=>hhi _ (by simp;omega))
    have h':=ih (s++[pick a s]) (by simp;omega)
    simp only [greedy]
    rw [Int.natCast_succ, Int.mul_add]
    omega

theorem positive_seed (e a : List Bool → Int) (δ : Int)
    (n:Nat)(valid:List Bool→Prop)
    (hbal:∀ s,s.length<n→2*e s=e (s++[false])+e (s++[true]))
    (hlo:∀ s,s.length≤n→e s-δ≤a s)
    (hhi:∀ s,s.length≤n→a s≤e s+δ)
    (hbig:e []>2*δ*(n:Int))
    (hterm:∀ s,s.length=n→e s>0→valid s):
    valid (greedy a [] n) := by
  apply hterm
  · simpa using greedy_length a [] n
  · have h:=greedy_bound_bounded e a δ n hbal hlo hhi [] n (by simp)
    omega


-- Exact Boolean suffix experiment, with common scale 2^n.
def suffixCount (R:List Bool→Bool)(s:List Bool):Nat→Nat
  | 0 => if R s then 1 else 0
  | r+1 => suffixCount R (s++[false]) r + suffixCount R (s++[true]) r

def score (R:List Bool→Bool)(n:Nat)(s:List Bool):Int :=
  (2^s.length * suffixCount R s (n-s.length) : Nat)

theorem score_balanced (R:List Bool→Bool)(n:Nat)(s:List Bool)(hs:s.length<n):
    2*score R n s=score R n (s++[false])+score R n (s++[true]) := by
  have h:n-s.length=(n-(s.length+1))+1:=by omega
  unfold score
  simp only [List.length_append,List.length_cons,List.length_nil, Nat.zero_add]
  rw [h,suffixCount,Nat.pow_succ]
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow]
  simp only [Int.mul_add,Int.mul_assoc,Int.mul_comm]
  rfl
  

theorem score_terminal (R:List Bool→Bool)(n:Nat)(s:List Bool)(hs:s.length=n)
    (h:score R n s>0):R s=true := by
  unfold score at h
  rw [hs,Nat.sub_self,suffixCount] at h
  by_cases hr:R s=true
  · exact hr
  · simp [hr] at h

theorem greedy_actual_finite (R:List Bool→Bool)(a:List Bool→Int)(δ:Int)(n:Nat)
    (hlo:∀ s,s.length≤n→score R n s-δ≤a s)
    (hhi:∀ s,s.length≤n→a s≤score R n s+δ)
    (hbig:score R n []>2*δ*(n:Int)):
    R (greedy a [] n)=true :=
  positive_seed (score R n) a δ n (fun s=>R s=true)
    (score_balanced R n) hlo hhi hbig (score_terminal R n)

#print axioms score_balanced
#print axioms score_terminal
#print axioms greedy_actual_finite
#print axioms greedy_step
#print axioms greedy_length
#print axioms greedy_bound
#print axioms greedy_bound_bounded
#print axioms positive_seed
end Z2899
