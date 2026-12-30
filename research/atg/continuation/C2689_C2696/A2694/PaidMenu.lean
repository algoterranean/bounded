import Std
namespace PaidMenu2694

def prod : List Nat→Nat
  | []=>1
  | x::xs=>x*prod xs

def capProd (cap : Nat) : List Nat→Nat
  | []=>1
  | x::xs=>min cap (x*capProd cap xs)

theorem capped_mul (cap a b : Nat) (ha:1≤a) :
    min cap (a*min cap b)=min cap (a*b) := by
  by_cases hb:b≤cap
  · rw [Nat.min_eq_right hb]
  · have hbc:cap≤b:=by omega
    have hm:cap≤a*cap := by
      have := Nat.mul_le_mul_right cap ha
      simpa using this
    have hn:cap≤a*b := Nat.le_trans hm (Nat.mul_le_mul_left a hbc)
    rw [Nat.min_eq_left hbc,Nat.min_eq_left hm,Nat.min_eq_left hn]

theorem capProduct_exact (cap : Nat) (xs : List Nat) (hc:1≤cap)
    (h:∀x∈xs,1≤x) : capProd cap xs=min cap (prod xs) := by
  induction xs with
  | nil=>simp [capProd,prod,Nat.min_eq_right hc]
  | cons a as ih=>
    simp only [capProd,prod]
    rw [ih (fun x hx=>h x (by simp [hx])),capped_mul _ _ _ (h a (by simp))]

theorem paid_count_exact (N : Nat) (xs : List Nat) (h:∀x∈xs,1≤x)
    (hp:capProd (N+1) xs=N) : prod xs=N := by
  rw [capProduct_exact _ _ (by omega) h] at hp
  by_cases hc:prod xs≤N+1
  · simpa [Nat.min_eq_right hc] using hp
  · rw [Nat.min_eq_left (by omega : N+1≤prod xs)] at hp
    omega

theorem capped_radix (cap b : Nat) : min cap (min cap b+1)=min cap (b+1) := by
  by_cases h:b≤cap
  · rw [Nat.min_eq_right h]
  · have hh:cap≤b:=by omega
    rw [Nat.min_eq_left hh,Nat.min_eq_left (by omega : cap≤cap+1),Nat.min_eq_left (by omega : cap≤b+1)]

/-- Complete canonical Cartesian menu, before mapping exact program inputs. -/
def tuples : List Nat→List (List Nat)
  | []=>[[]]
  | r::rs=>(List.range r).flatMap (fun j=>(tuples rs).map (j::·))

theorem tuple_count (rs:List Nat) : (tuples rs).length=prod rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    simp only [tuples,prod,List.length_flatMap,List.length_map,ih]
    have h (xs:List Nat) : (xs.map (fun _=>prod rs)).sum=xs.length*prod rs := by
      induction xs with
      | nil=>simp
      | cons x xs ih=>simp [List.sum_cons,ih,Nat.add_mul,Nat.add_comm]
    rw [h,List.length_range]

#print axioms capped_mul
#print axioms capProduct_exact
#print axioms paid_count_exact
#print axioms capped_radix
#print axioms tuple_count
end PaidMenu2694
