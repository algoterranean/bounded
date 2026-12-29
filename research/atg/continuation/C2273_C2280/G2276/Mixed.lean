import Std
namespace ATG.G2276
def nprod : List Nat → Nat
| [] => 1
| x::xs => x*nprod xs

def vcount (p:Nat) : List Nat → Nat
| [] => 0
| x::xs => (if p∣x then 1 else 0)+vcount p xs

def ucount (p:Nat) : List Nat → Nat
| [] => 0
| x::xs => (if p∣x then 0 else 1)+ucount p xs

theorem count_partition (p:Nat)(xs:List Nat):vcount p xs+ucount p xs=xs.length := by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>by_cases h:p∣x <;> simp[vcount,ucount,h] <;> omega

theorem prod_div (p:Nat)(xs:List Nat):p^vcount p xs ∣ nprod xs := by
 induction xs with
 | nil=>simp[vcount,nprod]
 | cons x xs ih=>
   by_cases h:p∣x
   · simp only[vcount,nprod,h,if_true]
     rw[Nat.add_comm 1,Nat.pow_succ,Nat.mul_comm (p^vcount p xs) p]
     exact Nat.mul_dvd_mul h ih
   · simp only[vcount,nprod,h,if_false,Nat.zero_add]
     exact Nat.dvd_trans ih (Nat.dvd_mul_left (nprod xs) x)

-- A and C path factors include all mixed edges singly, including consecutive C.
theorem charged_truncate (p rA rC s:Nat)(as cs bs:List Nat)
 (ha:ucount p as≤rA)(hc:ucount p cs≤rC)
 (h:rA+rC+s≤as.length+cs.length):
 p^s ∣ nprod as*nprod cs*nprod bs := by
 have h1:=count_partition p as
 have h2:=count_partition p cs
 have hs:s≤vcount p as+vcount p cs:=by omega
 apply Nat.dvd_trans (Nat.pow_dvd_pow p hs)
 rw[Nat.pow_add]
 exact Nat.dvd_trans (Nat.mul_dvd_mul (prod_div p as) (prod_div p cs)) (Nat.dvd_mul_right _ _)

-- No consecutive unpaid B run, so between B runs one paid A or C.
def paid : List Bool → Nat
| [] => 0
| b::bs => (if b then 1 else 0)+paid bs

def legal : List Bool → Prop
| [] => True
| [_] => True
| a::b::bs => (a=true ∨ b=true) ∧ legal (b::bs)

theorem paid_bound_strong (xs:List Bool) :
 legal xs → xs.length ≤ 2*paid xs+(if xs.head?=some false then 1 else 0) := by
 induction xs with
 | nil=>simp[paid]
 | cons a xs ih=>
   intro h
   cases xs with
   | nil=>cases a <;> simp[paid]
   | cons b xs=>
     have ht : legal (b::xs):=h.2
     specialize ih ht
     cases a <;> cases b <;> simp[paid] at ih ⊢
     · exact False.elim (by simpa using h.1)
     · omega
     · omega
     · omega

theorem paid_bound (xs:List Bool)(h:legal xs):xs.length ≤ 2*paid xs+1 := by
 have hh:=paid_bound_strong xs h
 split at hh <;> omega

theorem paid_precise (xs:List Bool)(rA rC s:Nat)
 (h:legal xs)(bound:paid xs < rA+rC+s) :
 xs.length ≤ 2*(rA+rC+s-1)+1 := by
 have q:=paid_bound xs h
 omega

theorem ordered_mixed_minor {α:Type}(C:Nat→Nat→α)(z:α)
 (strict:∀i j,j≤i→C i j=z)
 (a b:Nat→Nat)(ordered:∀i j,i<j→b i≤a j):
 ∀i j,i<j→C (a j) (b i)=z := by
 intro i j h
 exact strict _ _ (ordered i j h)

-- Direct Boolean clause indicator as 1 minus conjunction of failures.
def fails : List Bool → Nat
| [] => 1
| b::bs => (if b then 0 else 1)*fails bs

theorem fails_eq_one (xs:List Bool):fails xs=1 ↔ true ∉ xs := by
 induction xs with
 | nil=>simp[fails]
 | cons b bs ih=>cases b <;> simp[fails,ih]

theorem clause_nonzero (xs:List Bool):(1-fails xs=1) ↔ true∈xs := by
 have hb : fails xs≤1 := by
   induction xs with
   | nil=>simp[fails]
   | cons b bs ih=>cases b <;> simp[fails,ih]
 have hh:=fails_eq_one xs
 constructor
 · intro h
   by_cases hm:true∈xs
   · exact hm
   · have he:=hh.mpr hm
     omega
 · intro hm
   have hn:fails xs≠1:=by
     intro he
     exact (hh.mp he) hm
   omega

#print axioms count_partition
#print axioms prod_div
#print axioms charged_truncate
#print axioms paid_bound_strong
#print axioms paid_bound
#print axioms paid_precise
#print axioms ordered_mixed_minor
#print axioms fails_eq_one
#print axioms clause_nonzero
end ATG.G2276
