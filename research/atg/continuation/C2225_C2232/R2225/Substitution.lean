import Std
namespace R2225
def xorList : List Bool→Bool
| []=>false
| b::bs=>b ^^ xorList bs

def sumProducts : List (Bool×Bool)→Bool
| []=>false
| (a,b)::xs=>(a && b) ^^ sumProducts xs

theorem one_variable (P:Bool→Bool)(a b:Bool):
    (P a ^^ P b)=((a ^^ b) && (P false ^^ P true)):=by
  cases a <;> cases b <;> cases P false <;> cases P true <;> decide

-- Coefficient of the active Boolean variable after the preceding replacements.
def receipts (P:List Bool→Bool)(pre xs ys:List Bool):List (Bool×Bool) :=
  match xs,ys with
  | a::xs,b::ys =>
    ((a ^^ b),(P (pre++false::xs) ^^ P (pre++true::xs)))::receipts P (pre++[b]) xs ys
  | _,_ => []

theorem telescope (P:List Bool→Bool)(pre xs ys:List Bool)(h:xs.length=ys.length):
    sumProducts (receipts P pre xs ys)=(P (pre++xs) ^^ P (pre++ys)) := by
  induction xs generalizing pre ys with
  | nil=>
    have hy:ys=[]:=List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst ys
    simp [receipts,sumProducts]
  | cons a xs ih=>
    cases ys with
    | nil=>simp at h
    | cons b ys=>
      have hl:xs.length=ys.length:=by simpa using h
      simp only [receipts,sumProducts,ih (pre++[b]) ys hl]
      have he:=one_variable (fun t=>P (pre++t::xs)) a b
      rw [←he]
      simp only [List.append_assoc,List.singleton_append]
      cases P (pre++a::xs) <;> cases P (pre++b::xs) <;> cases P (pre++b::ys) <;> decide

theorem sumProducts_zero (ls:List (Bool×Bool))
    (h:∀ p∈ls,p.1=false):sumProducts ls=false:=by
  induction ls with
  | nil=>rfl
  | cons p xs ih=>
    have h1:=h p (by simp)
    have ht:=ih (fun q hq=>h q (by simp [hq]))
    simp [sumProducts,h1,ht]

-- Pointwise soundness of a polynomial ideal receipt: identity plus all
-- actual guard equations implies the target indicator is false.
theorem ideal_negative (ls:List (Bool×Bool))(v:Bool)
    (hid:v=sumProducts ls)(h:∀ p∈ls,p.1=false):v=false:=
  hid.trans (sumProducts_zero ls h)

theorem receipts_same (P:List Bool→Bool)(pre xs ys:List Bool)(h:xs=ys):
    ∀ p∈receipts P pre xs ys,p.1=false:=by
  subst ys
  induction xs generalizing pre with
  | nil=>simp [receipts]
  | cons a xs ih=>
    intro p hp
    change p∈((a^^a),_)::receipts P (pre++[a]) xs xs at hp
    rcases List.mem_cons.mp hp with h|h
    · rw [h]; exact Bool.xor_self a
    · exact ih _ _ h

-- The elementary telescoping of nonlinear defect functions around a cycle.
def cycleDif (first cur:Bool):List Bool→Bool
| []=>cur ^^ first
| b::bs=>(cur ^^ b) ^^ cycleDif first b bs

theorem cycle_telescopes (f c:Bool)(xs:List Bool):cycleDif f c xs=(c ^^ f):=by
  induction xs generalizing c with
  | nil=>rfl
  | cons a xs ih=>
    simp only [cycleDif,ih]
    cases c <;> cases a <;> cases f <;> decide

theorem closed_cycle_even (f:Bool)(xs:List Bool):cycleDif f f xs=false:=by
  rw [cycle_telescopes,Bool.xor_self]

-- Seven distinct nonzero linear forms on three (possibly nonlinear)
-- latent Boolean controls are a doubly-even simplex word.
def simplex (a b c:Bool):List Bool :=
  [a,b,a^^b,c,a^^c,b^^c,(a^^b)^^c]
def wt : List Bool→Nat
| []=>0
| a::xs=>(if a then 1 else 0)+wt xs
theorem wt_append (xs ys:List Bool):wt (xs++ys)=wt xs+wt ys:=by
  induction xs with
  | nil=>simp [wt]
  | cons a xs ih=>simp [wt,ih,Nat.add_assoc]
theorem simplex_weight (a b c:Bool):wt (simplex a b c)=0∨wt (simplex a b c)=4 :=by
  cases a <;> cases b <;> cases c <;> decide
theorem simplex_mod4 (a b c:Bool):wt (simplex a b c)%4=0 :=by
  rcases simplex_weight a b c with h|h <;> rw [h] <;> decide

def blockWord : List (Bool×Bool×Bool)→List Bool
| []=>[]
| (a,b,c)::xs=>simplex a b c++blockWord xs
theorem block_divisible (xs:List (Bool×Bool×Bool)):wt (blockWord xs)%4=0:=by
  induction xs with
  | nil=>rfl
  | cons z xs ih=>
    rcases z with ⟨a,b,c⟩
    rw [blockWord,wt_append]
    have h:=simplex_mod4 a b c
    omega
theorem no_weight_two (xs:List (Bool×Bool×Bool)):wt (blockWord xs)≠2:=by
  intro h
  have g:=block_divisible xs
  rw [h] at g
  omega

#print axioms one_variable
#print axioms telescope
#print axioms sumProducts_zero
#print axioms ideal_negative
#print axioms receipts_same
#print axioms cycle_telescopes
#print axioms closed_cycle_even
#print axioms wt_append
#print axioms simplex_weight
#print axioms simplex_mod4
#print axioms block_divisible
#print axioms no_weight_two
end R2225
