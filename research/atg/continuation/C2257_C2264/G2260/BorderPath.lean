import Std
namespace ATG.G2260

def dot (a b:List Int):Int :=
 match a,b with
 | x::xs,y::ys=>x*y+dot xs ys
 | _,_=>0

def smul (r:Int)(a:List Int):List Int:=a.map (r*·)
def add (a b:List Int):List Int:=
 match a,b with
 | x::xs,y::ys=>(x+y)::add xs ys
 | xs,[]=>xs
 | [],ys=>ys
def sub (a b:List Int):List Int:=add a (smul (-1) b)

theorem dot_smul (a b:List Int)(s:Int):dot a (smul s b)=s*dot a b := by
 induction a generalizing b with
 | nil=>simp[dot]
 | cons x xs ih=>
   cases b with
   | nil=>simp[dot,smul]
   | cons y ys=>
     simp only[smul,List.map_cons,dot]
     rw[show dot xs (List.map (s*·) ys)=s*dot xs ys from ih ys]
     grind

theorem dot_add (a b c:List Int):dot a (add b c)=dot a b+dot a c := by
 induction a generalizing b c with
 | nil=>simp[dot]
 | cons x xs ih=>
   cases b <;> cases c <;> simp[dot,add,ih,Int.mul_add,Int.add_assoc,Int.add_left_comm,Int.add_comm]

theorem dot_sub (a b c:List Int):dot a (sub b c)=dot a b-dot a c := by
 rw[sub,dot_add,dot_smul]
 grind

-- Actual integer row evaluated at supplied valid gate bits. Replacing the
-- input y by y-s*z subtracts s times the corresponding known row equation.
theorem triangular_row_elim (l z y:List Int)(b s:Int)(h:dot l z=b):
 dot l (sub y (smul s z))+s*b=dot l y := by
 rw[dot_sub,dot_smul,h]
 grind

-- In the bordered scalar row c*x, known solution z and c*z=t imply the
-- exact Schur complement -s*t without any division by a nonunit.
theorem border_scalar_elim (c z x:List Int)(s t:Int)(ht:dot c z=t):
 dot c (sub x (smul s z)) - dot c x = -(s*t) := by
 rw[dot_sub,dot_smul,ht]
 grind

-- Acyclic predecessor-row recurrence fixes each next gate uniquely.
-- This models exact unit-diagonal forward substitution, not checking
-- the candidate's coefficients are actual gate values.
def run (steps:List (List Int→Int))(pre:List Int):List Int :=
 match steps with
 | []=>pre
 | f::fs=>run fs (pre++[f pre])

inductive Valid : List (List Int→Int) → List Int → List Int → Prop
 | nil (pre):Valid [] pre pre
 | cons {f fs pre out}:Valid fs (pre++[f pre]) out→Valid (f::fs) pre out

theorem run_unique (steps:List (List Int→Int))(pre out:List Int)
 (h:Valid steps pre out):out=run steps pre := by
 induction h with
 | nil=>rfl
 | cons _ ih=>exact ih

-- Exact product separates into row-owned and column-owned weights.
def weightR (e:Bool×Int):Int:=if e.1 then 1 else e.2
def weightC (e:Bool×Int):Int:=if e.1 then e.2 else 1

def iprod : List Int→Int
 | []=>1
 | x::xs=>x*iprod xs
theorem color_factor (L:List (Bool×Int)):
 iprod (L.map Prod.snd)=iprod (L.map weightR)*iprod (L.map weightC) := by
 induction L with
 | nil=>rfl
 | cons x xs ih=>
   rcases x with ⟨color,w⟩
   cases color <;> simp[iprod,weightR,weightC,ih,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem sum_mul_left (x:Int)(L:List Int):(L.map (fun y=>x*y)).sum=x*L.sum := by
 induction L with
 | nil=>simp
 | cons a as ih=>simp[ih,Int.mul_add]

theorem sum_append_int (a b:List Int):(a++b).sum=a.sum+b.sum := by
 induction a with
 | nil=>simp
 | cons x xs ih=>simp[ih,Int.add_assoc]

theorem cart_sum (A B:List Int):
 (A.flatMap (fun a=>B.map (fun b=>a*b))).sum=A.sum*B.sum := by
 induction A with
 | nil=>simp
 | cons a as ih=>simp[ih,sum_mul_left,Int.add_mul,sum_append_int]

-- Actual binary equality-chain recurrence (one bit state).
def eqFlag : List Bool→List Bool→Bool
 | [],[]=>true
 | a::as,b::bs=>(!(a^^b)) && eqFlag as bs
 | _,_=>false

theorem eqFlag_correct (a b:List Bool):eqFlag a b=true ↔ a=b := by
 induction a generalizing b with
 | nil=>cases b <;> simp[eqFlag]
 | cons x xs ih=>
    cases b with
    | nil=>simp[eqFlag]
    | cons y ys=>cases x <;> cases y <;> simp[eqFlag,ih]

#print axioms dot_smul
#print axioms dot_add
#print axioms dot_sub
#print axioms triangular_row_elim
#print axioms border_scalar_elim
#print axioms run_unique
#print axioms color_factor
#print axioms sum_mul_left
#print axioms cart_sum
#print axioms eqFlag_correct
end ATG.G2260
