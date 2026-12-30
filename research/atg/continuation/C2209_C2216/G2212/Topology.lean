import Std
namespace ATG.G2212
def fixed (H : α → α) (x : α) : Prop := H x = x

theorem gauge_iff (P Q H : α → α) (Qinv : α → α)
 (left : ∀x,Qinv (Q x)=x) (right : ∀x,Q (Qinv x)=x) (x:α):
 Q x=H (P x) ↔ fixed (Qinv ∘ H ∘ P) x := by
 constructor
 · intro h
   unfold fixed Function.comp
   rw[←h,left]
 · intro h
   unfold fixed Function.comp at h
   exact (congrArg Q h).symm.trans (right _)

theorem edge_transport (P Q H : α → α) (x : α)
 (h : Q x=H (P x)) : H (P x)=Q x := h.symm

def joint (Hs : List (α → α)) (x:α) : Prop := ∀ H∈Hs,fixed H x
theorem joint_cons (H : α → α) (Hs : List (α → α)) (x:α) :
 joint (H::Hs) x ↔ fixed H x ∧ joint Hs x := by
 unfold joint
 simp [or_imp,forall_and]

def projector [DecidableEq α] (Hs : List (α → α)) (x:α) : Nat :=
 match Hs with
 | []=>1
 | H::rest => (if H x=x then 1 else 0)*projector rest x

theorem projector_exact [DecidableEq α] (Hs : List (α → α)) (x:α):
 projector Hs x=1 ↔ joint Hs x := by
 induction Hs with
 | nil => simp[projector,joint]
 | cons H Hs ih =>
   rw[projector,joint_cons]
   by_cases h : H x=x
   · simp[fixed,h,ih]
   · simp[fixed,h]

def shear (z:Bool×Bool):Bool×Bool := (Bool.xor z.1 z.2,z.2)
def shiftedShear (z:Bool×Bool):Bool×Bool := (Bool.xor (Bool.xor z.1 z.2) true,z.2)
theorem shear_fixed (x y:Bool):fixed shear (x,y) ↔ y=false := by
 cases x <;> cases y <;> simp[fixed,shear]
theorem shifted_fixed (x y:Bool):fixed shiftedShear (x,y) ↔ y=true := by
 cases x <;> cases y <;> simp[fixed,shiftedShear]
theorem disjoint_holonomies (x y:Bool):projector [shear,shiftedShear] (x,y)=0 := by
 cases x <;> cases y <;> decide

def xors : List Bool → Bool
 | []=>false
 | b::bs => Bool.xor b (xors bs)
def bitDot : List Bool → List Bool → Bool
 | a::as,b::bs => Bool.xor (a && b) (bitDot as bs)
 | _,_ => false
def rowAdd : List Bool → List Bool → List Bool
 | a::as,b::bs => Bool.xor a b :: rowAdd as bs
 | as,[] => as
 | [],bs => bs

theorem rowAdd_dot (a b x:List Bool) :
 bitDot (rowAdd a b) x=Bool.xor (bitDot a x) (bitDot b x) := by
 induction a generalizing b x with
 | nil => cases x <;> cases b <;> simp[rowAdd,bitDot]
 | cons ah atl ih =>
   cases b with
   | nil => cases x <;> simp[rowAdd,bitDot]
   | cons bh bt =>
     cases x with
     | nil => simp[rowAdd,bitDot]
     | cons xh xt =>
       simp only[rowAdd,bitDot,ih]
       cases ah <;> cases bh <;> cases xh <;> cases (bitDot atl xt) <;> cases (bitDot bt xt) <;> decide

def addEq (a b:List Bool × Bool) : List Bool × Bool :=
 (rowAdd a.1 b.1,Bool.xor a.2 b.2)
def checkEq (x:List Bool) (r:List Bool × Bool) : Prop := bitDot r.1 x = r.2

theorem addEq_sound (a b:List Bool × Bool) (x:List Bool)
 (ha:checkEq x a) (hb:checkEq x b):checkEq x (addEq a b) := by
 unfold checkEq addEq at *
 rw[rowAdd_dot,ha,hb]

def sumEq (rows:List (List Bool × Bool)) : List Bool × Bool :=
 match rows with
 | [] => ([],false)
 | r::rs => addEq r (sumEq rs)

theorem sumEq_sound (rows:List (List Bool × Bool)) (x:List Bool)
 (h:∀r∈rows,checkEq x r):checkEq x (sumEq rows) := by
 induction rows with
 | nil => simp[sumEq,checkEq,bitDot]
 | cons r rs ih =>
   exact addEq_sound r (sumEq rs) x (h r (by simp)) (ih (fun a ha=>h a (by simp[ha])))

theorem zero_dot (m:Nat) (x:List Bool):bitDot (List.replicate m false) x=false := by
 induction m generalizing x with
 | zero => simp[bitDot]
 | succ n ih => cases x <;> simp[List.replicate_succ,bitDot,ih]

theorem contradiction_sound (rows:List (List Bool × Bool)) (m:Nat) (x:List Bool)
 (hc:sumEq rows=(List.replicate m false,true)):
 ¬(∀r∈rows,checkEq x r) := by
 intro h
 have hs:=sumEq_sound rows x h
 rw[hc] at hs
 change bitDot (List.replicate m false) x=true at hs
 rw[zero_dot] at hs
 contradiction

theorem subset_certificate (all chosen:List (List Bool × Bool)) (m:Nat) (x:List Bool)
 (hsub:∀r∈chosen,r∈all)
 (hc:sumEq chosen=(List.replicate m false,true)):
 ¬(∀r∈all,checkEq x r) := by
 intro h
 exact contradiction_sound chosen m x hc (fun r hr=>h r (hsub r hr))

#print axioms gauge_iff
#print axioms edge_transport
#print axioms joint_cons
#print axioms projector_exact
#print axioms shear_fixed
#print axioms shifted_fixed
#print axioms disjoint_holonomies
#print axioms rowAdd_dot
#print axioms addEq_sound
#print axioms sumEq_sound
#print axioms zero_dot
#print axioms contradiction_sound
#print axioms subset_certificate
end ATG.G2212
