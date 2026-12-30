import FormedReceipt
namespace ATG.G2036
open ATG.BinaryPVFormation
noncomputable section
def memoArgs {n : Nat} (f : Fin n→Nat) : Fin n→Nat :=
 let v := Vector.ofFn f
 fun i => v.get i

theorem memoArgs_eq {n : Nat} (f : Fin n→Nat) : memoArgs f=f := by
 funext i
 unfold memoArgs
 change (Vector.ofFn f)[i.val]=_
 exact Vector.getElem_ofFn i.isLt

mutual
def fastCode : {n:Nat}→Code n→Args n→Nat
  | _,.zero,_=>0
  | _,.succ,x=>x 0+1
  | _,.add,x=>x 0+x 1
  | _,.mul,x=>x 0*x 1
  | _,.len,x=>(x 0).size
  | _,.msp,x=>ATG.BinaryPVCut.msp (x 0) (x 1)
  | _,.smash,x=>ATG.BinaryPVCut.smash (x 0) (x 1)
  | _,.compose t,x=>fastTerm t x
  | _,.notation g h0 h1 b,x=>recValue (fastCode g) (fastCode h0) (fastCode h1) (fastCode b) (tail x) (x 0)
def fastTerm : {n:Nat}→Term n→Args n→Nat
  | _,.var j,x=>x j
  | _,.app f t,x=>fastCode f (memoArgs (fun j=>fastTerm (t j) x))
end
mutual
theorem fastCode_eq : {n:Nat}→(c:Code n)→(x:Args n)→fastCode c x=evalCode c x
  | _,.zero,_=>rfl
  | _,.succ,_=>rfl
  | _,.add,_=>rfl
  | _,.mul,_=>rfl
  | _,.len,_=>rfl
  | _,.msp,_=>rfl
  | _,.smash,_=>rfl
  | _,.compose t,x=>fastTerm_eq t x
  | _,.notation g h0 h1 b,x=>by
    change recValue (fastCode g) (fastCode h0) (fastCode h1) (fastCode b) (tail x) (x 0)
      = recValue (evalCode g) (evalCode h0) (evalCode h1) (evalCode b) (tail x) (x 0)
    rw [show fastCode g=evalCode g from funext (fastCode_eq g),
        show fastCode h0=evalCode h0 from funext (fastCode_eq h0),
        show fastCode h1=evalCode h1 from funext (fastCode_eq h1),
        show fastCode b=evalCode b from funext (fastCode_eq b)]
theorem fastTerm_eq : {n:Nat}→(t:Term n)→(x:Args n)→fastTerm t x=evalTerm t x
  | _,.var j,x=>rfl
  | _,.app f t,x=>by
    change fastCode f (memoArgs (fun j=>fastTerm (t j) x))=evalCode f (fun j=>evalTerm (t j) x)
    rw [memoArgs_eq,fastCode_eq]
    congr 1
    funext i
    exact fastTerm_eq (t i) x
end
#print axioms memoArgs_eq
#print axioms fastCode_eq
#print axioms fastTerm_eq
end
end ATG.G2036
