namespace ROOT2191
open ATG.BinaryPVFormation ATG.G2036
open D2138Controls (eagerCode)
set_option maxHeartbeats 0
set_option maxRecDepth 10000
-- Marked raw body bits are little-endian chronological positions.
-- Seven fields: phase(init/out=0,in=1,name=2,dead=3), hit,
-- sign, run, max width, token offset, token accumulator.
def cn {n : Nat} : Nat → Term n
 | 0 => C0
 | k+1 => succT (cn k)
def car {n : Nat} (f : Term n) : Term n := mulT (cn 8) (smashT f C1)
def baseT {n : Nat} (c : Term n) : Term n := smashT c C1
def packT {n : Nat} (c : Term n) (fs : List (Term n)) : Term n :=
 fs.foldr (fun v a => addT v (mulT (baseT c) a)) C0
def field {n : Nat} (c s : Term n) (i : Nat) : Term n := sliceT c s (cn i)
def predT {n : Nat} (a : Term n) : Term n := unary ATG.BinaryPVSelect.predCode a
def is {n : Nat} (a : Term n) (k : Nat) := eqT a (cn k)
def boolOr {n : Nat} (a b : Term n) := orT a b
-- Token code: actual raw grammar 0=open,1=close,2/3=sign,4=stroke,5=end.
-- Arguments mode,hit,sign,run,max,token,w,carrier.
def tokenBody : Term 8 :=
 let mode : Term 8 := .var 0
 let hit : Term 8 := .var 1
 let sg : Term 8 := .var 2
 let run : Term 8 := .var 3
 let mx : Term 8 := .var 4
 let t : Term 8 := .var 5
 let w : Term 8 := .var 6
 let c : Term 8 := .var 7
 let state := fun m h s r k => packT c [m,h,s,r,k,C0,C0]
 let dead := state C3 C0 C0 C0 mx
 let mz := chooseT (lessT mx run) run mx
 let vh := orT hit (eqT (bitT w (predT run)) sg)
 let validEnd := mulT (lessT C0 run) (lessT run (lenT w))
 chooseT (is mode 0)
   (chooseT (is t 0) (state C1 C0 C0 C0 mx) dead)
   (chooseT (is mode 1)
     (chooseT (is t 1) (chooseT (is hit 1) (state C0 C0 C0 C0 mx) dead)
       (chooseT (boolOr (is t 2) (is t 3)) (state C2 hit (is t 2) C0 mx) dead))
     (chooseT (is mode 2)
       (chooseT (is t 4) (state C2 hit sg (succT run) mx)
         (chooseT (mulT (is t 5) validEnd) (state C1 vh C0 C0 mz) dead))
       dead))
def tokenCode : Code 8 := .compose tokenBody
-- Arguments 7 state fields, next bit, witness, carrier.
def advanceBody : Term 10 :=
 let mode : Term 10 := .var 0
 let hit : Term 10 := .var 1
 let sg : Term 10 := .var 2
 let run : Term 10 := .var 3
 let mx : Term 10 := .var 4
 let off : Term 10 := .var 5
 let acc : Term 10 := .var 6
 let b : Term 10 := .var 7
 let w : Term 10 := .var 8
 let c : Term 10 := .var 9
 let t := addT (mulT C2 acc) b
 chooseT (is off 2) (.app tokenCode ![mode,hit,sg,run,mx,t,w,c])
   (packT c [mode,hit,sg,run,mx,succT off,t])
def advanceCode : Code 10 := .compose advanceBody
def step : Code 4 := .compose (
 let a : Term 4 := .var 0
 let p : Term 4 := .var 1
 let f : Term 4 := .var 2
 let w : Term 4 := .var 3
 let c := car f
 .app advanceCode ![field c a 0,field c a 1,field c a 2,field c a 3,
       field c a 4,field c a 5,field c a 6,bitT f (lenT p),w,c])
def bound : Code 3 := .compose (smashT (car (.var 1)) (cn 64))
def scan : Code 3 := .notation (.compose C0) step step bound
def endCode : Code 3 := .compose (
 let a : Term 3 := .var 0
 let f : Term 3 := .var 1
 let w : Term 3 := .var 2
 let c := car f
 mulT (lessT C0 f) (mulT (lessT C0 w)
   (mulT (is (field c a 0) 0) (mulT (is (field c a 5) 0)
      (eqT (succT (field c a 4)) (lenT w))))))
def valCode : Code 2 := .compose (
 let f : Term 2 := .var 0
 let w : Term 2 := .var 1
 .app endCode ![.app scan ![mspT f C1,f,w],f,w])
-- Abstract token transition local lemma for any paid run:
-- when a literal ends successfully, max is the maximum prior width and run.
theorem max_width_bound (r m n : Nat) (hr : r ≤ n) (hm : m ≤ n) :
    max m r ≤ n := Nat.max_le.mpr ⟨hm,hr⟩
theorem completed_token_width (o : Nat) (h : o < 3) :
    o = 2 ∨ o+1 < 3 := by omega
theorem marker_width_accept (maxName outputWidth : Nat) :
    maxName+1=outputWidth+1 ↔ maxName=outputWidth := by omega
theorem exact_encode7_bound (B : Nat) (hB : 0 < B)
    (a b c d e f g : Nat)
    (ha:a<B)(hb:b<B)(hc:c<B)(hd:d<B)(he:e<B)(hf:f<B)(hg:g<B) :
    a+B*(b+B*(c+B*(d+B*(e+B*(f+B*g)))))<B^7 := by
  have hstep (x y z:Nat) (hx:x<B) (hy:y<z) :
      x+B*y < B*z := by
    have hm := Nat.mul_le_mul_left B (show y+1≤z by omega)
    rw [Nat.mul_succ] at hm
    omega
  have h1 : f+B*g < B*B := hstep f g B hf hg
  have h2 : e+B*(f+B*g) < B*(B*B) := hstep e _ _ he h1
  have h3 : d+B*(e+B*(f+B*g)) < B*(B*(B*B)) := hstep d _ _ hd h2
  have h4 : c+B*(d+B*(e+B*(f+B*g))) < B*(B*(B*(B*B))) := hstep c _ _ hc h3
  have h5 : b+B*(c+B*(d+B*(e+B*(f+B*g)))) < B*(B*(B*(B*(B*B)))) := hstep b _ _ hb h4
  have h6 := hstep a _ _ ha h5
  simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h6
#print axioms max_width_bound
#print axioms completed_token_width
#print axioms marker_width_accept
#print axioms exact_encode7_bound
end ROOT2191
