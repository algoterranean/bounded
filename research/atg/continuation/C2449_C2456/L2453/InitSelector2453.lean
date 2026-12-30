import TMLocal2445
import ValuationLift
namespace ATG.PaperII.InitSelector2453
open PNP.TM PNP.Strings PNP.Complexity
open G2444 G2436 ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVProof
open ATG.NativeSharpCode2428 ATG.PaperII.TMLocal2445
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- All varying witness bits are strictly behind the doubled tuple prefix
and the separator. Right slot j sees raw position j+1. -/
def initPortNum (k B d inputLen f : Nat) : Nat :=
  let pos:=(f-rightBase k B)/4+1
  let start:=2*inputLen+2
  if rightBase k B≤f ∧ start≤pos ∧ pos<start+d then pos-start+1 else 0

theorem initPortNum_bound (k B d inputLen f : Nat) :
 initPortNum k B d inputLen f<d+1 := by
 unfold initPortNum
 dsimp only
 split <;> omega

def initPositionTerm {n} (k : Nat) (B f : Term n) : Term n :=
 succ (divTerm (subTerm f (add (numTerm (k+6)) (mul (numTerm 4) B))) (numTerm 4))

def rightBaseTerm {n} (k : Nat) (B : Term n) : Term n :=
 add (numTerm (k+6)) (mul (numTerm 4) B)

theorem rightBaseTerm_exact {n} (k : Nat) (B : Term n) (x : Args n) :
 evalTerm (rightBaseTerm k B) x=rightBase k (evalTerm B x) := by
 change evalTerm (numTerm (k+6)) x + evalTerm (numTerm 4) x * evalTerm B x = _
 rw [numTerm_exact,numTerm_exact]; rfl

theorem initPositionTerm_exact {n} (k : Nat) (B f : Term n) (x : Args n) :
 evalTerm (initPositionTerm k B f) x=(evalTerm f x-rightBase k (evalTerm B x))/4+1 := by
 change evalTerm (divTerm (subTerm f (rightBaseTerm k B)) (numTerm 4)) x+1 = _
 rw [divTerm_exact,subTerm_exact,rightBaseTerm_exact,numTerm_exact]

/-- The selectors are intrinsic formed terms. -/
def initPortTerm {n} (k : Nat) (B d inputLen f : Term n) : Term n :=
 let pos:=initPositionTerm k B f
 let start:=add (mul two inputLen) (numTerm 2)
 chooseT (ltT f (rightBaseTerm k B)) z
   (chooseT (ltT pos start) z
     (chooseT (ltT pos (add start d)) (succ (subTerm pos start)) z))

theorem initPortTerm_exact {n} (k : Nat) (B d inputLen f : Term n) (x : Args n) :
 evalTerm (initPortTerm k B d inputLen f) x =
 initPortNum k (evalTerm B x) (evalTerm d x) (evalTerm inputLen x) (evalTerm f x) := by
 let pos:=initPositionTerm k B f
 let start:=add (mul two inputLen) (numTerm 2)
 have hs:evalTerm start x=2*evalTerm inputLen x+2 := by
   change 2*evalTerm inputLen x+evalTerm (numTerm 2) x=_
   rw [numTerm_exact]
 change evalTerm (chooseT (ltT f (rightBaseTerm k B)) z
   (chooseT (ltT pos start) z (chooseT (ltT pos (add start d)) (succ (subTerm pos start)) z))) x=_
 rw [chooseTerm_exact,lt_exact,rightBaseTerm_exact]
 by_cases h:evalTerm f x<rightBase k (evalTerm B x)
 · rw [(boolNum_true _).mpr h,if_neg (by decide)]
   change 0=_
   simp [initPortNum,show ¬rightBase k (evalTerm B x)≤evalTerm f x by omega]
 · rw [(boolNum_false _).mpr h,if_pos rfl,chooseTerm_exact,lt_exact]
   by_cases h1:evalTerm pos x<evalTerm start x
   · rw [(boolNum_true _).mpr h1,if_neg (by decide)]
     rw [initPositionTerm_exact] at h1
     rw [hs] at h1
     change 0=_
     simp [initPortNum,show ¬2*evalTerm inputLen x+2≤(evalTerm f x-rightBase k (evalTerm B x))/4+1 by omega]
   · rw [(boolNum_false _).mpr h1,if_pos rfl,chooseTerm_exact,lt_exact]
     change (if boolNum (evalTerm pos x<evalTerm start x+evalTerm d x)=0 then 0 else evalTerm (subTerm pos start) x+1)=_
     rw [subTerm_exact,initPositionTerm_exact,hs]
     rw [initPositionTerm_exact,hs] at h1
     have hh:rightBase k (evalTerm B x)≤evalTerm f x:=by omega
     have hh1:2*evalTerm inputLen x+2≤(evalTerm f x-rightBase k (evalTerm B x))/4+1:=by omega
     by_cases h2:(evalTerm f x-rightBase k (evalTerm B x))/4+1<2*evalTerm inputLen x+2+evalTerm d x <;> simp [initPortNum,hh,hh1,boolNum_if,h2]
#print axioms initPortTerm_exact
def syntheticCert (d port : Nat) (b : Bool) : BitString :=
 List.ofFn (fun i : Fin d => b && decide (i.val+1=port))

def syntheticTerm {n} (clock port : Term n) (b : Bool) : Term n :=
 markedTerm (.compose (ltT (.var 0) (len (liftTerm clock))))
   (.compose (if b then eqT (succ (.var 0)) (liftTerm port) else z)) clock

theorem syntheticTerm_exact {n} (clock port : Term n) (b : Bool) (x : Args n) :
 evalTerm (syntheticTerm clock port b) x =
 markNum (syntheticCert (evalTerm clock x).size (evalTerm port x) b) := by
 rw [←mark_eq]
 unfold syntheticTerm
 apply marked_word_output
 · simp [syntheticCert,G2428.size_bits]
 · intro j hj
   have hj':j<(evalTerm clock x).size:=by simpa [syntheticCert] using hj
   change evalTerm (ltT (.var 0) (len (liftTerm clock))) (push j x)≠0
   rw [lt_exact]
   change boolNum (j<(evalTerm (liftTerm clock) (push j x)).size)≠0
   rw [lift_exact,(boolNum_true _).mpr hj']
   decide
 · intro j hj hcap
   have hj':¬j<(evalTerm clock x).size:=by simpa [syntheticCert] using hj
   change evalTerm (ltT (.var 0) (len (liftTerm clock))) (push j x)=0
   rw [lt_exact]
   change boolNum (j<(evalTerm (liftTerm clock) (push j x)).size)=0
   rw [lift_exact,(boolNum_false _).mpr hj']
 · intro j hj
   have hj':j<(evalTerm clock x).size:=by simpa [syntheticCert] using hj
   change evalTerm (if b then eqT (succ (.var 0)) (liftTerm port) else z) (push j x)≠0 ↔ _
   rw [show (syntheticCert (evalTerm clock x).size (evalTerm port x) b)[j]?.getD false =
      (b && decide (j+1=evalTerm port x)) by
        rw [List.getElem?_eq_getElem (by simpa [syntheticCert] using hj'), Option.getD_some]
        simp [syntheticCert]]
   cases b
   · simp; rfl
   · simp only [if_true,Bool.true_and]
     rw [eqT_value,lift_exact]
     change (if j+1=evalTerm port x then 1 else 0)≠0 ↔ _
     by_cases h:j+1=evalTerm port x <;>simp [h]

/-- Exact formed initialization sign, scheduling zero actual TM steps.
Only the selected raw certificate bit is varied for this row. -/
def initBitTerm {n k} (tm : TM k) (time : Polynomial)
    (tuple clock B f : Term n) (b : Bool) : Term n :=
 let p:=initPortTerm k B (len clock) (len (wordClock tuple)) f
 let raw:=pairT tuple (syntheticTerm clock p b)
 rowBit tm time raw z B f

theorem initBitTerm_exact {n k} (tm : TM k) (time : Polynomial)
    (tuple clock B f : Term n) (b : Bool) (x : Args n) (s : BitString)
    (hs:evalTerm tuple x=markNum s) :
 evalTerm (initBitTerm tm time tuple clock B f b) x=boolNum
   (rowTruth (evalTerm B x) (initConfig tm (encodeSD s
     (syntheticCert (evalTerm clock x).size
       (initPortNum k (evalTerm B x) (evalTerm clock x).size s.length (evalTerm f x)) b)))
        (evalTerm f x)) := by
 let p:=initPortTerm k B (len clock) (len (wordClock tuple)) f
 let raw:=pairT tuple (syntheticTerm clock p b)
 have hp:evalTerm p x=initPortNum k (evalTerm B x) (evalTerm clock x).size s.length (evalTerm f x) := by
   rw [initPortTerm_exact]
   change initPortNum k (evalTerm B x) (evalTerm clock x).size (evalTerm (wordClock tuple) x).size (evalTerm f x)=_
   rw [wordClock_exact _ _ _ hs]
 have hr:evalTerm raw x=markNum (encodeSD s (syntheticCert (evalTerm clock x).size (evalTerm p x) b)) :=
   pairT_exact _ _ _ _ _ hs (syntheticTerm_exact clock p b x)
 change evalTerm (rowBit tm time raw z B f) x=_
 rw [rowBit_exact _ _ _ _ _ _ _ _ hr (by change 0≤_;omega),hp]
 rfl
#print axioms syntheticTerm_exact
#print axioms initBitTerm_exact
end
end ATG.PaperII.InitSelector2453
