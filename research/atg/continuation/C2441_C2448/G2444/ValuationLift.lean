import RowQuery
namespace G2444
open G2436 ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVProof
open ATG.NativeSharpCode2428 PNP.TM PNP.Strings PNP.Complexity
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def paddedBits (d w : Nat) : BitString := w.bits++List.replicate (d-w.bits.length) false

theorem decode_zeros (k : Nat) : decodeBits (List.replicate k false)=0 := by
 induction k with
 | zero=>rfl
 | succ k ih=>simp [List.replicate_succ,decodeBits,ih]
theorem decode_append_zeros (s : List Bool) (k : Nat) :
 decodeBits (s++List.replicate k false)=decodeBits s := by
 induction s with
 | nil=>simpa [decodeBits] using decode_zeros k
 | cons b r ih=>simp [decodeBits,ih]
theorem paddedBits_length (d w : Nat) (h : w.size≤d) : (paddedBits d w).length=d := by
 rw [←Nat.size_eq_bits_len] at h
 simp [paddedBits]
 omega
theorem paddedBits_decode (d w : Nat) : decodeBits (paddedBits d w)=w := by
 rw [paddedBits,decode_append_zeros,decode_bits]
theorem paddedBits_mark (d w : Nat) (h : w.size≤d) : markNum (paddedBits d w)=2^d+w := by
 rw [←mark_eq,markedWord,paddedBits_length d w h,paddedBits_decode]

def fixedCert {n} (width : Polynomial) : Term (n+1) :=
 add (powTerm two (liftTerm (certClock width))) (.var 0)
theorem fixedCert_exact {n} (width : Polynomial) (x : Args n) (w : Nat)
 (h : w.size≤width.eval (rawTuple x).length) :
 evalTerm (fixedCert width) (push w x)=markNum (paddedBits (width.eval (rawTuple x).length) w) := by
 rw [paddedBits_mark _ _ h]
 change evalTerm (powTerm two (liftTerm (certClock width))) (push w x)+w=_
 rw [powTerm_exact,lift_exact,←G2428.size_bits,certClock_exact]
 rfl

def fixedInput {n} (width : Polynomial) : Term (n+1) :=
 pairT (liftTerm (tupleMark n)) (fixedCert width)
theorem fixedInput_exact {n} (width : Polynomial) (x : Args n) (w : Nat)
 (h : w.size≤width.eval (rawTuple x).length) :
 evalTerm (fixedInput width) (push w x)=
 markNum (encodeSD (rawTuple x) (paddedBits (width.eval (rawTuple x).length) w)) := by
 apply pairT_exact
 · rw [lift_exact,tupleMark_exact]
 · exact fixedCert_exact width x w h

/-- Formed capacity and total physical valuation clock; k is the machine
state count, B=input.length+T+1, F=k+6+8B. -/
def BClock {n} (width time : Polynomial) : Term (n+1) :=
 addClock (addClock (wordClock (fixedInput width)) (markedTime time (fixedInput width))) one
def FClock {n} (k : Nat) (width time : Polynomial) : Term (n+1) :=
 addClock (cClock (k+6)) (mulClock (cClock 8) (BClock width time))
def valuationClock {n} (k : Nat) (width time : Polynomial) : Term (n+1) :=
 addClock (addClock (liftTerm (certClock width)) one)
   (mulClock (addClock (markedTime time (fixedInput width)) one) (FClock k width time))

theorem BClock_exact {n} (width time : Polynomial) (x : Args n) (w : Nat)
 (h : w.size≤width.eval (rawTuple x).length) :
 let raw:=encodeSD (rawTuple x) (paddedBits (width.eval (rawTuple x).length) w)
 (evalTerm (BClock width time) (push w x)).size=raw.length+time.eval raw.length+1 := by
 dsimp only
 rw [BClock,addClock_exact,addClock_exact,markedTime,polyClock_exact,
     wordClock_exact _ _ _ (fixedInput_exact width x w h)]
 have e:(evalTerm (one:Term (n+1)) (push w x)).size=1:=Nat.size_one
 rw [e]
theorem FClock_exact {n} (k : Nat) (width time : Polynomial) (x : Args n) (w : Nat)
 (h : w.size≤width.eval (rawTuple x).length) :
 let raw:=encodeSD (rawTuple x) (paddedBits (width.eval (rawTuple x).length) w)
 (evalTerm (FClock k width time) (push w x)).size=rowWidth k (raw.length+time.eval raw.length+1) := by
 dsimp only
 rw [FClock,addClock_exact,cClock_exact,mulClock_exact,cClock_exact,BClock_exact width time x w h]
 rfl

theorem valuationClock_exact {n} (k : Nat) (width time : Polynomial) (x : Args n) (w : Nat)
 (h : w.size≤width.eval (rawTuple x).length) :
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 (evalTerm (valuationClock k width time) (push w x)).size=d+1+(T+1)*rowWidth k B := by
 dsimp only
 rw [valuationClock,addClock_exact,addClock_exact,lift_exact,certClock_exact,
     mulClock_exact,addClock_exact,markedTime,polyClock_exact,
     wordClock_exact _ _ _ (fixedInput_exact width x w h),FClock_exact k width time x w h]
 have e:(evalTerm (one:Term (n+1)) (push w x)).size=1:=Nat.size_one
 rw [e]

/-- Actual marked valuation's bit at global variable i: true chart,
numeric fixed-width witness, then indexed local configuration rows. -/
def valuationBit {n k} (tm : TM k) (width time : Polynomial) : Term (n+2) :=
 let i : Term (n+2) := .var 0
 let d := len (liftTerm (liftTerm (certClock width)))
 let after := succ d
 let idx : Term (n+2) := subTerm i after
 let F : Term (n+2) := len (liftTerm (FClock k width time))
 let B := len (liftTerm (BClock width time))
 let raw := liftTerm (fixedInput width)
 chooseT (eqT i z) one
   (chooseT (ltT i after)
     (modTerm (ms (.var 1) (subTerm i one)) two)
     (rowBit tm time raw (divTerm idx F) B (modTerm idx F)))

def valuationTruth {k} (tm : TM k) (raw : BitString) (d _T B w i : Nat) : Prop :=
 if i=0 then True
 else if i<d+1 then (w / 2^(i-1))%2=1
 else
   let j:=(i-(d+1))/rowWidth k B
   let col:=(i-(d+1))%rowWidth k B
   rowTruth B (steps tm (initConfig tm raw) j) col

theorem valuationBit_exact {n k} (tm : TM k) (width time : Polynomial)
 (x : Args n) (w i : Nat) (h : w.size≤width.eval (rawTuple x).length)
 (hi : i<(evalTerm (valuationClock k width time) (push w x)).size) :
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 evalTerm (valuationBit tm width time) (push i (push w x))=boolNum
   (valuationTruth tm raw d T B w i) := by
 dsimp only
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 let args:=push i (push w x)
 have hD : evalTerm (len (liftTerm (liftTerm (certClock width)))) args=d := by
   change (evalTerm (liftTerm (liftTerm (certClock width))) args).size=_
   rw [lift_exact,lift_exact,certClock_exact]
 have hF : evalTerm (len (liftTerm (FClock k width time))) args=rowWidth k B := by
   change (evalTerm (liftTerm (FClock k width time)) args).size=_
   rw [lift_exact,FClock_exact k width time x w h]
 have hB : evalTerm (len (liftTerm (BClock width time))) args=B := by
   change (evalTerm (liftTerm (BClock width time)) args).size=_
   rw [lift_exact,BClock_exact width time x w h]
 have hRaw:evalTerm (liftTerm (fixedInput width)) args=markNum raw := by
   rw [lift_exact,fixedInput_exact width x w h]
 have hcount:i<d+1+(T+1)*rowWidth k B := by simpa [d,raw,T,B,valuationClock_exact k width time x w h] using hi
 unfold valuationBit
 change evalTerm (chooseT (eqT (.var 0) z) one _) args=_
 rw [chooseTerm_exact,eqT_value]
 change (if (if i=0 then 1 else 0)=0 then _ else 1)=_
 by_cases h0:i=0
 · simp [h0,valuationTruth,boolNum_if]
 · simp only [h0,if_false,if_true]
   rw [chooseTerm_exact,lt_exact]
   have hd1 : evalTerm (succ (len (liftTerm (liftTerm (certClock width))))) args=d+1 := by
     change evalTerm (len (liftTerm (liftTerm (certClock width)))) args+1=_
     rw [hD]
   rw [hd1]
   change (if boolNum (i<d+1)=0 then _ else _)=_
   by_cases h1:i<d+1
   · rw [(boolNum_true _).mpr h1,if_neg (by decide)]
     rw [modTerm_exact]
     change (w/2^evalTerm (subTerm (.var 0) one) args)%2=_
     rw [subTerm_exact]
     change w/2^(i-1)%2=_
     have h1':i<width.eval (rawTuple x).length+1:=h1
     simp only [valuationTruth,h0,h1',if_false,if_true,boolNum_if]
     have hmod:=Nat.mod_two_eq_zero_or_one (w/2^(i-1))
     rcases hmod with he|he <;>simp [he]
   · rw [(boolNum_false _).mpr h1,if_pos rfl]
     let idx : Term (n+2) := subTerm (.var 0) (succ (len (liftTerm (liftTerm (certClock width)))))
     let F : Term (n+2) := len (liftTerm (FClock k width time))
     have hj : evalTerm (divTerm idx F) args≤time.eval raw.length := by
       rw [divTerm_exact,subTerm_exact,hd1,hF]
       change (i-(d+1))/rowWidth k B≤T
       have hpos : 0<rowWidth k B := by simp [rowWidth]
       apply Nat.lt_succ_iff.mp
       apply (Nat.div_lt_iff_lt_mul hpos).mpr
       change i-(d+1)<(T+1)*rowWidth k B
       omega
     rw [rowBit_exact tm time _ _ _ _ args raw hRaw hj,divTerm_exact,modTerm_exact,subTerm_exact,hd1,hF,hB]
     have h1':¬i<width.eval (rawTuple x).length+1:=h1
     simp only [valuationTruth,h0,h1',if_false]
     rfl

/-- Actual marked complete valuation word, computed by formed bit queries
and the formed valuation clock. This construction needs no independent
P machine for gate-valuation extension. -/
def valuationTerm {n k} (tm : TM k) (width time : Polynomial) : Term (n+1) :=
 markedTerm (.compose (ltT (.var 0) (len (liftTerm (valuationClock k width time)))))
   (.compose (valuationBit tm width time)) (valuationClock k width time)

theorem valuationTerm_exact {n k} (tm : TM k) (width time : Polynomial)
 (x : Args n) (w : Nat) (h : w.size≤width.eval (rawTuple x).length) :
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 let L:=d+1+(T+1)*rowWidth k B
 evalTerm (valuationTerm tm width time) (push w x)=
   2^L+bitPayload (fun i=>decide (valuationTruth tm raw d T B w i)) L := by
 dsimp only
 let clock : Term (n+1):=valuationClock k width time
 let args:=push w x
 let L:=(evalTerm clock args).size
 have hcap : G2420.bits (evalTerm clock args)=L := (G2428.size_bits _).symm
 have hlen:=valuationClock_exact k width time x w h
 change evalTerm (markedTerm _ _ clock) args=_
 rw [←hlen]
 apply marked_output_exact _ _ clock args L (by rw [hcap])
 · intro i hi
   change evalTerm (ltT (.var 0) (len (liftTerm clock))) (push i args)≠0
   rw [lt_exact]
   change boolNum (i<(evalTerm (liftTerm clock) (push i args)).size)≠0
   rw [lift_exact]
   rw [(boolNum_true _).mpr hi]
   decide
 · intro i hi hi'
   exact False.elim ((Nat.not_lt_of_ge hi) (by rwa [hcap] at hi'))
 · intro i hi
   change evalTerm (valuationBit tm width time) (push i args)≠0 ↔ _
   rw [valuationBit_exact tm width time x w i h hi]
   simp [boolNum_if]

#print axioms fixedInput_exact
#print axioms valuationClock_exact
#print axioms valuationBit_exact
#print axioms valuationTerm_exact
end
end G2444
