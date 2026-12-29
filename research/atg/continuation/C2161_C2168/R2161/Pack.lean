namespace R2161
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVNamedPower
open ATG.BinaryPVSelect ATG.BinaryPVGrammarBits ATG.BinaryPVIteration ATG.BinaryPVCompare
open ATG.BinaryPVCut R2121 R2145 R2153
set_option maxHeartbeats 4000000
-- Inner recursion arguments: actual paid column carrier y, actual
-- prior degree prefix p, base b, numeric saturation T, marked accumulator
-- a, and explicit cap C shared with every outer/inner step.
def rowStep : Code 7 := .compose
  (.app appendCode ![.var 0,.app rowBitCode ![.var 2,.var 3,.var 4,len (.var 1)]])
def rowLoop : Code 6 := foldCode (.compose (.var 3)) rowStep (.compose (.var 5))
def rowPayload (p b T j : Nat) : Word :=
  (List.range j).map fun k=>decide (k=recurrence b T p.size)
theorem rowPayload_length (p b T j:Nat):(rowPayload p b T j).length=j:=by simp [rowPayload]
theorem rowPayload_succ (p b T j:Nat):rowPayload p b T (j+1)=
  rowPayload p b T j++[decide (j=recurrence b T p.size)]:=by simp [rowPayload,List.range_succ]
theorem rowStep_exact (z y p b T a C:Nat)(hT:1≤T):
    evalCode rowStep (push z (push y ![p,b,T,a,C]))=
      appendN z (bnum (decide (y.size=recurrence b T p.size))) := by
  unfold rowStep
  rw [evalCode,evalTerm,eval_vec2]
  have hh : evalTerm (.app rowBitCode ![.var 2,.var 3,.var 4,len (.var 1)]) (push z (push y ![p,b,T,a,C]))=evalCode rowBitCode ![p,b,T,y.size] := by
    rw [evalTerm]
    congr 1
    funext j
    have hj:j=0∨j=1∨j=2∨j=3:=by omega
    rcases hj with h|h|h|h <;> subst j <;> rfl
  rw [hh]
  change evalCode appendCode (push z (fun _=>evalCode rowBitCode ![p,b,T,y.size]))=_
  rw [appendCode_exact,rowBit_exact p b T y.size hT]
  unfold bnum
  by_cases h:y.size=recurrence b T p.size <;>simp [h]
theorem rowLoop_exact (p b T C N : Nat) (hT:1≤T)(hC:2*2^N≤C)
    (a:Word)(y:Nat)(hylen:a.length+y.size≤N):
    evalCode rowLoop (push y ![p,b,T,wordNum (a++[true]),C])=
      wordNum (a++rowPayload p b T y.size++[true]) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hy:y=0
    · subst y
      rw [rowLoop,foldZero]
      change capValue (wordNum (a++[true])) C=_
      rw [capValue_eq (Nat.le_trans (payloadCap a N (by simpa using hylen)) hC)]
      simp [rowPayload,Nat.size]
    · have hs:=R2137.sizeHalf y hy
      rw [rowLoop,foldRec _ _ _ _ _ hy]
      change capValue (evalCode rowStep (push (evalCode rowLoop (push (y/2) ![p,b,T,wordNum (a++[true]),C])) (push (y/2) ![p,b,T,wordNum (a++[true]),C]))) C=_
      rw [rowStep_exact _ _ _ _ _ _ _ hT,ih (y/2) (by omega) (by omega),appendMarked,hs,rowPayload_succ]
      simp only [List.append_assoc]
      apply capValue_eq
      have hh:=Nat.le_trans (payloadCap (a++rowPayload p b T (y/2).size++[decide ((y/2).size=recurrence b T p.size)]) N (by simp [rowPayload_length]; omega)) hC
      simpa [List.append_assoc] using hh

-- Outer recursion arguments q,b,y,T,C; q is actual degree row carrier.
def outerStep : Code 6 := .compose
  (.app rowLoop ![.var 3,.var 1,.var 2,.var 4,.var 0,.var 5])
def outerLoop : Code 5 := foldCode (.compose one) outerStep (.compose (.var 4))
def rows (b T width : Nat) : Nat → Word
  | 0=>[]
  | i+1=>rows b T width i++(List.range width).map (fun j=>decide (j=recurrence b T i))
theorem rows_length (b T width i:Nat):(rows b T width i).length=i*width:=by
  induction i with
  | zero=>simp [rows]
  | succ i ih=>simp [rows,ih,Nat.succ_mul]
theorem outerLoop_exact (b y T C N : Nat)(hT:1≤T)(hC:2*2^N≤C)
    (q:Nat)(hwidth:q.size*y.size≤N):
    evalCode outerLoop (push q ![b,y,T,C])=wordNum (rows b T y.size q.size++[true]) := by
  induction q using Nat.strongRecOn with
  | ind q ih=>
    by_cases hq:q=0
    · subst q
      rw [outerLoop,foldZero]
      change capValue 1 C=1
      have hp:0<2^N:=Nat.pow_pos (by decide)
      exact capValue_eq (by omega)
    · have hs:=R2137.sizeHalf q hq
      rw [outerLoop,foldRec _ _ _ _ _ hq]
      change capValue (evalCode outerStep (push (evalCode outerLoop (push (q/2) ![b,y,T,C])) (push (q/2) ![b,y,T,C]))) C=_
      have hh:(q/2).size*y.size≤N:=by
        rw [hs,Nat.succ_mul] at hwidth; omega
      rw [ih (q/2) (by omega) hh]
      have hov : ∀ a p, evalCode outerStep (push a (push p ![b,y,T,C]))=evalCode rowLoop (push y ![p,b,T,a,C]) := by
        intro a p
        unfold outerStep
        rw [evalCode,evalTerm]
        congr 1
        funext j
        have hj:j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
        rcases hj with h|h|h|h|h|h <;> subst j <;> rfl
      rw [hov]
      have hh2:(rows b T y.size (q/2).size).length+y.size≤N:=by
        rw [rows_length,←Nat.succ_mul]
        change ((q/2).size+1)*y.size≤N
        rw [←hs]
        exact hwidth
      rw [rowLoop_exact _ _ _ _ _ hT hC _ _ hh2,hs,rows]
      change capValue (wordNum (rows b T y.size (q/2).size++rowPayload (q/2) b T y.size++[true])) C=_
      have hlen : (rows b T y.size (q/2).size++rowPayload (q/2) b T y.size).length≤N := by
        rw [List.length_append,rowPayload_length]
        exact hh2
      rw [capValue_eq (Nat.le_trans (payloadCap _ N hlen) hC)]
      rfl

-- Explicit paid rectangle with one high marker. No binary magnitude
-- loop or uncapped b^d in the Code.
def packCode : Code 4 := .compose
  (.app outerLoop ![.var 0,.var 1,.var 2,.var 3,mul two (sh (.var 0) (.var 2))])
theorem packCode_exact (q b y T:Nat)(hT:1≤T):
    evalCode packCode ![q,b,y,T]=wordNum (rows b T y.size q.size++[true]) := by
  unfold packCode
  rw [evalCode,evalTerm]
  have hh : (fun j : Fin 5=>evalTerm ((![.var 0,.var 1,.var 2,.var 3,mul two (sh (.var 0) (.var 2))] : Fin 5→Term 4) j) ![q,b,y,T]) =
      push q ![b,y,T,2*2^(q.size*y.size)] := by
    funext j
    have hj:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
    rcases hj with h|h|h|h|h <;> subst j <;> rfl
  rw [hh]
  exact outerLoop_exact b y T (2*2^(q.size*y.size)) (q.size*y.size) hT (by omega) q (by omega)
theorem packCode_length (q b y T:Nat)(hT:1≤T):
    (evalCode packCode ![q,b,y,T]).size=q.size*y.size+1:=by
  rw [packCode_exact _ _ _ _ hT,markedSize,rows_length]
theorem packCode_word (q b y T:Nat)(hT:1≤T):
    numWord (evalCode packCode ![q,b,y,T])=rows b T y.size q.size++[true]:=by
  rw [packCode_exact _ _ _ _ hT]
  exact numericMarkedRoundtrip _

#print axioms rowStep_exact
#print axioms rowLoop_exact
#print axioms outerLoop_exact
#print axioms packCode_exact
#print axioms packCode_length
#print axioms packCode_word
end R2161
