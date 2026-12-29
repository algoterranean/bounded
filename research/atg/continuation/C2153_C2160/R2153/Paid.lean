namespace R2153
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVNamedPower
open ATG.BinaryPVSelect ATG.BinaryPVGrammarBits ATG.BinaryPVIteration ATG.BinaryPVCompare
open ATG.BinaryPVCut
set_option maxHeartbeats 2000000

theorem not_exact (x:Nat):evalCode notCode (fun _=>x)=if x=0 then 1 else 0:=by
  unfold notCode
  rw [evalCode,recValue]
  by_cases h:x=0
  · simp [h,capValue,evalCode,evalTerm,one,succ,z]
  · simp [h,capValue,evalCode,evalTerm,one,succ,z]

theorem choose_exact (s a b:Nat):evalCode chooseCode ![s,a,b]=if s=0 then b else a:=by
  unfold chooseCode
  rw [evalCode,recValue]
  by_cases h:s=0
  · rw [dif_pos (show (![s,a,b]:Args 3) 0=0 from h)]
    change capValue b (a+b)=_
    rw [capValue_eq (Nat.le_add_left b a),if_pos h]
  · rw [dif_neg (show (![s,a,b]:Args 3) 0≠0 from h)]
    simp only [ite_self]
    change capValue a (a+b)=_
    rw [capValue_eq (Nat.le_add_right a b),if_neg h]

theorem eqBit_exact {n:Nat}(a b:Term n)(x:Args n)
    (ha:evalTerm a x≤1)(hb:evalTerm b x≤1):
    evalTerm (eqBitT a b) x=if evalTerm a x=evalTerm b x then 1 else 0:=by
  change evalTerm a x*evalTerm b x+evalCode notCode (fun _=>evalTerm a x)*evalCode notCode (fun _=>evalTerm b x)=_
  rw [not_exact,not_exact]
  by_cases h:evalTerm a x=0 <;> by_cases h':evalTerm b x=0
  · simp [h,h']
  · have h1:evalTerm b x=1:=by omega
    simp [h,h1]
  · have h1:evalTerm a x=1:=by omega
    simp [h1,h']
  · have h1:evalTerm a x=1:=by omega
    have h2:evalTerm b x=1:=by omega
    simp [h1,h2]

theorem lsb_exact (a:Nat) : evalCode lsbCode (fun _=>a)=a%2:=by
  exact R2121.parityExact a

theorem bitCode_exact (a j:Nat):evalCode bitCode ![a,j]=(msp a j)%2:=by
  change evalCode lsbCode (fun _=>msp a j)=_
  exact lsb_exact _

theorem step_eval {n:Nat}(h:Code (n+2))(z u:Nat)(x:Args n):
    evalCode (stepCode h) (stepArgs z u x)=evalCode h (stepArgs z u.size x):=by
  change evalCode h _=evalCode h _
  congr 1
  funext j
  cases j using Fin.cases
  · rfl
  · rename_i j
    cases j using Fin.cases <;>rfl

theorem iter_eval {n:Nat}(g:Code n)(h:Code (n+2))(b:Code (n+1))(x:Args n)
    (hb:∀ c:Nat,stage g h x c.size≤evalCode b (push c x))(c:Nat):
    evalCode (iterCode g h b) (push c x)=stage g h x c.size:=by
  induction c using Nat.strongRecOn with
  | ind c ih=>
    by_cases hc:c=0
    · subst c
      change evalCode (R2145.foldCode g (stepCode h) b) (push 0 x)=stage g h x (Nat.size 0)
      rw [R2145.foldZero]
      exact capValue_eq (hb 0)
    · have hs:=R2137.sizeHalf c hc
      change evalCode (R2145.foldCode g (stepCode h) b) (push c x)=_
      rw [R2145.foldRec _ _ _ _ _ hc]
      change capValue (evalCode (stepCode h) (stepArgs (evalCode (iterCode g h b) (push (c/2) x)) (c/2) x)) (evalCode b (push c x))=_
      rw [step_eval,ih (c/2) (by omega),hs]
      exact capValue_eq (by change stage g h x ((c/2).size+1)≤_; rw [←hs]; exact hb c)

theorem size_pow (k:Nat):(2^k).size=k+1:=by
  have hp : 0<2^k := Nat.pow_pos (by decide)
  have hl : 2^k≤2^k ∧ 2^k<2^(k+1) := by rw [Nat.pow_succ]; omega
  have he := (Nat.log2_eq_iff (by omega : 2^k≠0)).mpr hl
  simp [Nat.size,he,show 2^k≠0 by omega]
theorem size_half_pow (k:Nat):((2^k)/2).size=k:=by
  cases k with
  | zero=>rfl
  | succ k=>
    rw [Nat.pow_succ,show 2^k*2/2=2^k by omega,size_pow]
theorem clockAdd_exact (a b:Nat):(evalCode clockAdd ![a,b]).size=a.size+b.size:=by
  change ((2^(a.size*Nat.size 1)*2^(b.size*Nat.size 1)) >>> 1).size=_
  rw [Nat.shiftRight_eq_div_pow,show Nat.size 1=1 by decide,Nat.pow_one,Nat.mul_one,Nat.mul_one,←Nat.pow_add,size_half_pow]

theorem eval_vec2 {n:Nat}(x:Args n)(a b:Term n):
    (fun j : Fin 2=>evalTerm ((![a,b] : Fin 2→Term _) j) x)= ![evalTerm a x,evalTerm b x]:=by
  funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>have h:j=0:=Subsingleton.elim j 0;rw [h];rfl
theorem eval_vec3 {n:Nat}(x:Args n)(a b c:Term n):
    (fun j : Fin 3=>evalTerm ((![a,b,c] : Fin 3→Term _) j) x)= ![evalTerm a x,evalTerm b x,evalTerm c x]:=by
  funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>have h:j=0:=Subsingleton.elim j 0;rw [h];rfl

theorem msp_parity (a j:Nat):msp a j=2*msp a (j+1)+(msp a j%2):=by
  change a >>> j = 2*(a >>> (j+1)) + (a >>> j)%2
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.pow_succ]
  rw [←Nat.div_div_eq_div_mul]
  omega

theorem msp_after_size (a j:Nat)(h:a.size≤j):msp a j=0:=by
  change (a >>> j)=0
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (R2137.sizeBound a j h)
theorem leStep_exact (z j a b:Nat):
    evalCode leStep (stepArgs z j ![a,b])=
      if msp a j%2=msp b j%2 then z else if msp a j%2=0 then 1 else 0:=by
  change evalCode chooseCode (fun i : Fin 3=>evalTerm ((![eqBitT ac bc,.var 0,notT ac] : Fin 3→Term _) i) (stepArgs z j ![a,b]))=_
  rw [eval_vec3]
  change evalCode chooseCode ![evalTerm (eqBitT ac bc) (stepArgs z j ![a,b]),z,
    evalCode notCode (fun _=>evalTerm ac (stepArgs z j ![a,b]))]=_
  rw [choose_exact,eqBit_exact]
  · have ha:evalTerm ac (stepArgs z j ![a,b])=msp a j%2:=bitCode_exact a j
    have hb:evalTerm bc (stepArgs z j ![a,b])=msp b j%2:=bitCode_exact b j
    rw [ha,hb,not_exact]
    split <;>simp_all
  · change evalCode bitCode ![a,j]≤1
    rw [bitCode_exact];omega
  · change evalCode bitCode ![b,j]≤1
    rw [bitCode_exact];omega

def leStage (a b:Nat)(j:Nat):Nat:=stage (.compose one) leStep ![a,b] j

theorem leStage_exact (a b j:Nat):
    leStage a b j≤1 ∧
      (a≤b↔msp a j<msp b j∨(msp a j=msp b j∧leStage a b j=1)):=by
  induction j with
  | zero=>
    change 1≤1∧(a≤b↔msp a 0<msp b 0∨(msp a 0=msp b 0∧1=1))
    simp [show msp a 0=a by rfl,show msp b 0=b by rfl,Nat.le_iff_lt_or_eq]
  | succ j ih=>
    have hstep:leStage a b (j+1)=
      if msp a j%2=msp b j%2 then leStage a b j else if msp a j%2=0 then 1 else 0:=leStep_exact _ _ _ _
    have ha:=msp_parity a j
    have hb:=msp_parity b j
    have hae:=ha
    have hbe:=hb
    rw [hstep,ih.2]
    rcases Nat.mod_two_eq_zero_or_one (msp a j) with hA|hA <;>
      rcases Nat.mod_two_eq_zero_or_one (msp b j) with hB|hB <;>
      simp [hA,hB] at * <;> omega

theorem le_exact (a b:Nat):evalCode leCode ![a,b]=(if a≤b then 1 else 0):=by
  let c:=evalCode clockAdd ![a,b]
  have hc:c.size=a.size+b.size:=clockAdd_exact a b
  have hb:∀ d:Nat,stage (.compose one) leStep ![a,b] d.size≤evalCode (.compose one) (push d ![a,b]):=
    fun d=>(leStage_exact a b d.size).1
  change evalCode leLoop (fun j : Fin 3=>evalTerm ((![.app clockAdd ![.var 0,.var 1],.var 0,.var 1] : Fin 3→Term _) j) ![a,b])=_
  rw [eval_vec3]
  have he:evalTerm (.app clockAdd ![.var 0,.var 1]) ![a,b]=c:=by
    change evalCode clockAdd (fun j : Fin 2=>evalTerm ((![.var 0,.var 1] : Fin 2→Term _) j) ![a,b])=_
    rw [eval_vec2];rfl
  rw [he]
  change evalCode leLoop (push c ![a,b])=_
  rw [leLoop,iter_eval _ _ _ _ hb]
  change leStage a b c.size=_
  have hp:=leStage_exact a b c.size
  rw [msp_after_size a _ (by omega),msp_after_size b _ (by omega)] at hp
  by_cases h:a≤b
  · rw [if_pos h]
    rcases hp.2.mp h with hlt|he
    · omega
    · exact he.2
  · rw [if_neg h]
    have hn:leStage a b c.size≠1:=fun he=>h (hp.2.mpr (Or.inr ⟨rfl,he⟩))
    omega

theorem eq_exact (a b:Nat):evalCode eqCode ![a,b]=(if a=b then 1 else 0):=by
  change evalTerm (leT (.var 0) (.var 1)) ![a,b]*evalTerm (leT (.var 1) (.var 0)) ![a,b]=_
  change evalCode leCode (fun j : Fin 2=>evalTerm ((![.var 0,.var 1] : Fin 2→Term _) j) ![a,b])*
    evalCode leCode (fun j : Fin 2=>evalTerm ((![.var 1,.var 0] : Fin 2→Term _) j) ![a,b])=_
  rw [eval_vec2,eval_vec2]
  change evalCode leCode ![a,b]*evalCode leCode ![b,a]=_
  rw [le_exact,le_exact]
  by_cases h:a=b
  · subst b;simp
  · rcases Nat.lt_or_gt_of_ne h with hl|hr
    · simp [h,show a≤b by omega,show ¬ b≤a by omega]
    · simp [h,show b≤a by omega,show ¬ a≤b by omega]


open D2034
def stepExact (b S v : Nat) : Prop := evalTerm (stepT (.var 0) (.var 1) (.var 2)) ![b,S,v] = min S (b*v)

theorem step_exact (b S v : Nat) : stepExact b S v := by
  unfold stepExact stepT chooseT
  change evalCode chooseCode (fun j : Fin 3=>evalTerm ((![leT (mul (.var 0) (.var 2)) (.var 1),mul (.var 0) (.var 2),.var 1] : Fin 3→Term _) j) ![b,S,v]) = _
  rw [eval_vec3]
  change evalCode chooseCode ![evalCode leCode (fun j : Fin 2=>evalTerm ((![mul (.var 0) (.var 2),.var 1] : Fin 2→Term _) j) ![b,S,v]),b*v,S] = _
  rw [eval_vec2]
  change evalCode chooseCode ![evalCode leCode ![b*v,S],b*v,S] = _
  rw [choose_exact,le_exact]
  by_cases h : b*v≤S
  · simp [h,Nat.min_eq_right h]
  · have h' : S≤b*v := by omega
    simp [h,Nat.min_eq_left h']

def recurrence (b S : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => min S (b*recurrence b S n)

theorem paidH_exact (b S u v : Nat) : evalCode paidH (stepArgs v u ![b,S]) = min S (b*v) := by
  change evalTerm (stepT (.var 2) (.var 3) (.var 0)) (stepArgs v u ![b,S]) = _
  unfold stepT chooseT
  change evalCode chooseCode (fun j : Fin 3=>evalTerm ((![leT (mul (.var 2) (.var 0)) (.var 3),mul (.var 2) (.var 0),.var 3] : Fin 3→Term _) j) (stepArgs v u ![b,S])) = _
  rw [eval_vec3]
  change evalCode chooseCode ![evalCode leCode (fun j : Fin 2=>evalTerm ((![mul (.var 2) (.var 0),.var 3] : Fin 2→Term _) j) (stepArgs v u ![b,S])),b*v,S] = _
  rw [eval_vec2]
  change evalCode chooseCode ![evalCode leCode ![b*v,S],b*v,S] = _
  rw [choose_exact,le_exact]
  by_cases h : b*v≤S
  · simp [h,Nat.min_eq_right h]
  · have h' : S≤b*v := by omega
    simp [h,Nat.min_eq_left h']

theorem recurrence_bound (b S i : Nat) (hs : 1≤S) : recurrence b S i ≤ S := by
  cases i with
  | zero => exact hs
  | succ i => exact Nat.min_le_left _ _

theorem stage_exact (b S i : Nat) : stage paidG paidH ![b,S] i = recurrence b S i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change evalCode paidH (stepArgs (stage paidG paidH ![b,S] i) i ![b,S]) = _
    rw [paidH_exact,ih]; rfl

-- paidH ignores its clock-index argument, so stepCode paidH is extensionally equal.
-- Define historical iterCode form explicitly (rather than rely on syntactic equality).
theorem paid_iter_exact (clock b S : Nat) (hs : 1≤S) :
    evalCode paidCode ![clock,b,S] = recurrence b S clock.size := by
  change evalCode (iterCode paidG paidH paidB) (push clock ![b,S]) = _
  rw [iter_eval]
  · exact stage_exact _ _ _
  · intro c
    rw [stage_exact]
    exact recurrence_bound _ _ _ hs


#print axioms le_exact
#print axioms paid_iter_exact

-- Exact bit accessor of original one-hot clock row, indexed by a paid
-- prefix. The old PaperI.Native.oneHot definition is literal.
def oneHot (n i : Nat) : List Bool := (List.range n).map fun j=>decide (j=i)
theorem oneHot_get {n i j : Nat} (hj : j<n) :
    (oneHot n i).getD j false=decide (j=i) := by
  simp [oneHot,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj]

def rowBitCode : Code 4 := .compose
  (.app eqCode ![.app paidCode ![.var 0,.var 1,.var 2],.var 3])
theorem rowBit_exact (c b T j : Nat) (hT : 1≤T) :
    evalCode rowBitCode ![c,b,T,j]=if j=recurrence b T c.size then 1 else 0 := by
  unfold rowBitCode
  rw [evalCode,evalTerm,eval_vec2]
  have he : evalTerm (.app paidCode ![.var 0,.var 1,.var 2]) ![c,b,T,j]=evalCode paidCode ![c,b,T] := by
    rw [evalTerm,eval_vec3]; rfl
  rw [he]
  change evalCode eqCode ![evalCode paidCode ![c,b,T],j]=_
  rw [paid_iter_exact c b T hT,eq_exact]
  by_cases h : j=recurrence b T c.size <;> simp [h,eq_comm]

theorem originalRowBit (c b T j : Nat) (hT : 1≤T) (hj : j<T+1) :
    evalCode rowBitCode ![c,b,T,j] =
      if (oneHot (T+1) (recurrence b T c.size)).getD j false then 1 else 0 := by
  rw [rowBit_exact c b T j hT,oneHot_get hj]
  by_cases h : j=recurrence b T c.size <;> simp [h]

-- Actual historical marked unary degree transform generalized to
-- represented source degree j, target degree d, code-size budget L,
-- fixed overhead C represented by explicit paid length C.
theorem clockMul_exact (a b:Nat):(evalCode clockMul ![a,b]).size=a.size*b.size:=by
  change ((2^(a.size*b.size)) >>> 1).size=_
  rw [Nat.shiftRight_eq_div_pow,show 2^1=2 by decide,size_half_pow]

def allOneStep : Code 2 := .compose (succ (mul two (.var 0)))
def allOneCode : Code 1 :=
  R2145.foldCode .zero allOneStep (.compose (sh (.var 0) one))
def allOne (n : Nat) : Nat := R2121.wordNum (List.replicate n true)
theorem allOne_append (n : Nat) : allOne (n+1)=2*allOne n+1 := by
  unfold allOne
  rw [List.replicate_succ,R2121.wordNum]
  change 1+2*R2121.wordNum (List.replicate n true)=2*R2121.wordNum (List.replicate n true)+1
  omega
theorem allOne_bound (n : Nat) : allOne n<2^n := by
  simpa [allOne] using R2121.numBound (List.replicate n true)
theorem allOne_exact (q : Nat) : evalCode allOneCode (fun _=>q)=allOne q.size := by
  induction q using Nat.strongRecOn with
  | ind q ih=>
    by_cases hq : q=0
    · subst q
      have he : (fun _ : Fin 1=>0)=push 0 (fun i=>Fin.elim0 i) := by
        funext j
        have h:j=0:=by apply Fin.ext; omega
        subst j; rfl
      rw [he,allOneCode,R2145.foldZero]; rfl
    -- Marker/bound proofs for exact real notation.
    have henv : (fun _ : Fin 1=>q)=push q (fun i=>Fin.elim0 i) := by
      funext j; have h : j=0:=by apply Fin.ext; omega
      subst j; rfl
    rw [henv,allOneCode,R2145.foldRec _ _ _ _ _ hq]
    change capValue (2*evalCode allOneCode (push (q/2) (fun i=>Fin.elim0 i))+1) (2^(q.size*Nat.size 1))=_
    have he : (push (q/2) (fun i=>Fin.elim0 i))=(fun _ : Fin 1=>q/2) := by
      funext j; have h : j=0:=by apply Fin.ext; omega
      subst j; rfl
    rw [he,ih (q/2) (by omega),←allOne_append,R2137.sizeHalf q hq,show Nat.size 1=1 by decide,Nat.mul_one]
    exact capValue_eq (Nat.le_of_lt (allOne_bound _))

def sumT {n : Nat} (a b : Term n) : Term n := .app clockAdd ![a,b]
def prodT {n : Nat} (a b : Term n) : Term n := .app clockMul ![a,b]
def c3 {n : Nat} : Term n := mul two two
-- Carrier lengths j,d,L,C; old target u has literal marker so length d+1.
def degreeClock : Code 4 := .compose
  (sumT (prodT (.var 3) (sumT (sumT (sumT (.var 0) (ms (.var 1) one)) (.var 2)) c3)) one)
def degreeCode : Code 4 := .compose (.app allOneCode (fun _=>.app degreeClock ![.var 0,.var 1,.var 2,.var 3]))

#print axioms originalRowBit
#print axioms allOne_exact
theorem eval_sumT {n : Nat} (a b : Term n) (x : Args n) :
    (evalTerm (sumT a b) x).size=(evalTerm a x).size+(evalTerm b x).size := by
  change (evalCode clockAdd (fun j=>evalTerm ((![a,b] : Fin 2→Term n) j) x)).size=_
  rw [eval_vec2,clockAdd_exact]
theorem eval_prodT {n : Nat} (a b : Term n) (x : Args n) :
    (evalTerm (prodT a b) x).size=(evalTerm a x).size*(evalTerm b x).size := by
  change (evalCode clockMul (fun j=>evalTerm ((![a,b] : Fin 2→Term n) j) x)).size=_
  rw [eval_vec2,clockMul_exact]
theorem degreeClock_exact (j u L C : Nat) :
    (evalCode degreeClock ![j,u,L,C]).size=
      C.size*(j.size+(u>>>1).size+L.size+3)+1 := by
  unfold degreeClock
  rw [evalCode,eval_sumT,eval_prodT,eval_sumT,eval_sumT,eval_sumT]
  change C.size*(j.size+(u>>>1).size+L.size+Nat.size 4)+Nat.size 1=_
  rw [show Nat.size 4=3 by decide,show Nat.size 1=1 by decide]
theorem degreeCode_exact (j u L C : Nat) :
    evalCode degreeCode ![j,u,L,C]=
      allOne (C.size*(j.size+(u>>>1).size+L.size+3)+1) := by
  change evalCode allOneCode (fun _=>evalCode degreeClock ![j,u,L,C])=_
  rw [allOne_exact,degreeClock_exact]
theorem degreeCode_marked (j u L C : Nat) :
    R2121.numWord (evalCode degreeCode ![j,u,L,C]) =
      List.replicate (C.size*(j.size+(u>>>1).size+L.size+3)) true++[true] := by
  rw [degreeCode_exact]
  unfold allOne
  rw [List.replicate_succ']
  exact R2121.numericMarkedRoundtrip _
#print axioms degreeClock_exact
#print axioms degreeCode_exact
#print axioms degreeCode_marked


-- Explicit small controls evaluate the exact unchanged historical paidCode
-- and newly formed row/degree values, not a surrogate numeric routine.
def checks : List (Nat×Nat×Nat) :=
 (List.range 4).flatMap fun c => (List.range 3).flatMap fun b =>
  ([1,2,3] : List Nat).map fun T => (c,b,T)
#eval (checks.length,checks.all fun (c,b,T)=>evalCode paidCode ![c,b,T]==recurrence b T c.size)
#eval (checks.all fun (c,b,T)=>(List.range (T+1)).all fun j=>evalCode rowBitCode ![c,b,T,j]==
  (if (oneHot (T+1) (recurrence b T c.size)).getD j false then 1 else 0))
#eval (evalCode degreeCode ![1,3,1,7]).size
#print axioms not_exact
#print axioms choose_exact
#print axioms iter_eval
#print axioms clockAdd_exact
#print axioms leStep_exact
#print axioms leStage_exact
#print axioms eq_exact
#print axioms rowBit_exact
#print axioms clockMul_exact
end R2153
