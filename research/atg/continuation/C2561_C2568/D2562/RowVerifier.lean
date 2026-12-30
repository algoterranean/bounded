import FormedPack
namespace D2562
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarBits
open ATG.BinaryPVNamedPower ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVSelect D2554.Formed
noncomputable section
open Classical
set_option maxHeartbeats 4000000

-- Exact local set-clause checker for one resolution with bitset clauses.
-- Each literal occupies one bit; its complement occupies the adjacent bit.
def bitAt (a j:Nat):Nat := (msp a j)%2
def oppositeT {n:Nat}(p:Term n):Term n :=
  chooseT (.app lsbCode (fun _=>p)) (predT p) (succ p)
def eraseBitT {n:Nat}(a j p:Term n):Term n :=
  chooseT (eqT j p) z (bitT a j)
def anyBitT {n:Nat}(a b:Term n):Term n := orT a b

-- args = accumulator, position, left, right, claimed conclusion, pivot.
def resStep : Code 6 := .compose (mul (.var 0)
  (eqT (bitT (.var 4) (.var 1))
    (anyBitT (eraseBitT (.var 2) (.var 1) (.var 5))
      (eraseBitT (.var 3) (.var 1) (oppositeT (.var 5))))))
def resLoop : Code 5 := iterCode (.compose one) resStep (.compose one)
def clock3 {n:Nat}(a b c:Term n):Term n :=
  .app clockAdd ![.app clockAdd ![a,b],c]
def resCode : Code 4 := .compose
  (mul (bitT (.var 0) (.var 3))
    (mul (bitT (.var 1) (oppositeT (.var 3)))
      (.app resLoop ![clock3 (.var 0) (.var 1) (.var 2),
        .var 0,.var 1,.var 2,.var 3])))

theorem bitAt_le (a j:Nat):bitAt a j≤1:=by unfold bitAt;omega

theorem oppositeT_exact {n:Nat}(p:Term n)(e:Args n):
  evalTerm (oppositeT p) e =
    (if evalTerm p e%2=0 then evalTerm p e+1 else evalTerm p e-1) := by
  change evalCode chooseCode (fun k=>evalTerm (![.app lsbCode (fun _=>p),predT p,succ p] k) e)=_
  rw [eval_vec3,choose_exact]
  change (if evalCode lsbCode (fun _=>evalTerm p e)=0 then _ else _)=_
  rw [lsb_exact]
  change (if evalTerm p e%2=0 then evalTerm p e+1 else evalCode predCode (fun _=>evalTerm p e))=_
  rw [pred_exact]

theorem erase_exact {n:Nat}(a j p:Term n)(e:Args n):
  evalTerm (eraseBitT a j p) e =
    (if evalTerm j e=evalTerm p e then 0 else bitAt (evalTerm a e) (evalTerm j e)) := by
  change evalCode chooseCode (fun k=>evalTerm (![eqT j p,z,bitT a j] k) e)=_
  rw [eval_vec3,choose_exact]
  change (if evalCode eqCode (fun k=>evalTerm (![j,p] k) e)=0 then
    evalCode bitCode (fun k=>evalTerm (![a,j] k) e) else 0)=_
  rw [eval_vec2,eval_vec2,eq_exact,bitCode_exact]
  by_cases h:evalTerm j e=evalTerm p e <;> simp [h,bitAt]

def opposite (p:Nat):Nat:=if p%2=0 then p+1 else p-1
def wanted (a b p j:Nat):Prop :=
  (j≠p ∧ bitAt a j=1) ∨ (j≠opposite p ∧ bitAt b j=1)

theorem nz_exact_term {n:Nat}(a b:Term n)(e:Args n):
  evalTerm (anyBitT a b) e=if evalTerm a e+evalTerm b e=0 then 0 else 1 := by
  change evalCode _ (fun _=>evalTerm a e+evalTerm b e)=_
  rw [nz_exact]

theorem resStep_exact (acc j a b c p:Nat):
    evalCode resStep (stepArgs acc j ![a,b,c,p]) =
    acc * (if (bitAt c j=1 ↔ wanted a b p j) then 1 else 0) := by
  let e := stepArgs acc j ![a,b,c,p]
  let l : Term 6 := eraseBitT (.var 2) (.var 1) (.var 5)
  let r : Term 6 := eraseBitT (.var 3) (.var 1) (oppositeT (.var 5))
  change acc * evalCode eqCode (fun k=>evalTerm (![bitT (.var 4) (.var 1),anyBitT l r] k) e)=_
  rw [eval_vec2,eq_exact,nz_exact_term]
  have hc:evalTerm (bitT (.var 4) (.var 1)) e=bitAt c j:=by
    change evalCode bitCode ![c,j]=_;exact bitCode_exact _ _
  rw [hc,erase_exact,erase_exact,oppositeT_exact]
  change acc*(if bitAt c j=(if (if j=p then 0 else bitAt a j)+(if j=opposite p then 0 else bitAt b j)=0 then 0 else 1) then 1 else 0)=_
  have ha:=bitAt_le a j
  have hb:=bitAt_le b j
  have hc':=bitAt_le c j
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with hA|hA <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with hB|hB <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc' with hC|hC <;>
  by_cases hp:j=p <;> by_cases hq:j=opposite p <;>
  simp_all [wanted]

def resStage (a b c p:Nat)(j:Nat):Nat:= stage (.compose one) resStep ![a,b,c,p] j
theorem resStage_exact (a b c p j:Nat):
    resStage a b c p j≤1 ∧
    (resStage a b c p j=1 ↔ ∀ h<j,(bitAt c h=1 ↔ wanted a b p h)):=by
  induction j with
  | zero=>simp [resStage,stage,evalCode,evalTerm,one,succ,z]
  | succ j ih=>
    have he:resStage a b c p (j+1)=resStage a b c p j *
      (if (bitAt c j=1 ↔ wanted a b p j) then 1 else 0):=resStep_exact _ _ _ _ _ _
    rw [he]
    by_cases h:bitAt c j=1 ↔ wanted a b p j
    · simp only [if_pos h,Nat.mul_one]
      refine ⟨ih.1,?_⟩
      rw [ih.2]
      constructor
      · intro hp k hk
        by_cases hkj:k=j
        · simpa [hkj] using h
        · exact hp k (by omega)
      · intro hp k hk;exact hp k (by omega)
    · simp only [if_neg h,Nat.mul_zero]
      refine ⟨by omega,?_⟩
      constructor
      · omega
      · intro hp;exact False.elim (h (hp j (by omega)))

theorem resCode_exact (a b c p:Nat):
  evalCode resCode ![a,b,c,p]=1 ↔ bitAt a p=1 ∧ bitAt b (opposite p)=1 ∧
    ∀ j, (bitAt c j=1 ↔ wanted a b p j) := by
  let e:Args 4 := ![a,b,c,p]
  let clock := evalTerm (clock3 (.var 0) (.var 1) (.var 2)) e
  have hsize:clock.size=a.size+b.size+c.size:=by
    unfold clock clock3
    change (evalCode clockAdd (fun j=>evalTerm (![.app clockAdd ![.var 0,.var 1],.var 2] j) e)).size=_
    rw [eval_vec2,clockAdd_exact]
    change (evalCode clockAdd (fun j=>evalTerm (![.var 0,.var 1] j) e)).size+c.size=_
    rw [eval_vec2,clockAdd_exact]
    rfl
  have hp:evalTerm (bitT (.var 0) (.var 3)) e=bitAt a p:=by
    change evalCode bitCode ![a,p]=_;exact bitCode_exact _ _
  have hq:evalTerm (bitT (.var 1) (oppositeT (.var 3))) e=bitAt b (opposite p):=by
    unfold bitT
    rw [evalTerm,eval_vec2,bitCode_exact,oppositeT_exact]
    rfl
  have hvec:(fun j=>evalTerm (![clock3 (.var 0) (.var 1) (.var 2),.var 0,.var 1,.var 2,.var 3] j) e)=push clock ![a,b,c,p]:=by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>rw [Fin.eq_zero j];rfl
  change evalTerm (bitT (.var 0) (.var 3)) e *
    (evalTerm (bitT (.var 1) (oppositeT (.var 3))) e*
      evalCode resLoop (fun j=>evalTerm (![clock3 (.var 0) (.var 1) (.var 2),.var 0,.var 1,.var 2,.var 3] j) e))=1 ↔ _
  rw [hp,hq,hvec,resLoop,iter_eval]
  · change bitAt a p*(bitAt b (opposite p)*resStage a b c p clock.size)=1 ↔ _
    have hm : bitAt a p*(bitAt b (opposite p)*resStage a b c p clock.size)=1 ↔
        bitAt a p=1 ∧ bitAt b (opposite p)=1 ∧ resStage a b c p clock.size=1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bitAt_le a p) with ha|ha <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bitAt_le b (opposite p)) with hb|hb <;>
      simp [ha,hb]
    rw [hm,(resStage_exact _ _ _ _ _).2]
    refine and_congr_right fun _=>and_congr_right fun _=>?_ 
    constructor
    · intro h j
      by_cases hj:j<clock.size
      · exact h j hj
      · have hA:bitAt a j=0:=by unfold bitAt;rw [msp_after_size a j (by omega)]
        have hB:bitAt b j=0:=by unfold bitAt;rw [msp_after_size b j (by omega)]
        have hC:bitAt c j=0:=by unfold bitAt;rw [msp_after_size c j (by omega)]
        simp [wanted,hA,hB,hC]
    · intro h j _;exact h j
  · intro d;exact (resStage_exact a b c p d.size).1

def satisfied (v:Nat→Bool)(a:Nat):Prop :=
  ∃ j, bitAt a j=1 ∧ v j=true

theorem formed_resolution_sound (a b c p:Nat)(v:Nat→Bool)
    (pol:∀ j,v (opposite j)= !v j)
    (ha:satisfied v a)(hb:satisfied v b)(h:evalCode resCode ![a,b,c,p]=1):
    satisfied v c := by
  obtain ⟨i,hi,vi⟩:=ha
  obtain ⟨j,hj,vj⟩:=hb
  have H:∀ j,bitAt c j=1 ↔ wanted a b p j:=(resCode_exact _ _ _ _).1 h |>.2.2
  by_cases e:i=p
  · have hn:j≠opposite p:=by
      intro he;subst i;subst j
      rw [pol,vi] at vj
      contradiction
    exact ⟨j,(H j).2 (Or.inr ⟨hn,hj⟩),vj⟩
  · exact ⟨i,(H i).2 (Or.inl ⟨e,hi⟩),vi⟩

/-- A fixed four-field resolution record: clause, first parent row,
second parent row, pivot. Each field has |s| bits; the input s pays all
field widths and the maximal row index. -/
def four {n:Nat}:Term n:=succ (succ (succ one))
def eight {n:Nat}:Term n:=mul four two
def frameT {n:Nat}(s:Term n):Term n:=.app clockMul ![s,eight]
def fieldT {n:Nat}(s r j:Term n):Term n:=lowT s (ms r (mul (len s) j))
def digitOf (s r j:Nat):Nat:=(r/2^(s.size*j))%2^s.size

theorem field_exact {n:Nat}(s r j:Term n)(e:Args n):
  evalTerm (fieldT s r j) e=digitOf (evalTerm s e) (evalTerm r e) (evalTerm j e):=by
  rw [fieldT,lowT_exact]
  rfl

theorem frame_exact {n:Nat}(s:Term n)(e:Args n):
  (evalTerm (frameT s) e).size=4*(evalTerm s e).size:=by
  change (evalCode clockMul (fun j=>evalTerm (![s,eight] j) e)).size=_
  rw [eval_vec2,clockMul_exact]
  have he : evalTerm (eight : Term n) e=8 := rfl
  rw [he]
  have hs : (8:Nat).size=4 := by change (2^3:Nat).size=4; rw [Nat.size_pow]
  rw [hs]
  omega

def parentT {n:Nat}(s q j:Term n):Term n:=
  fieldT s (digitIndex (frameT s) s j q) z

theorem parent_exact {n:Nat}(s q j:Term n)(e:Args n)
    (hj:evalTerm j e≤(evalTerm s e).size):
  evalTerm (parentT s q j) e=
    digitOf (evalTerm s e)
      (G2420.digit (2^(4*(evalTerm s e).size)) (evalTerm q e) (evalTerm j e)) 0:=by
  rw [parentT,field_exact,digitIndex_exact _ _ _ _ _ hj,frame_exact]
  rfl

def rowClause : Term 4:=fieldT (.var 3) (.var 2) z
def rowI : Term 4:=fieldT (.var 3) (.var 2) one
def rowJ : Term 4:=fieldT (.var 3) (.var 2) two
def rowPivot : Term 4:=fieldT (.var 3) (.var 2) (succ two)
def rowL : Term 4:=parentT (.var 3) (.var 1) rowI
def rowR : Term 4:=parentT (.var 3) (.var 1) rowJ

/-- Literal old-parent bounds; reject a future row even if its absent
digits would incidentally satisfy the resolution check. -/
def packedResolution : Code 4:=.compose
  (mul (leT (.var 0) (len (.var 3)))
   (mul (leT (succ rowI) (.var 0))
    (mul (leT (succ rowJ) (.var 0))
     (.app resCode ![rowL,rowR,rowClause,rowPivot]))))

theorem packedResolution_exact (i q r s:Nat):
  evalCode packedResolution ![i,q,r,s]=1 ↔
    i≤s.size ∧ digitOf s r 1 < i ∧ digitOf s r 2 < i ∧
    evalCode resCode ![
      digitOf s (G2420.digit (2^(4*s.size)) q (digitOf s r 1)) 0,
      digitOf s (G2420.digit (2^(4*s.size)) q (digitOf s r 2)) 0,
      digitOf s r 0,digitOf s r 3]=1 := by
  let e:Args 4:= ![i,q,r,s]
  have hi:evalTerm rowI e=digitOf s r 1:=field_exact _ _ _ _
  have hj:evalTerm rowJ e=digitOf s r 2:=field_exact _ _ _ _
  have hc:evalTerm rowClause e=digitOf s r 0:=field_exact _ _ _ _
  have hp:evalTerm rowPivot e=digitOf s r 3:=field_exact _ _ _ _
  change evalCode leCode (fun j=>evalTerm (![.var 0,len (.var 3)] j) e) *
    (evalCode leCode (fun j=>evalTerm (![succ rowI,.var 0] j) e) *
     (evalCode leCode (fun j=>evalTerm (![succ rowJ,.var 0] j) e) *
      evalCode resCode (fun j=>evalTerm (![rowL,rowR,rowClause,rowPivot] j) e)))=1 ↔ _
  rw [eval_vec2,eval_vec2,eval_vec2,le_exact,le_exact,le_exact]
  change (if i ≤ s.size then 1 else 0)*((if evalTerm rowI e + 1 ≤ i then 1 else 0)*
    ((if evalTerm rowJ e + 1 ≤ i then 1 else 0)*evalCode resCode
      (fun j=>evalTerm (![rowL,rowR,rowClause,rowPivot] j) e)))=1 ↔ _
  rw [hi,hj]
  by_cases h1:i≤s.size <;> by_cases h2:digitOf s r 1 < i <;> by_cases h3:digitOf s r 2 < i
  all_goals try simp [h1,h2,h3,Nat.succ_le_iff]
  have hl:evalTerm rowL e=digitOf s (G2420.digit (2^(4*s.size)) q (digitOf s r 1)) 0:=by
    rw [rowL,parent_exact]
    · rw [hi];rfl
    · rw [hi];change digitOf s r 1≤s.size;omega
  have hr:evalTerm rowR e=digitOf s (G2420.digit (2^(4*s.size)) q (digitOf s r 2)) 0:=by
    rw [rowR,parent_exact]
    · rw [hj];rfl
    · rw [hj];change digitOf s r 2≤s.size;omega
  have he:(fun j=>evalTerm (![rowL,rowR,rowClause,rowPivot] j) e)=![
      digitOf s (G2420.digit (2^(4*s.size)) q (digitOf s r 1)) 0,
      digitOf s (G2420.digit (2^(4*s.size)) q (digitOf s r 2)) 0,
      digitOf s r 0,digitOf s r 3]:=by
    funext j
    cases j using Fin.cases with
    | zero=>exact hl
    | succ j=>cases j using Fin.cases with
      | zero=>exact hr
      | succ j=>cases j using Fin.cases with
        | zero=>exact hc
        | succ j=>rw [Fin.eq_zero j];exact hp
  rw [he]

#print axioms field_exact
#print axioms frame_exact
#print axioms parent_exact
#print axioms packedResolution_exact
#print axioms formed_resolution_sound
#print axioms oppositeT_exact
#print axioms erase_exact
#print axioms resCode_exact
end
end D2562
