import RowVerifier
import NativeRange
namespace D2578
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarBits
open ATG.BinaryPVNamedPower ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVSelect
open D2554.Formed
noncomputable section
open Classical
set_option maxHeartbeats 3000000

-- Generic actual bounded all/any bit pass; a supplied formed predicate
-- receives numeric index and parameters. State is always one or zero.
def predStep {n:Nat}(P:Code (n+1))(all:Bool):Code (n+2):=
  let t:Term (n+2):=.app P (fun j=>.var j.succ)
  .compose (if all then mul (.var 0) t else orT (.var 0) t)

def seed {n:Nat}(all:Bool):Code n:=.compose (if all then one else z)
def foldCode {n:Nat}(P:Code (n+1))(all:Bool):Code (n+1):=
  iterCode (seed all) (predStep P all) (.compose one)

theorem predStep_exact {n:Nat}(P:Code (n+1))(all:Bool)(a j:Nat)(x:Args n):
  evalCode (predStep P all) (stepArgs a j x)=
    if all then a*evalCode P (push j x)
    else if a+evalCode P (push j x)=0 then 0 else 1 :=by
  have he:(fun k:Fin (n+1)=>evalTerm (.var k.succ) (stepArgs a j x))=push j x:=by
    funext k;rfl
  cases all
  · change evalCode nzCode (fun _=>a+evalCode P _) = _
    rw [he,nz_exact];simp
  · change a*evalCode P _= _
    rw [he];rfl

def foldStage {n:Nat}(P:Code (n+1))(all:Bool)(x:Args n)(j:Nat):Nat:=
  stage (seed all) (predStep P all) x j

theorem foldStage_exact {n:Nat}(P:Code (n+1))(x:Args n)(all:Bool)
  (H:∀ j,evalCode P (push j x)≤1)(j:Nat):
  foldStage P all x j≤1 ∧
    (foldStage P all x j=1 ↔
      if all then ∀ i<j,evalCode P (push i x)=1
      else ∃ i<j,evalCode P (push i x)=1) :=by
  induction j with
  | zero=>cases all <;> simp [foldStage,stage,seed,evalCode,evalTerm,z,one,succ]
  | succ j ih=>
    let f:=foldStage P all x j
    let v:=evalCode P (push j x)
    have hstep:foldStage P all x (j+1)=
      if all then f*v else if f+v=0 then 0 else 1:=predStep_exact _ _ _ _ _
    have hF:f≤1:=ih.1
    have hV:v≤1:=H j
    rw [hstep]
    cases all
    · simp only [Bool.false_eq_true,if_false] at ih ⊢
      refine ⟨?_,?_⟩
      · change (if f+v=0 then 0 else 1)≤1;split <;> omega
      have eq:((if f+v=0 then (0:Nat) else 1)=1) ↔ f=1 ∨ v=1:=by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF with a|a <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV with b|b <;> simp [a,b]
      rw [eq]
      change (foldStage P false x j=1 ∨ evalCode P (push j x)=1) ↔ _
      rw [ih.2]
      constructor
      · intro h
        rcases h with ⟨i,hi,hh⟩|hh
        · exact ⟨i,by omega,hh⟩
        · exact ⟨j,by omega,hh⟩
      · rintro ⟨i,hi,h⟩
        by_cases he:i=j
        · exact Or.inr (by simpa [he] using h)
        · exact Or.inl ⟨i,by omega,h⟩
    · simp only [if_true] at ih ⊢
      have hb:f*v≤1:=Nat.mul_le_mul hF hV
      refine ⟨hb,?_⟩
      have eq:f*v=1 ↔ f=1 ∧ v=1:=by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF with a|a <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hV with b|b <;> simp [a,b]
      rw [eq]
      change (foldStage P true x j=1 ∧ evalCode P (push j x)=1) ↔ _
      rw [ih.2]
      constructor
      · rintro ⟨h,hj⟩ i hi
        by_cases he:i=j
        · simpa [he] using hj
        · exact h i (by omega)
      · intro h;exact ⟨fun i hi=>h i (by omega),h j (by omega)⟩

theorem foldCode_exact {n:Nat}(P:Code (n+1))(x:Args n)(all:Bool)
    (H:∀ j,evalCode P (push j x)≤1)(c:Nat):
  evalCode (foldCode P all) (push c x)=1 ↔
      if all then ∀ i<c.size,evalCode P (push i x)=1
      else ∃ i<c.size,evalCode P (push i x)=1 :=by
  rw [foldCode,iter_eval]
  · exact (foldStage_exact P x all H c.size).2
  · intro d
    exact (foldStage_exact P x all H d.size).1

-- Exact weakening, using only old mask and proposed clause.
def weakPred:Code 3:=.compose
  (orT (notT (bitT (.var 1) (.var 0))) (bitT (.var 2) (.var 0)))
def weakCode:Code 2:=.compose
  (.app (foldCode weakPred true) ![.var 0,.var 0,.var 1])
theorem weakPred_exact (i a c:Nat):
  evalCode weakPred (push i ![a,c]) =
    if D2562.bitAt a i=1 → D2562.bitAt c i=1 then 1 else 0 :=by
  change evalCode nzCode (fun _=>evalCode notCode (fun _=>evalCode bitCode ![a,i])+
    evalCode bitCode ![c,i])=_
  rw [nz_exact,not_exact,bitCode_exact,bitCode_exact]
  change (if (if D2562.bitAt a i=0 then 1 else 0)+D2562.bitAt c i=0 then 0 else 1)=_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (D2562.bitAt_le a i) with ha|ha <;>
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (D2562.bitAt_le c i) with hb|hb <;> simp [ha,hb]

theorem weakCode_exact (a c:Nat):
  evalCode weakCode ![a,c]=1 ↔ ∀ j,D2562.bitAt a j=1 → D2562.bitAt c j=1 :=by
  change evalCode (foldCode weakPred true) (fun j=>evalTerm (![.var 0,.var 0,.var 1] j) ![a,c])=1 ↔ _
  rw [eval_vec3]
  change evalCode (foldCode weakPred true) ![a,a,c]=1 ↔ _
  have he:(![a,a,c]:Args 3)=push a ![a,c]:=by
    funext j;cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>rw [Fin.eq_zero j];rfl
  rw [he]
  rw [foldCode_exact]
  · simp only [if_true]
    constructor
    · intro h j hj
      by_cases hj':j<a.size
      · have e:=h j hj'
        rw [weakPred_exact] at e
        simpa [hj] using e
      · have hz:D2562.bitAt a j=0:=by unfold D2562.bitAt;rw [msp_after_size a j (by omega)]
        omega
    · intro h j _
      rw [weakPred_exact];simp;exact h j
  · intro j;rw [weakPred_exact];split <;> omega

-- Exact tautology: some present literal has its neighboring opposite.
def tautPred : Code 2:=.compose
  (mul (bitT (.var 1) (.var 0)) (bitT (.var 1) (D2562.oppositeT (.var 0))))
def tautCode : Code 1:=.compose
  (.app (foldCode tautPred false) ![.var 0,.var 0])

theorem tautPred_exact (i c:Nat):
  evalCode tautPred (push i (fun _=>c))=
    D2562.bitAt c i * D2562.bitAt c (D2562.opposite i) :=by
  let e:Args 2:=push i (fun _=>c)
  change evalCode bitCode ![c,i]*evalTerm (bitT (.var 1) (D2562.oppositeT (.var 0))) e=_
  rw [bitCode_exact]
  have h:evalTerm (bitT (.var 1) (D2562.oppositeT (.var 0))) e=D2562.bitAt c (D2562.opposite i):=by
    unfold bitT
    rw [evalTerm,eval_vec2,bitCode_exact,D2562.oppositeT_exact]
    rfl
  rw [h];rfl

theorem tautCode_exact (c:Nat):
  evalCode tautCode (fun _=>c)=1 ↔
    ∃ j,D2562.bitAt c j=1 ∧ D2562.bitAt c (D2562.opposite j)=1 :=by
  change evalCode (foldCode tautPred false) (fun j=>evalTerm ((![.var 0,.var 0]:Fin 2→Term 1) j) (fun _=>c))=1 ↔ _
  rw [eval_vec2]
  change evalCode (foldCode tautPred false) ![c,c]=1 ↔ _
  have he:(![c,c]:Args 2)=push c (fun _=>c):=by
    funext j;cases j using Fin.cases with
    | zero=>rfl
    | succ j=>rw [Fin.eq_zero j];rfl
  rw [he]
  rw [foldCode_exact]
  · simp only [Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨j,hj,e⟩
      rw [tautPred_exact] at e
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (D2562.bitAt_le c j) with ha|ha <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (D2562.bitAt_le c (D2562.opposite j)) with hb|hb <;>
      simp_all
      exact ⟨j,ha,hb⟩
    · rintro ⟨j,ha,hb⟩
      have hj:j<c.size:=by
        by_contra h
        have hz:D2562.bitAt c j=0:=by unfold D2562.bitAt;rw [msp_after_size c j (by omega)]
        omega
      exact ⟨j,hj,by rw [tautPred_exact,ha,hb]⟩
  · intro j;rw [tautPred_exact];exact Nat.mul_le_mul (D2562.bitAt_le c j) (D2562.bitAt_le c _)

theorem leT_eval {n:Nat}(a b:Term n)(e:Args n):
    evalTerm (leT a b) e=if evalTerm a e≤evalTerm b e then 1 else 0:=by
  unfold leT;rw [evalTerm,eval_vec2,le_exact]
theorem eqT_eval {n:Nat}(a b:Term n)(e:Args n):
    evalTerm (eqT a b) e=if evalTerm a e=evalTerm b e then 1 else 0:=by
  unfold eqT;rw [evalTerm,eval_vec2,eq_exact]
theorem orT_eval {n:Nat}(a b:Term n)(e:Args n):
    evalTerm (orT a b) e=if evalTerm a e+evalTerm b e=0 then 0 else 1:=by
  change evalCode nzCode (fun _=>evalTerm a e+evalTerm b e)=_
  exact nz_exact _
theorem bitT_eval {n:Nat}(a b:Term n)(e:Args n):
    evalTerm (bitT a b) e=D2562.bitAt (evalTerm a e) (evalTerm b e):=by
  unfold bitT;rw [evalTerm,eval_vec2,bitCode_exact];rfl
-- Range guard for all occupied literal slots, equivalent to the actual
-- native bounded predicate (positive variable <= n).
def rangePred : Code 3:=.compose (orT (notT (bitT (.var 1) (.var 0)))
  (mul (leT two (.var 0)) (leT (succ (.var 0)) (mul two (succ (.var 2))))))
def rangeCode : Code 2:=.compose
  (.app (foldCode rangePred true) ![.var 0,.var 0,.var 1])

theorem rangePred_exact (j c n:Nat):
  evalCode rangePred (push j ![c,n]) =
    if D2562.bitAt c j=1 → literalOK n j then 1 else 0 :=by
  let e:Args 3:=push j ![c,n]
  change evalTerm (orT (notT (bitT (.var 1) (.var 0)))
    (mul (leT two (.var 0)) (leT (succ (.var 0)) (mul two (succ (.var 2)))))) e=_
  rw [orT_eval]
  change (if evalCode notCode (fun _=>evalTerm (bitT (.var 1) (.var 0)) e)+
    evalTerm (leT two (.var 0)) e*evalTerm (leT (succ (.var 0)) (mul two (succ (.var 2)))) e=0 then 0 else 1)=_
  rw [not_exact,bitT_eval,leT_eval,leT_eval]
  change (if (if D2562.bitAt c j=0 then 1 else 0)+
    (if 2≤j then 1 else 0)*(if j+1≤2*(n+1) then 1 else 0)=0 then 0 else 1)=_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (D2562.bitAt_le c j) with h|h <;>
  by_cases ha:2≤j <;> by_cases hb:j+1≤2*(n+1) <;>
  simp [h,ha,hb,literalOK] <;> omega

theorem rangeCode_exact (c n:Nat):
  evalCode rangeCode ![c,n]=1 ↔ ∀ j,D2562.bitAt c j=1 → literalOK n j :=by
  change evalCode (foldCode rangePred true) (fun j=>evalTerm (![.var 0,.var 0,.var 1] j) ![c,n])=1 ↔ _
  rw [eval_vec3]
  change evalCode (foldCode rangePred true) ![c,c,n]=1 ↔ _
  have he:(![c,c,n]:Args 3)=push c ![c,n]:=by
    funext j;cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>rw [Fin.eq_zero j];rfl
  rw [he]
  rw [foldCode_exact]
  · simp only [if_true]
    constructor
    · intro h j hj
      by_cases hj':j<c.size
      · have e:=h j hj'
        rw [rangePred_exact] at e
        simpa [hj] using e
      · have hz:D2562.bitAt c j=0:=by unfold D2562.bitAt;rw [msp_after_size c j (by omega)]
        omega
    · intro h j _
      rw [rangePred_exact];simp;exact h j
  · intro j;rw [rangePred_exact];split <;> omega

-- Pair and three-literal clause formation without unpaid 2^j: compare
-- against explicit indices using paid clock whose size dominates every
-- index and every bit of the proposed mask. Duplicates allowed.
def triplePred : Code 5:=.compose
  (eqT (bitT (.var 1) (.var 0))
    (orT (eqT (.var 0) (.var 2))
      (orT (eqT (.var 0) (.var 3)) (eqT (.var 0) (.var 4)))))

theorem triplePred_exact (i c a b d:Nat):
  evalCode triplePred (push i ![c,a,b,d]) =
    if (D2562.bitAt c i=1 ↔ i=a ∨ i=b ∨ i=d) then 1 else 0 :=by
  let e:Args 5:=push i ![c,a,b,d]
  change evalTerm (eqT (bitT (.var 1) (.var 0))
    (orT (eqT (.var 0) (.var 2)) (orT (eqT (.var 0) (.var 3)) (eqT (.var 0) (.var 4))))) e=_
  rw [eqT_eval,bitT_eval,orT_eval,orT_eval,eqT_eval,eqT_eval,eqT_eval]
  change (if D2562.bitAt c i=(if (if i=a then 1 else 0)+
     (if (if i=b then 1 else 0)+(if i=d then 1 else 0)=0 then 0 else 1)=0 then 0 else 1)
    then 1 else 0)=_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (D2562.bitAt_le c i) with h|h <;>
  by_cases ha:i=a <;> by_cases hb:i=b <;> by_cases hd:i=d <;> simp_all

-- Inputs (c,a,b,d,s); s pays each claimed index as a bit count.
-- Repeating one index supplies the exact two-literal checker.
def tripleCode : Code 5:=.compose
  (.app (foldCode triplePred true) ![
    .app clockAdd ![.var 0,.var 4],.var 0,.var 1,.var 2,.var 3])

theorem tripleCode_exact (c a b d s:Nat)
    (ha:a<s.size)(hb:b<s.size)(hd:d<s.size):
  evalCode tripleCode ![c,a,b,d,s]=1 ↔
    ∀ j,(D2562.bitAt c j=1 ↔ j=a ∨ j=b ∨ j=d) :=by
  let clock:=evalCode clockAdd ![c,s]
  have hclock:clock.size=c.size+s.size:=clockAdd_exact _ _
  change evalCode (foldCode triplePred true) (fun j=>evalTerm
    (![.app clockAdd ![.var 0,.var 4],.var 0,.var 1,.var 2,.var 3] j) ![c,a,b,d,s])=1 ↔ _
  have he:(fun j=>evalTerm (![.app clockAdd ![.var 0,.var 4],.var 0,.var 1,.var 2,.var 3] j) ![c,a,b,d,s])=push clock ![c,a,b,d]:=by
    funext j;cases j using Fin.cases with
    | zero=>
      change evalCode clockAdd (fun k=>evalTerm (![.var 0,.var 4] k) ![c,a,b,d,s])=clock
      rw [eval_vec2];rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>rw [Fin.eq_zero j];rfl
  rw [he]
  rw [foldCode_exact]
  · simp only [if_true]
    constructor
    · intro h j
      by_cases hj:j<clock.size
      · have e:=h j hj
        rw [triplePred_exact] at e
        by_cases q:(D2562.bitAt c j=1 ↔ j=a ∨ j=b ∨ j=d) <;> simp_all
      · have hz:D2562.bitAt c j=0:=by unfold D2562.bitAt;rw [msp_after_size c j (by omega)]
        have hA:j≠a:=by omega
        have hB:j≠b:=by omega
        have hD:j≠d:=by omega
        simp [hz,hA,hB,hD]
    · intro h j _
      rw [triplePred_exact];simp [h]
  · intro j;rw [triplePred_exact];split <;> omega

#print axioms rangeCode_exact
#print axioms tripleCode_exact
#print axioms foldCode_exact
#print axioms weakCode_exact
#print axioms tautCode_exact
end
end D2578
