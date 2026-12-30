import OrdinaryDecision2438
namespace ATG.C2446
open ATG.C2430 ATG.C2438 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration ATG.BinaryPVProof
open PNP.TM PNP.Strings PNP.Complexity
set_option maxHeartbeats 1200000

/-- Native formed recursion receives its own actual notation prefix and
    uses its bit length as the next output-bit position. -/
def queryT {n:Nat}(q:Code (n+1)):Term (n+2):=
  .app q (Fin.cases (len (.var 1)) (fun j=>.var j.succ.succ))
def outStep {n:Nat}(p b:Code (n+1)):Code (n+2):=
  .compose (chooseT (queryT p)
    (add (.var 0) (mul (succ (queryT b)) (sh (.var 1) one))) (.var 0))
def outBound {n:Nat}:Code (n+1):=.compose (mul two (sh (.var 0) one))
def outCode {n:Nat}(p b:Code (n+1)):Code (n+1):=
  .notation (.compose one) (outStep p b) (outStep p b) outBound

theorem queryT_exact {n:Nat}(q:Code (n+1))(r u:Nat)(x:Args n):
    evalTerm (queryT q) (push r (push u x))=evalCode q (push u.size x) := by
  change evalCode q _=_
  congr 1
  funext j
  cases j using Fin.cases <;>rfl

theorem outStep_exact {n:Nat}(p b:Code (n+1))(r u:Nat)(x:Args n):
    evalCode (outStep p b) (push r (push u x))=
      if evalCode p (push u.size x)=0 then r else
        r+(evalCode b (push u.size x)+1)*2^u.size := by
  change evalTerm (chooseT (queryT p)
    (add (.var 0) (mul (succ (queryT b)) (sh (.var 1) one))) (.var 0)) _=_
  rw [chooseT_value,queryT_exact]
  change (if evalCode p (push u.size x)=0 then r else
    r+(evalTerm (queryT b) (push r (push u x))+1)*2^(u.size*Nat.size 1))=_
  rw [queryT_exact,Nat.size_one,Nat.mul_one]

def outStage {n:Nat}(p b:Code (n+1))(x:Args n):Nat→Nat
  | 0=>1
  | j+1=>if evalCode p (push j x)=0 then outStage p b x j else
    outStage p b x j+(evalCode b (push j x)+1)*2^j

theorem outStage_bound {n:Nat}(p b:Code (n+1))(x:Args n)(hb:∀ j,evalCode b (push j x)≤1):
    ∀ j,outStage p b x j<2^(j+1) := by
  intro j; induction j with
  | zero=>change 1<2;decide
  | succ j ih=>
    rw [outStage]
    by_cases h:evalCode p (push j x)=0
    · rw [if_pos h,pow_succ]
      have hpos:=Nat.two_pow_pos (j+1)
      omega
    · rw [if_neg h]
      have hle: (evalCode b (push j x)+1)*2^j≤2*2^j :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ (hb j))
      rw [pow_succ] at ih
      rw [pow_succ,pow_succ]
      omega

theorem outCode_exact {n:Nat}(p b:Code (n+1))(x:Args n)(hb:∀ j,evalCode b (push j x)≤1)(c:Nat):
    evalCode (outCode p b) (push c x)=outStage p b x c.size := by
  induction c using Nat.strong_induction_on with
  | h c ih=>
    by_cases hc:c=0
    · subst c
      change recValue _ _ _ _ (tail (push 0 x)) 0=_
      rw [push_tail,recValue_zero]
      · simp [evalCode,evalTerm,one,succ,z,Nat.size_zero,outStage]
      · change 1≤2*2^(Nat.size 0*Nat.size 1)
        rw [Nat.size_zero,Nat.zero_mul];decide
    · have hsize:c.size=(c/2).size+1:=by simpa [msp] using size_half c hc
      have hh:=ih (c/2) (by omega)
      change recValue _ _ _ _ (tail (push c x)) c=_
      rw [push_tail,recValue,dif_neg hc]
      have he:recValue (evalCode (.compose one)) (evalCode (outStep p b)) (evalCode (outStep p b))
        (evalCode outBound) x (c/2)=outStage p b x (c/2).size:=by
        simpa only [outCode,evalCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      rw [outStep_exact,←show outStage p b x ((c/2).size+1)=
        (if evalCode p (push (c/2).size x)=0 then outStage p b x (c/2).size else
          outStage p b x (c/2).size+(evalCode b (push (c/2).size x)+1)*2^(c/2).size) by rfl,←hsize]
      apply capValue_eq
      change outStage p b x c.size≤2*2^(c.size*Nat.size 1)
      rw [Nat.size_one,Nat.mul_one]
      have hh:=outStage_bound p b x hb c.size
      rw [pow_succ] at hh
      omega

theorem mark_append_bit (a:BitString)(b:Bool):
    markNum (a++[b])=markNum a+(1+b.toNat)*2^a.length := by
  have h:=markAppend a []
  simp only [List.append_nil,show markNum []=1 by decide,Nat.mul_one] at h
  rw [markAppend,h]
  cases b <;> simp [markNum,decodeBits] <;> omega

theorem exact_out_prefix {n:Nat}(p b:Code (n+1))(x:Args n)(a:BitString)
    (hp:∀ j<a.length,evalCode p (push j x)≠0)
    (hb:∀ j<a.length,evalCode b (push j x)=(a.getD j false).toNat):
    ∀ j≤a.length,outStage p b x j=markNum (a.take j) := by
  intro j hj
  induction j with
  | zero=>rfl
  | succ j ih=>
    have hlt:j<a.length:=by omega
    rw [outStage,if_neg (hp j hlt),hb j hlt,ih (by omega),List.take_succ_eq_append_getElem hlt,mark_append_bit]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt,Option.getD_some,List.length_take,Nat.min_eq_left (by omega : j≤a.length)]
    rw [Nat.add_comm (a[j].toNat) 1]

theorem exact_out_suffix {n:Nat}(p b:Code (n+1))(x:Args n)(L:Nat)
    (hp:∀ j,L≤j→evalCode p (push j x)=0):
    ∀ j, L≤j → outStage p b x j=outStage p b x L := by
  intro j hj
  induction j with
  | zero=>
    have h:L=0:=by omega
    rw [h]
  | succ j ih=>
    by_cases h:L=j+1
    · rw [h]
    · rw [outStage,if_pos (hp j (by omega))]
      exact ih (by omega)

def outTerm {n:Nat}(p b:Code (n+1))(clk:Term n):Term n:=
  .app (outCode p b) (Fin.cases clk Term.var)

/-- The output-length cap is an actual formed bit clock, and the result
    is the exact positive high-marker encoding, including trailing zero bits. -/
theorem formed_word_exact {n:Nat}(p b:Code (n+1))(clk:Term n)(x:Args n)(a:BitString)
    (hL:a.length≤(evalTerm clk x).size)
    (hp:∀ j,(evalCode p (push j x)=1 ↔ j<a.length) ∧ evalCode p (push j x)≤1)
    (hb:∀ j,(evalCode b (push j x)=1 ↔ a.getD j false=true) ∧ evalCode b (push j x)≤1):
    evalTerm (outTerm p b clk) x=markNum a := by
  change evalCode (outCode p b) _=_
  have he:(fun j=>evalTerm (Fin.cases clk Term.var j) x)=push (evalTerm clk x) x := by
    funext j;cases j using Fin.cases <;>rfl
  rw [he,outCode_exact _ _ _ (fun j=>(hb j).2)]
  have habs:∀ j,a.length≤j→evalCode p (push j x)=0 := by
    intro j h
    have hj:=hp j
    have hn:evalCode p (push j x)≠1 := fun h1=>Nat.not_lt.mpr h (hj.1.mp h1)
    omega
  rw [exact_out_suffix p b x a.length habs _ hL]
  have hpr:∀ j<a.length,evalCode p (push j x)≠0 := by
    intro j hj;rw [(hp j).1.mpr hj];decide
  have hbit:∀ j<a.length,evalCode b (push j x)=(a.getD j false).toNat := by
    intro j _
    have hj:=hb j
    cases h:a.getD j false
    · have hn:evalCode b (push j x)≠1:=by
        intro h1
        have hv:=hj.1.mp h1
        rw [h] at hv
        cases hv
      change evalCode b (push j x)=0
      omega
    · exact hj.1.mpr h
  rw [exact_out_prefix p b x a hpr hbit _ (Nat.le_refl _),List.take_of_length_le (Nat.le_refl _)]

/-- Two ordinary deterministic polynomial-time query machines, plus a
    formed polynomial output clock, yield an actual formed word function. -/
theorem ordinary_queries_formed_word {n:Nat}(f:Args n→BitString)(clk:Term n)
    (hL:∀ x,(f x).length≤(evalTerm clk x).size)
    (hp:inP (tupleLang (fun y:Args (n+1)=>y 0<(f (tail y)).length)))
    (hb:inP (tupleLang (fun y:Args (n+1)=>(f (tail y)).getD (y 0) false=true))):
    ∃ c:Code n,∀ x:Args n,evalCode c x=markNum (f x) := by
  obtain ⟨p,hp⟩:=tuple_P_formed _ hp
  obtain ⟨b,hb⟩:=tuple_P_formed _ hb
  refine ⟨.compose (outTerm p b clk),?_⟩
  intro x
  apply formed_word_exact p b clk x (f x) (hL x)
  · intro j
    have h:=hp (push j x)
    rw [push_zero,push_tail] at h
    exact ⟨h.2,h.1⟩
  · intro j
    have h:=hb (push j x)
    rw [push_zero,push_tail] at h
    exact ⟨h.2,h.1⟩

#print axioms outCode_exact
#print axioms ordinary_queries_formed_word
end ATG.C2446
