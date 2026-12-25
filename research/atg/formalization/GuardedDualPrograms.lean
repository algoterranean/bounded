import GuardedDualCapFamilies

/-! Actual recursively composed resource programs on two input blocks.
The chosen field is a proof parameter only, not part of their semantics.
Each prime prefix operation has its own bound; the other prime is
compiled as a bounded truth table in the chosen field. -/
namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.BoundedSelectorEval ATG.BoundedFormulaCircuit
open ATG.CoordinateResourcePrograms ATG.GuardedGateCompiler
noncomputable section

structure DualParams where
  p : Nat
  q : Nat
  leftN : Nat→Nat
  rightN : Nat→Nat
  capP : Nat→Nat
  capQ : Nat→Nat
  capNative : Nat→Nat

def char (G : DualParams) (flip : Bool) : Nat := if flip then G.q else G.p
def smallCap (G : DualParams) (flip : Bool) (n : Nat) : Nat :=
  max (if flip then G.capP n else G.capQ n) (G.capNative n)
def sliceInput (offset len : Nat) (X : List Bool) : List Bool :=
  trim ((X.drop offset).take len)

theorem sliceInput_bound (offset len : Nat) (X : List Bool) :
    (sliceInput offset len X).length≤X.length := by
  unfold sliceInput
  exact (trim_length _).trans (by simp [List.length_take,List.length_drop])

theorem sliceInput_bit (offset len i : Nat) (X : List Bool) :
    rawBit i (sliceInput offset len X) ↔ i<len ∧ rawBit (offset+i) X := by
  unfold sliceInput
  rw [trim_bit]
  by_cases h:i<len
  · unfold rawBit
    rw [List.getElem?_take_of_lt h,List.getElem?_drop]
    simp [h]
  · simp only [h,false_and,iff_false]
    intro hh
    have hh' := rawBit_lt hh
    rw [List.length_take] at hh'
    omega

def sliceFamily (m : Nat) (H off len : Nat→Nat) :
    Family m H (fun n X i=>rawBit i (sliceInput (off n) (len n) X)) :=
  ((Family.static (m:=m) (H:=H) (fun n i=>i<len n)).both
    ((Family.input m H).reindex (fun n i=>off n+i))).congr
      (fun n X _ i=>(sliceInput_bit (off n) (len n) i X).symm)

theorem gatedPrimeWord_canon (m K r : Nat) (X : List Bool) :
    Canon (gatedPrimeWord m K r X) := by
  unfold gatedPrimeWord
  split
  · exact primeWord_canon _ _ _
  · exact Or.inl rfl

theorem gatedPrimeWord_bound (m K r : Nat) (X : List Bool) :
    (gatedPrimeWord m K r X).length≤(r+1)*m+1 := by
  unfold gatedPrimeWord
  split
  · exact primeWord_length_le _ _ _
  · simp

inductive DProgram where
  | base | input | leftInput | rightInput | leftSize | rightSize | empty | zero | one
  | add : DProgram→DProgram→DProgram
  | mul : DProgram→DProgram→DProgram
  | len : DProgram→DProgram
  | nilN | nilS
  | consN : DProgram→DProgram→DProgram
  | consS : DProgram→DProgram→DProgram
  | select : NTerm→Formula→DProgram→DProgram→DProgram
  | comp : Formula→DProgram→DProgram→DProgram→DProgram
  | firstPrefix : DProgram→DProgram→DProgram
  | secondPrefix : DProgram→DProgram→DProgram
  | nativePrefix : List Bool→DProgram→DProgram→DProgram

set_option maxHeartbeats 4000000 in
deriving instance Encodable for DProgram

def runD (G : DualParams) (n : Nat) (X : List Bool) : DProgram→Value
  | .base => .num (n+2)
  | .input => .str (trim X)
  | .leftInput => .str (sliceInput 0 (G.leftN n) X)
  | .rightInput => .str (sliceInput (G.leftN n) (G.rightN n) X)
  | .leftSize => .num (min (G.leftN n) (n+2))
  | .rightSize => .num (min (G.rightN n) (n+2))
  | .empty => .str []
  | .zero => .num 0
  | .one => .num 1
  | .add a b => .num (getN (runD G n X a)+getN (runD G n X b))
  | .mul a b => .num (getN (runD G n X a)*getN (runD G n X b))
  | .len a => .num (getS (runD G n X a)).length
  | .nilN => .nums []
  | .nilS => .strs []
  | .consN a b => .nums (getN (runD G n X a)::getNS (runD G n X b))
  | .consS a b => .strs (getS (runD G n X a)::getSS (runD G n X b))
  | .select t p a b => .num (BoundedSelectorEval.select t p
      (numEnv (runD G n X a)) (strEnv (runD G n X b)))
  | .comp p a b c => .str (trim (BoundedSelectorEval.comp p
      (numEnv (runD G n X a)) (strEnv (runD G n X b)) (getN (runD G n X c))))
  | .firstPrefix a b => .str (gatedPrimeWord G.p (G.capP n) (getN (runD G n X a)) (getS (runD G n X b)))
  | .secondPrefix a b => .str (gatedPrimeWord G.q (G.capQ n) (getN (runD G n X a)) (getS (runD G n X b)))
  | .nativePrefix E a b => .str (guardedWord E (G.capNative n) (getN (runD G n X a)) (getS (runD G n X b)))

def budgetD (G : DualParams) (n : Nat) : DProgram→Nat
  | .base | .input | .leftInput | .rightInput | .leftSize | .rightSize => n+2
  | .empty | .zero | .one | .nilN | .nilS => 1
  | .add a b | .consN a b | .consS a b => budgetD G n a + budgetD G n b
  | .mul a b => budgetD G n a*budgetD G n b
  | .len a => budgetD G n a
  | .select t _ a b => termBound (budgetD G n a + budgetD G n b) t
  | .comp _ _ _ c => budgetD G n c
  | .firstPrefix a _ => (budgetD G n a+1)*G.p+1
  | .secondPrefix a _ => (budgetD G n a+1)*G.q+1
  | .nativePrefix E a b => 21*(E.length+budgetD G n b+budgetD G n a+4)^2

theorem run_boundD (G : DualParams) (n : Nat) (X : List Bool) (hx : X.length≤n+2) (t : DProgram) :
    Bound (budgetD G n t) (runD G n X t) := by
  induction t with
  | base => simp [budgetD,runD,Bound]
  | input => exact ⟨trim_canon _,(trim_length X).trans hx⟩
  | leftInput | rightInput => exact ⟨trim_canon _,(sliceInput_bound _ _ X).trans hx⟩
  | leftSize | rightSize => exact min_le_right _ _
  | empty | zero | one | nilN | nilS => simp [budgetD,runD,Bound,Canon]
  | add a b ha hb => exact Nat.add_le_add (bound_getN ha) (bound_getN hb)
  | mul a b ha hb => exact Nat.mul_le_mul (bound_getN ha) (bound_getN hb)
  | len a ha => exact (bound_getS ha).2
  | consN a b ha hb =>
    change ∀ x∈getN (runD G n X a)::getNS (runD G n X b),x≤budgetD G n a+budgetD G n b
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (bound_getN ha).trans (by simp)
    · exact (bound_getNS hb _ hx).trans (by omega)
  | consS a b ha hb =>
    change ∀ x∈getS (runD G n X a)::getSS (runD G n X b),Canon x ∧ x.length≤budgetD G n a+budgetD G n b
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨(bound_getS ha).1,(bound_getS ha).2.trans (by simp)⟩
    · exact ⟨(bound_getSS hb _ hx).1,(bound_getSS hb _ hx).2.trans (by omega)⟩
  | select t p a b ha hb =>
    change BoundedSelectorEval.select t p _ _≤_
    apply (select_fits t p _ _).trans
    rw [←tv_correct]
    apply tv_bound
    · intro i
      exact (bound_numEnv ha i).trans (by simp)
    · intro i
      exact (bound_strEnv hb i).2.trans (by omega)
  | comp p a b c ha hb hc =>
    refine ⟨trim_canon _,(trim_length _).trans ?_⟩
    rw [comp_length]
    exact bound_getN hc
  | firstPrefix a b ha hb =>
    refine ⟨gatedPrimeWord_canon _ _ _ _,(gatedPrimeWord_bound _ _ _ _).trans ?_⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_right G.p (Nat.add_le_add_right (bound_getN ha) 1)) 1
  | secondPrefix a b ha hb =>
    refine ⟨gatedPrimeWord_canon _ _ _ _,(gatedPrimeWord_bound _ _ _ _).trans ?_⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_right G.q (Nat.add_le_add_right (bound_getN ha) 1)) 1
  | nativePrefix E a b ha hb =>
    refine ⟨guardedWord_canon _ _ _ _,(guardedWord_bound _ _ _ _).trans ?_⟩
    have he : E.length+(getS (runD G n X b)).length+getN (runD G n X a)+4≤
        E.length+budgetD G n b+budgetD G n a+4 := by
      have h₁ := (bound_getS hb).2
      have h₂ := bound_getN ha
      omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)

theorem budget_growthD (G : DualParams) (t : DProgram) : Growth (fun n=>budgetD G n t) := by
  induction t with
  | base | input | leftInput | rightInput | leftSize | rightSize => exact growth_base
  | empty | zero | one | nilN | nilS => exact growth_const 1
  | add a b ha hb | consN a b ha hb | consS a b ha hb => exact growth_add ha hb
  | mul a b ha hb => exact growth_mul ha hb
  | len a ha => exact ha
  | select t p a b ha hb => exact termBound_growth (growth_add ha hb) t
  | comp p a b c ha hb hc => exact hc
  | firstPrefix a b ha hb => exact growth_add (growth_mul (growth_add ha (growth_const 1)) (growth_const G.p)) (growth_const 1)
  | secondPrefix a b ha hb => exact growth_add (growth_mul (growth_add ha (growth_const 1)) (growth_const G.q)) (growth_const 1)
  | nativePrefix E a b ha hb =>
    have h : Growth (fun n=>E.length+budgetD G n b+budgetD G n a+4) :=
      growth_add (growth_add (growth_add (growth_const E.length) hb) ha) (growth_const 4)
    simpa [budgetD,pow_two] using growth_mul (growth_const 21) (growth_mul h h)

theorem run_polynomialD (G : DualParams) (t : DProgram) :
    ∃ e, ∀ n X, X.length≤n+2 → Bound ((n+2)^e) (runD G n X t) := by
  obtain ⟨e,he⟩ := budget_growthD G t
  exact ⟨e,fun n X h=>bound_mono (run_boundD G n X h t) (he n)⟩

def programCompilerD (G : DualParams) (flip : Bool) (hp : 0<G.p) (hq : 0<G.q) (t : DProgram) :
    VF (char G flip) (smallCap G flip) (fun n X=>runD G n X t) := by
  induction t with
  | base => exact VF.ofNum (Family.static (fun n w=>w=n+2))
  | input => exact VF.ofStr ((Family.input (char G flip) (smallCap G flip)).congr (by intro n X hx w; exact (trim_bit X w).symm))
  | leftInput => exact VF.ofStr (sliceFamily (char G flip) (smallCap G flip) (fun _=>0) G.leftN)
  | rightInput => exact VF.ofStr (sliceFamily (char G flip) (smallCap G flip) G.leftN G.rightN)
  | leftSize => exact VF.ofNum (Family.static (fun n w=>w=min (G.leftN n) (n+2)))
  | rightSize => exact VF.ofNum (Family.static (fun n w=>w=min (G.rightN n) (n+2)))
  | empty => exact VF.ofStr ((Family.static (fun _ (_:Nat)=>False)).congr (by intro n X hx w; simp [rawBit]))
  | zero => exact VF.ofNum (Family.static (fun _ w=>w=0))
  | one => exact VF.ofNum (Family.static (fun _ w=>w=1))
  | nilN => exact VF.ofNums ((Family.static (fun _ (q:Nat×Nat)=>q.2=0)).congr (by intro n X hx q; simp))
  | nilS => exact VF.ofStrs ((Family.static (fun _ (_:Nat×Nat)=>False)).congr (by intro n X hx q; simp [rawBit]))
  | add a b ha hb =>
    exact VF.ofNum (numBinary ha.num hb.num (fun n=>budgetD G n a) (fun n=>budgetD G n b)
      (budget_growthD G a) (budget_growthD G b) (fun n X h=>bound_getN (run_boundD G n X h a))
      (fun n X h=>bound_getN (run_boundD G n X h b)) Nat.add)
  | mul a b ha hb =>
    exact VF.ofNum (numBinary ha.num hb.num (fun n=>budgetD G n a) (fun n=>budgetD G n b)
      (budget_growthD G a) (budget_growthD G b) (fun n X h=>bound_getN (run_boundD G n X h a))
      (fun n X h=>bound_getN (run_boundD G n X h b)) Nat.mul)
  | len a ha =>
    exact VF.ofNum (lengthF ha.str _ (budget_growthD G a) (fun n X h=>bound_getS (run_boundD G n X h a)))
  | consN a b ha hb => exact VF.ofNums (consNumF ha.num hb.nums)
  | consS a b ha hb => exact VF.ofStrs (consStrF ha.str hb.strs)
  | select t p a b ha hb =>
    exact VF.ofNum (selectF ha.nums hb.strs t p (fun n=>budgetD G n a+budgetD G n b)
      (growth_add (budget_growthD G a) (budget_growthD G b))
      (fun n X h j=>(bound_numEnv (run_boundD G n X h a) j).trans (by simp))
      (fun n X h j=>⟨(bound_strEnv (run_boundD G n X h b) j).1,
        (bound_strEnv (run_boundD G n X h b) j).2.trans (by dsimp; omega)⟩))
  | comp p a b c ha hb hc =>
    let L n := budgetD G n a+budgetD G n b+budgetD G n c
    exact VF.ofStr (compF ha.nums hb.strs hc.num p L
      (growth_add (growth_add (budget_growthD G a) (budget_growthD G b)) (budget_growthD G c))
      (fun n X h j=>(bound_numEnv (run_boundD G n X h a) j).trans (by dsimp [L]; omega))
      (fun n X h j=>⟨(bound_strEnv (run_boundD G n X h b) j).1,
        (bound_strEnv (run_boundD G n X h b) j).2.trans (by dsimp [L]; omega)⟩)
      (fun n X h=>(bound_getN (run_boundD G n X h c)).trans (by dsimp [L]; omega)))
  | firstPrefix a b ha hb =>
    cases flip with
    | false =>
      exact VF.ofStr (gatedOwnPrefixF hp ha.num hb.str _ G.capP (budget_growthD G a)
        (fun n X h=>bound_getN (run_boundD G n X h a)))
    | true =>
      exact VF.ofStr (gatedSmallPrefixF G.p hp ha.num hb.str _ G.capP (budget_growthD G a)
        (fun n X h=>bound_getN (run_boundD G n X h a)) (fun n=>Nat.le_max_left _ _))
  | secondPrefix a b ha hb =>
    cases flip with
    | false =>
      exact VF.ofStr (gatedSmallPrefixF G.q hq ha.num hb.str _ G.capQ (budget_growthD G a)
        (fun n X h=>bound_getN (run_boundD G n X h a)) (fun n=>Nat.le_max_left _ _))
    | true =>
      exact VF.ofStr (gatedOwnPrefixF hq ha.num hb.str _ G.capQ (budget_growthD G a)
        (fun n X h=>bound_getN (run_boundD G n X h a)))
  | nativePrefix E a b ha hb =>
    exact VF.ofStr (gatedNativeWordF E ha.num hb.str _ _ G.capNative
      (budget_growthD G a) (budget_growthD G b)
      (fun n X h=>bound_getN (run_boundD G n X h a))
      (fun n X h=>bound_getS (run_boundD G n X h b)) (fun n=>Nat.le_max_right _ _))


#print axioms sliceInput_bound
#print axioms sliceInput_bit
#print axioms sliceFamily
#print axioms gatedPrimeWord_canon
#print axioms gatedPrimeWord_bound
#print axioms run_boundD
#print axioms budget_growthD
#print axioms run_polynomialD
#print axioms programCompilerD
end
end ATG.GuardedDualPrograms
