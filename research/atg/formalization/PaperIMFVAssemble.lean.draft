import PaperIMFVHostParameters

/-! Actual raw MFV source emission: unary header, delimiter, fixed a-bit
label and leaf fields, marker. Labels may be canonically trimmed in the
hull; emission pads implicit zero bits to the real fixed-width fields. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.CoordinateResourcePrograms (Value getS getN getNS getSS numEnv strEnv)
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.BoundedSelectorEval
open PaperI.HardNative PaperI.VirtualWordSyntax PaperI.DynamicProof
noncomputable section
set_option maxHeartbeats 2000000

def padMFV (a : Nat) (W : Bits) : Bits :=
  List.ofFn fun i:Fin a=>W.getD i.val false

def assembleBody : Formula :=
  let x:=free 0
  let a:=free 1
  (NativeFormula.or (lt x a)
    (NativeFormula.or (eq x (succ (mul (numeral 3) a)))
      (NativeFormula.or
        (existsN a fun v=>NativeFormula.and (lt v a)
          (NativeFormula.and (eq x (add (succ a) v)) (bit v 0)))
        (existsN a fun v=>NativeFormula.and (lt v a)
          (NativeFormula.and (eq x (add (succ (mul (numeral 2) a)) v)) (bit v 1)))))) 0

def assembleProg (a G I : AProgram) : AProgram :=
  .comp assembleBody (.consN a .nilN) (.consS G (.consS I .nilS))
    (.add (.mul (numeralProg 3) a) (numeralProg 2))

theorem padMFV_length (a : Nat) (W : Bits) : (padMFV a W).length=a := by simp [padMFV]

theorem padMFV_bit (a : Nat) (W : Bits) (i : Nat) (hi:i<a) :
    (padMFV a W).getD i false=W.getD i false := by simp [padMFV,List.getD_eq_getElem?_getD,hi]

theorem assembled_word_bit (a x : Nat) (G I : Bits) :
    (mfvWord a (padMFV a G) (padMFV a I)).getD x false=true ↔
      x<a∨x=3*a+1∨(∃ v<a,x=a+1+v∧G.getD v false=true)∨
      (∃ v<a,x=2*a+1+v∧I.getD v false=true) := by
  let A:=List.replicate a true++[false]
  have hA:A.length=a+1 := by simp [A]
  have hG:=padMFV_length a G
  have hI:=padMFV_length a I
  have hL:(A++padMFV a G++padMFV a I).length=3*a+1 := by simp [hA,hG,hI];omega
  change (mark (A++padMFV a G++padMFV a I)).getD x false=true↔_
  rw [marked_bit_view,hL]
  by_cases hx:x<3*a+1
  · simp only [hx,true_and,show x≠3*a+1 by omega,false_or]
    by_cases h:x<a
    · have hh:x<A.length := by omega
      have hhh:x<(A++padMFV a G).length := by simp [hA,hG];omega
      rw [append_getD_left _ _ _ hhh,append_getD_left _ _ _ hh]
      simp [A,List.getD_eq_getElem?_getD,List.getElem?_append_left,List.getElem?_replicate,h]
    · by_cases he:x=a
      · subst x
        have hh:a<A.length := by omega
        have hhh:a<(A++padMFV a G).length := by simp [hA,hG]
        rw [append_getD_left _ _ _ hhh,append_getD_left _ _ _ hh]
        have hf:A.getD a false=false := by simp [A,List.getD_eq_getElem?_getD]
        rw [hf]
        constructor
        · intro h; contradiction
        · rintro (h|⟨v,hv,he,_⟩|⟨v,hv,he,_⟩) <;> omega
      · by_cases hGx:x<2*a+1
        · have hh:x<(A++padMFV a G).length := by simp [hA,hG];omega
          have he':x=A.length+(x-(a+1)) := by omega
          rw [append_getD_left _ _ _ hh,he',append_getD_right,padMFV_bit a G _ (by omega)]
          constructor
          · intro hbit;exact Or.inr (Or.inl ⟨x-(a+1),by omega,by omega,hbit⟩)
          · rintro (h|⟨v,hv,he,hb⟩|⟨v,hv,he,hb⟩)
            · omega
            · have heq:x-(a+1)=v := by omega
              simpa [heq] using hb
            · omega
        · have he':x=(A++padMFV a G).length+(x-(2*a+1)) := by simp [hA,hG];omega
          rw [he',append_getD_right,padMFV_bit a I _ (by omega)]
          constructor
          · intro hbit;exact Or.inr (Or.inr ⟨x-(2*a+1),by omega,by omega,hbit⟩)
          · rintro (h|⟨v,hv,he,hb⟩|⟨v,hv,he,hb⟩)
            · omega
            · omega
            · have heq:x-(2*a+1)=v := by omega
              simpa [heq] using hb
  · simp only [hx,false_and,or_false]
    constructor
    · intro h;exact Or.inr (Or.inl h)
    · rintro (h|h|⟨v,hv,he,_⟩|⟨v,hv,he,_⟩) <;> omega

theorem assembleBody_standard (a x : Nat) (G I : Bits) :
    Eval raw (push x (numEnv (Value.nums [a]))) (strEnv (Value.strs [G,I])) assembleBody↔
      (mfvWord a (padMFV a G) (padMFV a I)).getD x false=true := by
  rw [assembled_word_bit]
  simp [assembleBody,NativeFormula.or,NativeFormula.and,lt,eq,existsN,bit,free,succ,add,mul,numeral,one,
    Eval,evalTerm,push,raw,numEnv,strEnv,getSS,getNS,natTerm,Nat.lt_iff_le_and_ne,Nat.add_assoc]
  constructor
  · rintro (h|h|⟨v,hv,hh,he,hB⟩|⟨v,hv,hh,he,hB⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl ⟨v,hh,he,hB⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v,hh,he,hB⟩))
  · rintro (h|h|⟨v,hv,he,hB⟩|⟨v,hv,he,hB⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl ⟨v,hv.1,hv,he,hB⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v,hv.1,hv,he,hB⟩))

theorem assembleProg_run (S : AdviceSeed) (a G I : AProgram) (i : Nat) :
    sr S (assembleProg a G I) i=mfvWord (nr S a i) (padMFV (nr S a i) (sr S G i)) (padMFV (nr S a i) (sr S I i)) := by
  let A:=nr S a i
  let W:=sr S G i
  let V:=sr S I i
  let B:=3*A+2
  change trim (comp assembleBody (numEnv (Value.nums [A])) (strEnv (Value.strs [W,V]))
    (nr S (numeralProg 3) i*A+nr S (numeralProg 2) i))=_
  rw [numeralProg_run,numeralProg_run]
  apply canon_ext (trim_canon _) (Or.inr (by simp [mfvWord,mark]))
  intro x
  rw [trim_bit]
  have hl:(mfvWord A (padMFV A W) (padMFV A V)).length=B := by simp [mfvWord,mfvRaw,mark,padMFV_length,B];omega
  by_cases hx:x<B
  · change raw.bit x _↔_
    rw [comp_bit _ _ _ B _ hx,assembleBody_standard]
    rfl
  · have hL:=comp_length assembleBody (numEnv (Value.nums [A])) (strEnv (Value.strs [W,V])) B
    exact ⟨fun h=>(hx (hL ▸ rawBit_lt h)).elim,fun h=>(hx (hl ▸ rawBit_lt h)).elim⟩

#print axioms padMFV_length
#print axioms padMFV_bit
#print axioms assembled_word_bit
#print axioms assembleBody_standard
#print axioms assembleProg_run
end
end PaperI.MFV
