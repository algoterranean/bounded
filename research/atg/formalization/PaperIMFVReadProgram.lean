import PaperIMFVSyntax

namespace PaperI.MFV
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.CoordinateResourcePrograms (getS getN getNS getSS numEnv strEnv Value)
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.NonstandardArithmetic ATG.BoundedSelectorEval
open PaperI.HardNative
noncomputable section
set_option maxHeartbeats 1200000

def mfvReadBody (q : Nat) : Formula :=
  let x:=free 0
  let area:=mul (succ (free 1)) (numeral q)
  (NativeFormula.or (eq x area)
    (NativeFormula.and (lt x area) (bit (add (free 2) x) 0))) 0

def mfvReadProg (q : Nat) (t P Y : AProgram) : AProgram :=
  .comp (mfvReadBody q) (.consN t (.consN P .nilN)) (.consS Y .nilS)
    (.add (.mul (.add t .one) (numeralProg q)) .one)

def readRect (q t P : Nat) (Y : Bits) : Bits :=
  mark (List.ofFn fun i:Fin ((t+1)*q)=>Y.getD (P+i.val) false)

theorem raw_natTerm (q : Nat) (n : NEnv raw) (s : SEnv raw) : evalTerm raw n s (natTerm q)=(q:Nat) := by
  induction q with
  | zero=>rfl
  | succ q ih=>change (show Nat from evalTerm raw n s (natTerm q))+1=q+1;rw [ih]

theorem mfvReadProg_run (G : AdviceSeed) (q : Nat) (t P Y : AProgram) (i : Nat) :
    sr G (mfvReadProg q t P Y) i=readRect q (nr G t i) (nr G P i) (sr G Y i) := by
  let T:=nr G t i
  let S:=nr G P i
  let W:=sr G Y i
  let B:=(T+1)*q+1
  change trim (comp (mfvReadBody q) (numEnv (Value.nums [T,S])) (strEnv (Value.strs [W]))
    ((T+1)*nr G (numeralProg q) i+1))=readRect q T S W
  rw [numeralProg_run]
  apply canon_ext (trim_canon _) (Or.inr (by simp [readRect,mark]))
  intro j
  rw [trim_bit]
  have hb:(readRect q T S W).length=B := by simp [readRect,mark,B]
  by_cases hj:j<B
  · change raw.bit j _ ↔ _
    rw [comp_bit _ _ _ _ _ hj]
    have hbody : Eval raw (push j (numEnv (Value.nums [T,S]))) (strEnv (Value.strs [W])) (mfvReadBody q) ↔
      j=(T+1)*q∨j<(T+1)*q∧W.getD (S+j) false=true := by
      have hn := raw_natTerm q (push j (numEnv (Value.nums [T,S]))) (strEnv (Value.strs [W]))
      simp only [mfvReadBody,NativeFormula.or,NativeFormula.and,lt,eq,bit,free,add,mul,succ,numeral,one,
        Eval,evalTerm,push,numEnv,strEnv,getSS,getNS,raw,rawBit,List.getD_eq_getElem?_getD]
      change (j=(T+1)*(show Nat from evalTerm raw (push j (numEnv (Value.nums [T,S]))) (strEnv (Value.strs [W])) (natTerm q))∨
        ((j≤(T+1)*(show Nat from evalTerm raw (push j (numEnv (Value.nums [T,S]))) (strEnv (Value.strs [W])) (natTerm q))∧
          j≠(T+1)*(show Nat from evalTerm raw (push j (numEnv (Value.nums [T,S]))) (strEnv (Value.strs [W])) (natTerm q))) ∧ W.getD (S+j) false=true))↔_
      rw [hn,←Nat.lt_iff_le_and_ne]
      rfl
    rw [hbody]
    change _ ↔ (readRect q T S W).getD j false=true
    rw [readRect,PaperI.VirtualWordSyntax.marked_bit_view]
    by_cases hh:j<(T+1)*q
    · simp [hh,List.getD_eq_getElem?_getD]
    · have he:j=(T+1)*q := by unfold B at hj;omega
      simp [he]
  · have hl:=comp_length (mfvReadBody q) (numEnv (Value.nums [T,S])) (strEnv (Value.strs [W])) B
    exact ⟨fun h=>(hj (hl ▸ rawBit_lt h)).elim,fun h=>(hj (hb ▸ rawBit_lt h)).elim⟩

#print axioms mfvReadProg_run
end
end PaperI.MFV
