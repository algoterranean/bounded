import PaperIVSeries1084StageComplete

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1082 ATG.PaperIVSeries1082.Word
open ATG.PaperIVSeries1080.Candidate (conj)
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem input_literal_complete (l t b : Nat) (X Y : List Bool)
    (hx:X.length=l+1) (hm:bitAt X l)
    (hv:val (6*l+30) Y 0=binPrefix X l) :
    Eval listModel (ATG.PaperIVSeries1083.numEnv l t b) (strEnv X Y) (inputLiteral (kT (free 0)) (free 0) 0) := by
  let K:=6*l+30
  let f:=readRow (2*K) 0 Y
  let g : Nat→Bool :=fun j=>if j<l then X.getD (l-1-j) false else false
  have hg : value (2*K) g=binPrefix X l := by
    rw [value_zero_tail _ l _ (by omega) (by intro j hj hj';simp [g,show ¬j<l by omega]),←reversed_value]
    apply value_congr
    intro j hj
    simp [g,hj]
  have he : value (2*K) f=value (2*K) g := hv.trans hg.symm
  have heq := (value_bits_injective _ _ _).mp he
  simp only [inputLiteral,conj,kT,bitF,PaperI.NativeFormula.and,PaperI.NativeFormula.not,
    imp,all,existsN,iff,lt,le,eq,bit,add,mul,free,succ,zero,one,len,Eval,evalTerm,listModel,
    ATG.PaperIVSeries1083.numEnv,strEnv,push,Nat.reduceSub,Nat.reduceAdd,Nat.one_ne_zero,if_true,if_false,numeral_exact,
    true_and,and_true]
  simp only [nE,evalTerm,listModel,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,Nat.zero_mul]
  norm_num
  refine ⟨hx,hm,?_⟩
  intro j hj hjne
  have hlt:j<2*K:=by dsimp [K];omega
  have hbits:=heq j hlt
  have hf : f j=Y.getD j false := by simp [f,readRow]
  rw [hf] at hbits
  constructor
  · intro hle hne
    have hlt':j<l:=by omega
    refine ⟨l-1-j,by omega,⟨by omega,by omega⟩,by omega,?_⟩
    simp [g,hlt'] at hbits
    exact ⟨fun h=>by simpa [←hbits] using h,fun h=>by simpa [hbits] using h⟩
  · intro hjl
    simpa [g,show ¬j<l by omega] using hbits

end ATG.PaperIVSeries1084
