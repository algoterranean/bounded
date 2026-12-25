import PaperIHardLowerSyntax

/-! Standard coordinate meaning of the literal pair/captured-output matrix.
The actual pair, raw native input and emitted assignment remain distinct. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof
open PaperI.PrefixVerifier PaperI.OrdinaryVerifier PaperI.OrdinaryPointwise
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem clockE_eval (d : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    evalTerm listModel n s (clockE d dynN 0)=((show Nat from n 2)+2)^d := by
  induction d with
  | zero=>rfl
  | succ d ih=>
    change ((show Nat from n 2)+2)*(show Nat from evalTerm listModel n s (clockE d dynN 0))=((show Nat from n 2)+2)^(d+1)
    rw [ih,pow_succ,Nat.mul_comm]

theorem pairRecord_eval (q b n T l m : Nat) (E Z F O Y a : Bits) :
    Eval listModel (lowerNums listModel q b n T l m) (lowerStrs listModel E Z F O Y a) pairRecord↔
      F.length=n+1 ∧ bitAt F n ∧ a.length=m+1 ∧ bitAt a m ∧
      Y.length=n+1+n+m+1 ∧ bitAt Y (n+1+n+m) ∧ ¬bitAt Y n ∧
      (∀ i<n,bitAt Y i∧(bitAt F i↔bitAt Y (n+1+i))) ∧
      (∀ i<m,bitAt a i↔bitAt Y (n+1+n+i)) := by
  simp [pairRecord,NativeFormula.and,NativeFormula.not,NativeFormula.iff,imp,eq,len,bit,all,lt,free,
    dynN,add,succ,NativeFormula.one,Eval,evalTerm,listModel,lowerNums,lowerStrs,push,bitAt,
    Nat.lt_iff_le_and_ne,iff_def]

theorem outputRecord_eval (q b n T l m : Nat) (E Z F O Y a : Bits) :
    Eval listModel (lowerNums listModel q b n T l m) (lowerStrs listModel E Z F O Y a) outputRecord↔
      l≤T∧bitAt Z (finalOutLength q b n T l)∧O.length=l+1∧bitAt O l∧
      (∀ i<l,bitAt O i↔bitAt Z (finalOutBit q b n T i)) := by
  simp [outputRecord,NativeFormula.and,NativeFormula.iff,imp,eq,len,bit,all,lt,le,free,
    dynQ,dynB,dynN,dynT,dynBase,dynRankSize,dynRowSize,dynOutLen,dynOutBit,dynOutBase,dynCellBase,dynHeadBase,
    dynK,add,mul,succ,numeral,NativeFormula.one,Eval,evalTerm,listModel,lowerNums,lowerStrs,push,bitAt,
    Nat.lt_iff_le_and_ne,iff_def,eval_natTerm_expanded,finalOutLength,finalOutBit,rowBaseN,outBase,cellBase,cellWidth,
    headBase,headWidth,tapes,outWidth,stateWidth,inWidth,Nat.add_assoc,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm]

theorem marked_of_length_bit (B : Bits) (n : Nat) (hl : B.length=n+1) (hb : bitAt B n) :
    B=mark (B.take n) ∧ (B.take n).length=n := by
  have hm : B[n]?=some true := by
    unfold bitAt at hb
    cases he:B[n]? <;> simp_all [List.getD_eq_getElem?_getD]
  have hdrop : B.drop n=[true] := by
    rw [List.drop_eq_getElem_cons (l:=B) (i:=n) (by omega : n<B.length)]
    have hnil:B.drop (n+1)=[] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hnil]
    rw [List.getElem?_eq_getElem (by omega : n<B.length)] at hm
    rw [Option.some.inj hm]
  refine ⟨?_,by simp [List.length_take,Nat.min_eq_left (by omega : n≤B.length)]⟩
  unfold mark
  rw [←hdrop,List.take_append_drop]

theorem outputRecord_forces (L : Layout) (H : Fits L) (F Z O Y a : Bits) (T l m : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T Z=true)
    (ho : Eval listModel (lowerNums listModel L.q (width L.q) F.length T l m)
      (lowerStrs listModel (marked L) Z (mark F) O Y a) outputRecord) :
    O=mark (runAt L F T T).output := by
  obtain ⟨hl,hb,hO,hm,hbits⟩:=(outputRecord_eval _ _ _ _ _ _ _ _ _ _ _ _).mp ho
  obtain ⟨hbound,hlen,he⟩:=supplied_output_exact L H F Z T hc
  have heL : l=(runAt L F T T).output.length := (hlen l hl).mp hb
  obtain ⟨hO',hL⟩:=marked_of_length_bit O l hO hm
  rw [hO']
  congr 1
  apply List.ext_getElem
  · omega
  · intro i hi hi'
    have hlt:i<l := hL ▸ hi
    have hb' := hbits i hlt
    have hphys:=he i hi'
    unfold bitAt at hb'
    rw [hphys] at hb'
    have ho':O.getD i false=O[i]'(by omega) := by simp [List.getD_eq_getElem?_getD,show i<O.length by omega]
    have hval:(runAt L F T T).output.getD i false=(runAt L F T T).output[i] := by
      simp [List.getD_eq_getElem?_getD,hi']
    rw [ho',hval] at hb'
    rw [List.getElem_take]
    exact Bool.eq_iff_iff.mpr hb'

#print axioms clockE_eval
#print axioms pairRecord_eval
#print axioms outputRecord_eval
#print axioms marked_of_length_bit
#print axioms outputRecord_forces
end
end PaperI.HardNative
