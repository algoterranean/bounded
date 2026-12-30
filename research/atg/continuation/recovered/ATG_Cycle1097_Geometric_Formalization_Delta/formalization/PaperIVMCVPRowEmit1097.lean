import PaperIVMCVPRowSyntax1097
import PaperIVBalancedPad1085

namespace ATG.PaperIVMCVPRowEmit1097
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1081 ATG.PaperIVBalanced1083 ATG.PaperIVBalanced1085
open ATG.PaperIVMCVPChartRead1096 ATG.PaperIVMCVPProjection1096 ATG.PaperIVMCVPAssembly1096 ATG.PaperIVMCVPRowSyntax1097
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def coordE (j:Nat)(a b c:E):E:=if j=0 then a else if j=1 then b else c
def coordM {M:Model}(j:Nat)(a b c:M.Num):M.Num:=if j=0 then a else if j=1 then b else c

def tableBitE (u r m g d:E)(j:Nat):P :=
  existsN m fun k=>and (lt k m) (existsN r fun a=>existsN r fun b=>existsN r fun c=>existsN one fun tag=>
    and (eq u (index r k (coordE j a b c))) (rowRelE g d k a b c tag))
def tagBitE (u r g d:E):P :=
  existsN r fun a=>existsN r fun b=>existsN r fun c=>rowRelE g d u a b c one
def markedTableE (u r m g d:E)(j:Nat):P :=
  or (eq u (mul m (dim r))) (tableBitE u r m g d j)
def markedTagE (u r m g d:E):P :=
  or (eq u m) (tagBitE u r g d)

def TableBit (M:Model)(E G I:M.Str)(g d r m u:M.Num)(j:Nat):Prop :=
  ∃ k,strict M k m∧∃ a,M.le a r∧∃ b,M.le b r∧∃ c,M.le c r∧∃ tag,M.le tag M.one∧
    u=indexM M r k (coordM j a b c)∧LayerRow M E G I g d k a b c tag

def TagBit (M:Model)(E G I:M.Str)(g d r k:M.Num):Prop :=
  ∃ a,M.le a r∧∃ b,M.le b r∧∃ c,M.le c r∧LayerRow M E G I g d k a b c M.one

theorem table_bit_sem (M:Model)(n:NEnv M)(E G I:M.Str)(j:Nat):
    Eval M n (dataEnv E G I) ((markedTableE (free 0) (free 1) (free 2) (free 3) (free 4) j) 0)↔
      n 0=M.mul (n 2) (suc M (n 1)) ∨ TableBit M E G I (n 3) (n 4) (n 1) (n 2) (n 0) j :=by
  by_cases h0:j=0 <;> by_cases h1:j=1 <;>
    simp [markedTableE,tableBitE,TableBit,coordE,coordM,h0,h1,rowRelE,zeroRowE,initRowE,startRowE,stepRowE,LayerRow,
      TagMatches,tagE,AndRow,andRowE,OrRow,orRowE,accE,accAddr,predE,PrevWire,maskE,MaskedWire,edgeE,edgeBit,kindE,
      spanE,blockE,initE,finalE,spanM,blockM,initM,finalM,dataEnv,index,indexM,dim,
      free,zero,one,add,mul,succ,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      PaperI.NativeFormula.not,existsN,Eval,evalTerm,push,pairE,pairT_model,evalNatTerm_generic,numeral,nv,strict,suc,←and_assoc]

theorem tag_bit_sem (M:Model)(n:NEnv M)(E G I:M.Str):
    Eval M n (dataEnv E G I) ((markedTagE (free 0) (free 1) (free 2) (free 3) (free 4)) 0)↔
      n 0=n 2 ∨ TagBit M E G I (n 3) (n 4) (n 1) (n 0) :=by
  simp [markedTagE,tagBitE,TagBit,rowRelE,zeroRowE,initRowE,startRowE,stepRowE,LayerRow,
      TagMatches,tagE,AndRow,andRowE,OrRow,orRowE,accE,accAddr,predE,PrevWire,maskE,MaskedWire,edgeE,edgeBit,kindE,
      spanE,blockE,initE,finalE,spanM,blockM,initM,finalM,dataEnv,
      free,zero,one,add,mul,succ,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      PaperI.NativeFormula.not,existsN,Eval,evalTerm,push,pairE,pairT_model,evalNatTerm_generic,numeral,nv,strict,suc,←and_assoc]

def Emit (M:Model)(E G I:M.Str)(g d r m:M.Num)(q:SEnv M):Prop :=
  (∀ j,j<3→ M.length (q j)=suc M (M.mul m (suc M r)) ∧ M.bit (M.mul m (suc M r)) (q j)∧
    ∀ u,strict M u (M.mul m (suc M r))→(M.bit u (q j)↔TableBit M E G I g d r m u j))∧
  (M.length (q 3)=suc M m∧M.bit m (q 3)∧∀ k,strict M k m→(M.bit k (q 3)↔TagBit M E G I g d r k))

theorem emit_raw_tables (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d r m:M.Num):
    ∃ q,Emit M E G I g d r m q :=by
  let s:=dataEnv E G I
  let F:=basic_facts M HV s
  let n:NEnv M:=fun j=>if j=0 then r else if j=1 then m else if j=2 then g else d
  let B:=M.mul m (suc M r)
  have make(j:Nat):∃ X:M.Str,M.length X=suc M B∧M.bit B X∧
      ∀ u,strict M u B→(M.bit u X↔TableBit M E G I g d r m u j) :=by
    obtain ⟨X,hL,h⟩:=comprehension_of_satisfies M HV
      ((markedTableE (free 0) (free 1) (free 2) (free 3) (free 4) j) 0) n s (suc M B)
    have hh(u:M.Num)(hu:strict M u (suc M B)):M.bit u X↔u=B∨TableBit M E G I g d r m u j:=
      (h u hu).trans (table_bit_sem M (push u n) E G I j)
    have hm:M.bit B X:=(hh _ ((F.B11 _ _).mp (le_refl F B))).mpr (Or.inl rfl)
    refine ⟨X,F.B7 _ _ hL (suc_le_of_strict F _ _ (F.L1 _ _ hm)),hm,?_⟩
    intro u hu
    rw [hh _ ((F.B11 _ _).mp hu.1)]
    exact ⟨fun h=>h.resolve_left hu.2,Or.inr⟩
  obtain ⟨A,hA⟩:=make 0
  obtain ⟨B',hB⟩:=make 1
  obtain ⟨C,hC⟩:=make 2
  obtain ⟨D,hL,h⟩:=comprehension_of_satisfies M HV
    ((markedTagE (free 0) (free 1) (free 2) (free 3) (free 4)) 0) n s (suc M m)
  have hh(k:M.Num)(hk:strict M k (suc M m)):M.bit k D↔k=m∨TagBit M E G I g d r k :=
    (h k hk).trans (tag_bit_sem M (push k n) E G I)
  have hm:M.bit m D:=(hh _ ((F.B11 _ _).mp (le_refl F m))).mpr (Or.inl rfl)
  refine ⟨fun j=>if j=0 then A else if j=1 then B' else if j=2 then C else D,?_,?_⟩
  · intro j hj
    have hj':j=0∨j=1∨j=2:=by omega
    rcases hj' with rfl|rfl|rfl
    · exact hA
    · exact hB
    · exact hC
  · refine ⟨F.B7 _ _ hL (suc_le_of_strict F _ _ (F.L1 _ _ hm)),hm,?_⟩
    intro k hk
    change M.bit k D↔TagBit M E G I g d r k
    rw [hh _ ((F.B11 _ _).mp hk.1)]
    exact ⟨fun h=>h.resolve_left hk.2,Or.inr⟩

#print axioms table_bit_sem
#print axioms tag_bit_sem
#print axioms emit_raw_tables
end ATG.PaperIVMCVPRowEmit1097
