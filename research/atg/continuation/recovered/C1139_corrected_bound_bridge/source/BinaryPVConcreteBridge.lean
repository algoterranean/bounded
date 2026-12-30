import BinaryPVLiteralGrammar
import GrammarClosedFail

/-! Concrete standard and nonstandard structures for the literal
one-sorted binary grammar sentence compiler. -/
namespace ATG.BinaryPVConcreteBridge
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.BinaryPVFormation
open ATG.BinaryPVGrammarBits ATG.BinaryPVCut ATG.StandardV0
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
noncomputable section
set_option maxHeartbeats 1000000

def stdStr (x:Nat):stdCanonical.Str:=⟨x.bits,bits_canon x⟩
theorem stdStr_inj:Function.Injective stdStr:=by
  intro x y h
  have he:=congrArg (fun s:stdCanonical.Str=>decodeBits s.val) h
  change decodeBits x.bits=decodeBits y.bits at he
  simpa only [decode_bits] using he
theorem stdStr_onto:Function.Surjective stdStr:=by
  intro s
  exact ⟨decodeBits s.val,Subtype.ext (decode_canon_bits _ s.property)⟩

theorem stdSize_onto:Function.Surjective Nat.size:=by
  intro a
  let w:=List.replicate a true
  have hw:Canon w:=by
    cases a with
    | zero=>exact Or.inl rfl
    | succ a=>
      right
      change (List.replicate (a+1) true).getLast?=some true
      induction a with
      | zero=>rfl
      | succ a ih=>simpa [List.replicate_succ] using ih
  exact ⟨decodeBits w,by rw [←Nat.size_eq_bits_len,decode_canon_bits _ hw];simp [w]⟩

def standardBridge:Bridge standardStructure stdCanonical where
  num:=Nat.size
  str:=stdStr
  mag:=id
  num_onto:=stdSize_onto
  str_onto:=stdStr_onto
  str_inj:=stdStr_inj
  mag_inj:=fun {_ _} h=>h
  zero_eq:=rfl
  one_eq:=rfl
  len_num:=fun _=>rfl
  len_str:=fun x=>(Nat.size_eq_bits_len x).symm
  add_eq:=fun _ _=>rfl
  mul_eq:=fun _ _=>rfl
  le_eq:=fun _ _=>Iff.rfl
  bit_eq:=fun a b=>by
    change evalCode bitCode ![b,a]=1↔rawBit a b.bits
    rw [bitCode_exact,rawBit_numeric]

theorem cutZero:cutCode .zero Fin.elim0=magnitude canonicalCut.zero:=by
  apply Subtype.ext
  rfl

theorem cutOne:cutCode .succ (fun _=>magnitude canonicalCut.zero)=magnitude canonicalCut.one:=by
  apply Subtype.ext
  change lift (evalCode .succ) (fun _=>standard 0)=standard 1
  rw [show (fun _:Fin 1=>standard 0)=(fun _:Fin 1=>ofSeq (fun _=>0)) by rfl,lift_seq]
  rfl

theorem cutLen (a:BNum):cutCode .len (fun _=>a)=magnitude (lengthOf a):=by
  apply Subtype.ext
  change lift (evalCode .len) (fun _=>a.val)=sizeM a.val
  rfl

theorem cutAdd (a b:canonicalCut.Num):cutCode .add ![magnitude a,magnitude b]=magnitude (canonicalCut.add a b):=by
  apply Subtype.ext
  change lift (evalCode .add) ![a.val,b.val]=addM a.val b.val
  obtain ⟨x,hx⟩:=exists_seq a.val
  obtain ⟨y,hy⟩:=exists_seq b.val
  rw [←hx,←hy]
  have he:![ofSeq x,ofSeq y]=(fun j=>ofSeq (![x,y] j)):=by
    funext j;cases j using Fin.cases <;> first | rfl | (rename_i k; rw [Fin.eq_zero k]; rfl)
  rw [he,lift_seq,addM_seq]
  rfl

theorem cutMul (a b:canonicalCut.Num):cutCode .mul ![magnitude a,magnitude b]=magnitude (canonicalCut.mul a b):=by
  apply Subtype.ext
  change lift (evalCode .mul) ![a.val,b.val]=mulM a.val b.val
  obtain ⟨x,hx⟩:=exists_seq a.val
  obtain ⟨y,hy⟩:=exists_seq b.val
  rw [←hx,←hy]
  have he:![ofSeq x,ofSeq y]=(fun j=>ofSeq (![x,y] j)):=by
    funext j;cases j using Fin.cases <;> first | rfl | (rename_i k; rw [Fin.eq_zero k]; rfl)
  rw [he,lift_seq,mulM_seq]
  rfl

def concreteBridge:Bridge cutStructure canonicalCut where
  num:=lengthOf
  str:=toStr
  mag:=magnitude
  num_onto:=lengthOf_surjective
  str_onto:=toStr_surjective
  str_inj:=toStr_injective
  mag_inj:=fun {_ _} h=>Subtype.ext (congrArg (fun x:BNum=>x.val) h)
  zero_eq:=cutZero
  one_eq:=cutOne
  len_num:=cutLen
  len_str:=fun x=>(lengthOf_exact x).symm
  add_eq:=cutAdd
  mul_eq:=cutMul
  le_eq:=fun _ _=>Iff.rfl
  bit_eq:=fun a b=>by
    change cutCode bitCode ![b,magnitude a]=magnitude canonicalCut.one↔canonicalCut.bit a (toStr b)
    exact ⟨fun h=>(bitCode_cut_exact b a).mp (congrArg Subtype.val h),
      fun h=>Subtype.ext ((bitCode_cut_exact b a).mpr h)⟩

def Ntotal:Form 0:=closed ATG.GrammarClosed.N_total
def Nfail:Form 0:=closed ATG.GrammarClosed.N_fail
def Ntree:Form 0:=closed ATG.GrammarClosedTree.N_tree

theorem Ntotal_standard:Holds standardStructure Fin.elim0 Ntotal:=by
  apply (compile_exact standardBridge _ _ _ _).mpr
  exact (ATG.GrammarClosed.N_total_semantics _ _ _).mpr ATG.GrammarClosed.std_total_false
theorem Nfail_standard:Holds standardStructure Fin.elim0 Nfail:=by
  apply (compile_exact standardBridge _ _ _ _).mpr
  exact (ATG.GrammarClosed.N_fail_semantics _ _ _).mpr ATG.GrammarClosed.std_fail_true
theorem Ntree_standard:Holds standardStructure Fin.elim0 Ntree:=by
  apply (compile_exact standardBridge _ _ _ _).mpr
  exact (ATG.GrammarClosedTree.N_tree_semantics _ _ _).mpr ATG.GrammarClosedTree.std_tree_total_false

theorem Ntotal_cut:¬Holds cutStructure Fin.elim0 Ntotal:=by
  intro h
  exact (ATG.GrammarClosed.N_total_semantics _ _ _).mp ((compile_exact concreteBridge _ _ _ _).mp h) ATG.GrammarClosed.cut_total_true
theorem Nfail_cut:¬Holds cutStructure Fin.elim0 Nfail:=by
  intro h
  exact ATG.GrammarClosed.cut_fail_false ((ATG.GrammarClosed.N_fail_semantics _ _ _).mp ((compile_exact concreteBridge _ _ _ _).mp h))
theorem Ntree_cut:¬Holds cutStructure Fin.elim0 Ntree:=by
  intro h
  exact (ATG.GrammarClosedTree.N_tree_semantics _ _ _).mp ((compile_exact concreteBridge _ _ _ _).mp h) ATG.GrammarClosedTree.cut_tree_total_true

#print axioms stdStr_inj
#print axioms stdStr_onto
#print axioms stdSize_onto
#print axioms cutZero
#print axioms cutOne
#print axioms cutLen
#print axioms cutAdd
#print axioms cutMul
#print axioms Ntotal_standard
#print axioms Nfail_standard
#print axioms Ntree_standard
#print axioms Ntotal_cut
#print axioms Nfail_cut
#print axioms Ntree_cut
end
end ATG.BinaryPVConcreteBridge
