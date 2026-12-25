import PaperIISourceNativeEnv
import PaperIIPCMTraceDimArithmetic
import PaperIIPCMConditionalWord
set_option maxHeartbeats 300000
namespace ATG.PaperII.SourceNativeArithmetic
open PaperI.Native PCMKernelClosure PCMRecordFields PCMTraceDims PCMRecordLengthOrder
open SourceNativeEnv
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation ATG.GrammarVPVBase
noncomputable section
open Classical
open ATG.GrammarVPVNamed

theorem size_encoding (s:Ty)(a:Car s):(encodeCar s a).length=size s a:=by
  cases s <;> simp [encodeCar,size]

theorem base_uniform {k:Nat}{arg:Fin k→Ty}(t:Base arg):UniformOp t.op:=by
  induction t with
  | zero => exact ⟨fun _=>[],ProducerBasic.const_rep [],fun _=>rfl⟩
  | one => exact ⟨fun _=>[true],ProducerBasic.const_rep [true],fun _=>rfl⟩
  | sizeVar j =>
    refine ⟨unaryOf (nth j.val),unaryOf_rep _ (nth_rep _),fun a=>?_⟩
    rw [unaryOf,projection,size_encoding]
    rfl
  | add a b ih₁ ih₂ =>
    obtain ⟨f,hf,ef⟩:=ih₁
    obtain ⟨g,hg,eg⟩:=ih₂
    refine ⟨addWord f g,addWord_rep _ _ hf hg,fun env=>?_⟩
    simp [addWord,unaryOf,ef env,eg env,encodeCar,Base.op,badd]
  | mul a b ih₁ ih₂ =>
    obtain ⟨f,hf,ef⟩:=ih₁
    obtain ⟨g,hg,eg⟩:=ih₂
    refine ⟨mulWord f g,mulWord_rep _ _ hf hg,fun env=>?_⟩
    unfold mulWord unaryOf PCMUnaryProduct.unaryProduct
    rw [(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]
    simp [ef env,eg env,encodeCar,Base.op,bmul]

theorem plus_uniform:UniformOp (realizeCode Code.plus):=base_uniform (.add (.sizeVar 0) (.sizeVar 1))
theorem times_uniform:UniformOp (realizeCode Code.times):=base_uniform (.mul (.sizeVar 0) (.sizeVar 1))
theorem zero_uniform:UniformOp (realizeCode Code.zero):=base_uniform .zero
theorem one_uniform:UniformOp (realizeCode Code.one):=base_uniform .one
theorem len_uniform:UniformOp (realizeCode Code.len):=base_uniform (.sizeVar 0)

theorem pred_uniform:UniformOp (realizeCode Code.pd):=by
  refine ⟨fun w=>PCMRecordHeadStep.predWord (nth 0 w),
    PCMWordCompFull.wordComp _ _ PCMRecordHeadStep.predWord_rep (nth_rep 0),fun a=>?_⟩
  have h:=projection a (0:Fin 1)
  change nth 0 (encodeEnv a)=_ at h
  change PCMRecordHeadStep.predWord (nth 0 (encodeEnv a))=_
  rw [h,PCMRecordHeadStep.predWord_tail]
  change (List.replicate (a 0) true).tail=List.replicate (a 0-1) true
  cases a 0 <;> simp [List.replicate_succ]

theorem characteristic_encode {k:Nat}{arg:Fin k→Ty}(p:Env arg→Prop)(a:Env arg):
    encodeCar .num ((characteristic p).run a)= if p a then [true] else []:=by
  classical
  by_cases h:p a <;> simp [encodeCar,characteristic,bnum,h]

theorem le_uniform : UniformOp leOp:=by
  let f:=lenLE (nth 0) (nth 1)
  refine ⟨fun w=>if f w then [true] else [],
    PCMConditionalWord.gate_rep f (fun _=>[true]) (lenLE_rep _ _ (nth_rep 0) (nth_rep 1)) (ProducerBasic.const_rep [true]),fun a=>?_⟩
  unfold leOp
  rw [characteristic_encode]
  have he:f (encodeEnv a)=true ↔ a 0≤a 1:=by
    unfold f
    have h0:=projection a (0:Fin 2)
    have h1:=projection a (1:Fin 2)
    change nth 0 (encodeEnv a)=_ at h0
    change nth 1 (encodeEnv a)=_ at h1
    rw [lenLE_exact,h0,h1]
    simp [NN,encodeCar]
  by_cases h:a 0≤a 1
  · simp [h,he.mpr h]
  · have hN:f (encodeEnv a)=false:=Bool.eq_false_iff.mpr (fun ht=>h (he.mp ht))
    simp [h,hN]

#print axioms size_encoding
#print axioms base_uniform
#print axioms plus_uniform
#print axioms times_uniform
#print axioms pred_uniform
#print axioms le_uniform
end
end ATG.PaperII.SourceNativeArithmetic
