import PaperIIFormedVerifierRecursion
/-! The intrinsic unary bounded recursion simulates every actual
physical formula bit, including the final marker. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.FormedVerifierComplete
open PaperI.Native ATG.PaperII.LiteralVerifier ATG.PaperII.FormedVerifierRecursion
open ATG.PaperII.MarkedTypedBridge ATG.PaperII.NativeNamesAssembly
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVFormedField
open ATG.GrammarVPVAxiomSchemas ATG.NonstandardStrings
open ATG.GrammarVPVNamed ATG.GrammarVPVLanguage ATG.GrammarRecords
noncomputable section
abbrev Bits := PaperI.Native.Bits

theorem step_len (a F : Bits) (prev : Str) (b : B) (i : Nat)
    (hb:bb a b) (hp:prev.val.length=index b) :
    ((realizeCode stepCode).run (extendSort Ty.str prev (extend i (args a F)))).val.length=
      index (readBit a b ((mark F).getD i false)) :=
  canonical_prefix_length _ _ (fun z=>next_bit a F prev b i z hb hp)

theorem run_succ (a F : Bits) (i : Nat) (b:B)
    (hb:bb a b) (hp:(run a F i).val.length=index b) :
    (run a F (i+1)).val.length=index (readBit a b ((mark F).getD i false)) := by
  have he := eq82 (realizeCode initCode) (callH (realizeCode stepCode))
    (Base.mul (constB 140) (.sizeVar 3)).op (args a F) i
  change run a F (i+1)=truncate ((realizeCode stepCode).run
    (extendSort Ty.str (run a F i) (extend i (args a F))))
    ((Base.mul (constB 140) (.sizeVar 3)).op.run (extend i (args a F))) at he
  have hcap : (Base.mul (constB 140) (.sizeVar 3) : Base (prepend ATG.PaperII.FormedVerifierRecursion.Arg)).op.run
      (extend i (args a F))=N a := by
    simp only [Base.op,bmul,constB_eval]
    change 140*(mark a).length=N a
    simp [N,mark]
  rw [hcap] at he
  rw [he,truncate_id _ _ (by rw [step_len a F _ b i hb hp]; exact Nat.le_of_lt (index_bound a _ (read_bound a b _ hb))),
    step_len a F _ b i hb hp]

theorem run_exact (a F : Bits) (i : Nat) (hi:i≤(mark F).length) :
    (run a F i).val.length=index (bitRun a ((mark F).take i) (initialB a)) := by
  induction i with
  | zero=>exact init_len a F
  | succ i ih=>
    have hj:i<(mark F).length:=by omega
    have hb:=bitRun_bound a ((mark F).take i) _ (ATG.PaperII.LiteralVerifier.initial_bound a)
    rw [run_succ a F i _ hb (ih (by omega))]
    rw [List.take_succ_eq_append_getElem hj]
    unfold bitRun
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]

theorem accept_index (a : Bits) (b:B) (hb:bb a b) :
    acceptBits b=true ↔ ∃ n≤a.length,∃ h≤1,index b=140*n+14*h+9 := by
  constructor
  · intro hac
    have hh:bitNat b.s.hit≤1:=by cases b.s.hit<;> decide
    refine ⟨b.s.n,hb.1.1,bitNat b.s.hit,hh,?_⟩
    simp [acceptBits,accepted] at hac
    simp [index,hac.1,hac.2.1,hac.2.2,bitNat]
  · rintro ⟨n,hn,h,hh,he⟩
    let b' : B := ⟨⟨n,0,decide (h=1),true⟩,2⟩
    have hb':bb a b':=by change (n≤a.length ∧ 0<5) ∧ 2<7; omega
    have he':index b'=index b:=by
      change 140*n+28*0+14*bitNat (decide (h=1))+7*bitNat true+2=_
      rw [ATG.PaperII.FormedVerifierTransition.natbit h hh,he]
      simp [bitNat]
    have hEq:b'=b:=by rw [←decode_index a b' hb',←decode_index a b hb,he']
    rw [←hEq]
    rfl

theorem run_verifies (a F : Bits) :
    (∃ n≤a.length,∃ h≤1,(run a F (mark F).length).val.length=140*n+14*h+9) ↔
      ATG.PaperII.DynamicLCC.rawV F a=true := by
  rw [run_exact a F _ (by omega),List.take_length]
  rw [← accept_index a _ (bitRun_bound a _ _ (ATG.PaperII.LiteralVerifier.initial_bound a))]
  rw [initialB,bits_eq_tokens,tokens_verify]
  rfl

#print axioms step_len
#print axioms run_succ
#print axioms run_exact
#print axioms accept_index
#print axioms run_verifies
end
end ATG.PaperII.FormedVerifierComplete
