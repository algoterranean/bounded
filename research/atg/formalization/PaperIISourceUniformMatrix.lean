import PaperIISourceEnvClosure
import PaperIIProducerAssembly

/-! Uniform compilation for finite standard terms and open matrices
from actual native operation realizers. Formula equality is exact
canonical value equality and implication uses actual decision
complement/disjunction. These compilers are independent of large-set
representative choices. -/
namespace ATG.PaperII.SourceUniformMatrix
open PaperI.Native PCMKernelClosure
open SourceNativeEnv
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes

def UniformTerm {k : Nat} {arg : Fin k→Ty} {s : Ty} (t : Term arg s) : Prop :=
  ∃ h:Word→Word,WRep h ∧ ∀ a,h (encodeEnv a)=encodeCar s (eval a t)

def UniformMatrix {k : Nat} {arg : Fin k→Ty} (p : Matrix arg) : Prop :=
  ∃ h:Word→Bool,BRep h ∧ ∀ a,h (encodeEnv a)=true ↔ satisfies a p

def NativeTerms {k : Nat} {arg : Fin k→Ty} : {s : Ty}→Term arg s→Prop
  | _,.var _=>True
  | _,.app f ts=>UniformOp f ∧ ∀ j,NativeTerms (ts j)

def NativeMatrices {k : Nat} {arg : Fin k→Ty} : Matrix arg→Prop
  | .falsum=>True
  | .equal a b=>NativeTerms a ∧ NativeTerms b
  | .impl p q=>NativeMatrices p ∧ NativeMatrices q

theorem encodeCar_inj (s : Ty) (a b : Car s) :
    encodeCar s a=encodeCar s b ↔ a=b := by
  constructor
  · intro h
    cases s
    · have he:=congrArg List.length h
      simpa [encodeCar] using he
    · apply Subtype.ext
      exact h
  · intro h
    rw [h]

theorem ofFn_rep {k : Nat} (f : Fin k→Word→Word) (h:∀ j,WRep (f j)) :
    WRep (fun x=>ConePack.encode (List.ofFn (fun j=>f j x))) := by
  induction k with
  | zero=>simpa only [List.ofFn_zero,ConePack.encode] using ProducerBasic.const_rep [true]
  | succ k ih=>
    simpa only [List.ofFn_succ,ConePack.encode] using
      ProducerAssembly.pair_marked_rep (f 0) _ (h 0) (ih (fun j=>f j.succ) (fun j=>h j.succ))

theorem var_uniform {k : Nat} {arg : Fin k→Ty} (j:Fin k) :
    UniformTerm (.var j : Term arg (arg j)) :=
  ⟨PCMRecordFields.nth j.val,PCMRecordFields.nth_rep j.val,fun a=>projection a j⟩

theorem app_uniform {k m : Nat} {arg : Fin k→Ty} {ctx : Fin m→Ty} {s : Ty}
    (f : Op m ctx s) (ts : (j:Fin m)→Term arg (ctx j))
    (hf:UniformOp f) (ht:∀ j,UniformTerm (ts j)) :
    UniformTerm (.app f ts) := by
  classical
  obtain ⟨G,hG,hGe⟩:=hf
  choose H hH hHe using ht
  let pack:=fun x=>ConePack.encode (List.ofFn (fun j=>H j x))
  refine ⟨fun x=>G (pack x),PCMWordCompFull.wordComp G _ hG (ofFn_rep H hH),?_⟩
  intro a
  have he:pack (encodeEnv a)=encodeEnv (fun j=>eval a (ts j)):=by
    change ConePack.encode (List.ofFn (fun j=>H j (encodeEnv a)))=ConePack.encode (List.ofFn (fun j=>encodeCar (ctx j) (eval a (ts j))))
    have h: (fun j=>H j (encodeEnv a))=fun j=>encodeCar (ctx j) (eval a (ts j)) := funext (fun j=>hHe j a)
    exact congrArg (fun v:Fin m→Word=>ConePack.encode (List.ofFn v)) h
  change G (pack (encodeEnv a))=encodeCar s (f.run (fun j=>eval a (ts j)))
  rw [he,hGe]

theorem term_uniform {k : Nat} {arg : Fin k→Ty} {s : Ty} (t:Term arg s)
    (h:NativeTerms t) : UniformTerm t := by
  induction t with
  | var j=>exact var_uniform j
  | app f ts ih=>exact app_uniform f ts h.1 (fun j=>ih j (h.2 j))

theorem falsum_uniform {k : Nat} {arg : Fin k→Ty} : UniformMatrix (.falsum : Matrix arg) := by
  have hf:BRep (fun _=>false):=by
    have h:=PCMBooleanComp.boolComp _ (fun _=>[true]) (PCMRecordLocal.eqConst_rep []) (ProducerBasic.const_rep [true])
    simpa [PCMRecordLocal.eqConst] using h
  exact ⟨fun _=>false,hf,by intro a;simp [satisfies]⟩

theorem equal_uniform {k : Nat} {arg : Fin k→Ty} {s : Ty} (t u:Term arg s)
    (ht:UniformTerm t) (hu:UniformTerm u) : UniformMatrix (.equal t u) := by
  obtain ⟨F,hF,hFe⟩:=ht
  obtain ⟨G,hG,hGe⟩:=hu
  refine ⟨PCMRecordHeadStep.eqW F G,PCMRecordHeadStep.eqW_rep F G hF hG,?_⟩
  intro a
  simp only [PCMRecordHeadStep.eqW,eqPair,left_pair,right_pair,beq_iff_eq,hFe,hGe,satisfies]
  exact encodeCar_inj s _ _

theorem impl_uniform {k : Nat} {arg : Fin k→Ty} (p q:Matrix arg)
    (hp:UniformMatrix p) (hq:UniformMatrix q) : UniformMatrix (.impl p q) := by
  obtain ⟨F,hF,hFe⟩:=hp
  obtain ⟨G,hG,hGe⟩:=hq
  refine ⟨fun x=> (!F x) || G x,PCMBooleanClosure.disjunction _ _ (PCMBooleanClosure.complement _ hF) hG,?_⟩
  intro a
  change ((!F (encodeEnv a)) || G (encodeEnv a))=true ↔ (satisfies a p→satisfies a q)
  rw [←hFe,←hGe]
  cases F (encodeEnv a) <;> cases G (encodeEnv a) <;> decide

theorem matrix_uniform {k : Nat} {arg : Fin k→Ty} (p:Matrix arg) (h:NativeMatrices p) :
    UniformMatrix p := by
  induction p with
  | falsum=>exact falsum_uniform
  | equal a b=>exact equal_uniform a b (term_uniform a h.1) (term_uniform b h.2)
  | impl a b ihj ihk=>exact impl_uniform a b (ihj h.1) (ihk h.2)

#print axioms encodeCar_inj
#print axioms ofFn_rep
#print axioms var_uniform
#print axioms app_uniform
#print axioms term_uniform
#print axioms falsum_uniform
#print axioms equal_uniform
#print axioms impl_uniform
#print axioms matrix_uniform
end ATG.PaperII.SourceUniformMatrix
