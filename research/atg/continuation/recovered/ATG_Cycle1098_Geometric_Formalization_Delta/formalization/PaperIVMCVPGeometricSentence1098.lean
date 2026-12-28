import PaperIVMCVPRankOmission1097
import PaperIVBalancedGateFormula1083
import PaperIVMCVPStandardGate1098

namespace ATG.PaperIVMCVPGeometricSentence1098
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms ATG.MonotoneTV0
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1081 ATG.PaperIVBalanced1082 ATG.PaperIVBalanced1083
open ATG.PaperIVMCVPEmitter1097 ATG.PaperIVMCVPRankOmission1097
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def acyclicFormula : Formula :=
  let m:=free 0
  (all m fun k=>imp (lt k m) (all m fun a=>all m fun b=>all m fun c=>
    imp (tripleP m k a b c) (and (le a k) (and (le b k) (eq c (succ k)))))) 0

theorem acyclic_semantics (M:Model)(n:NEnv M)(s:SEnv M):
    Eval M n s acyclicFormula ↔ AcyclicRows M (n 0) s := by
  simp [acyclicFormula,AcyclicRows,tripleP,Triple,ATG.PaperIVBalanced1083.table,tableM,index,indexM,dim,strict,all,free,
    bit,eq,le,lt,imp,PaperI.NativeFormula.and,add,mul,one,succ,Eval,evalTerm,push,evalNatTerm_generic,suc]
  constructor
  · intro h k hk hn a b c ha hb hc hA hB hC
    exact h k hk hn a ha b hb c hc hA hB hC
  · intro h k hk hn a ha b hb c hc hA hB hC
    exact h k hk hn a b c ha hb hc hA hB hC

def gateWordFormula : Formula :=
  let r:=free 0
  let m:=free 1
  let A:=ATG.PaperIVBalanced1083.area r m
  (and (eq (len 4) (succ A)) (and (bit A 4)
    (all (succ A) fun u=>imp (lt u (succ A)) (iff (bit u 4) (gateEmitBit u r m))))) 0

theorem gate_word_semantics (M:Model)(n:NEnv M)(s:SEnv M):
    Eval M n s gateWordFormula ↔ GateWord M (n 0) (n 1) s (s 4) := by
  simp [gateWordFormula,GateWord,gateEmitBit,gateSlots,GateMonomial,Slots,
    ATG.PaperIVBalanced1083.area,ATG.PaperIVBalanced1083.areaM,ATG.PaperIVBalanced1083.table,tableM,index,indexM,
    coefficient,coeffM,dim,strict,all,existsN,free,bit,eq,le,lt,imp,iff,iff_def,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,add,mul,one,zero,succ,numeral,len,Eval,evalTerm,push,evalNatTerm_generic,suc,nv]

def emittedWordFormula : Formula :=
  let r:=free 0
  let m:=free 1
  let A:=outArea r m
  (and (eq (len 1) (succ A)) (and (bit A 1)
    (all (succ A) fun u=>imp (lt u (succ A)) (iff (bit u 1) (emitBit u r m))))) 0

theorem emitted_word_semantics (M:Model)(n:NEnv M)(s:SEnv M):
    Eval M n s emittedWordFormula ↔ EmittedWord M (n 0) (n 1) (s 0) (s 1) := by
  simp [emittedWordFormula,EmittedWord,emitBit,oldMonomialBit,linkMonomialBit,outRows,outRowsM,
    outAddress,outAddressM,outArea,outAreaM,rectArea,rectAreaM,rectPos,rectPosM,coefficient,coeffM,dim,
    EmittedOld,EmittedLink,strict,all,existsN,free,bit,eq,le,lt,imp,iff,iff_def,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,add,mul,one,zero,succ,numeral,len,Eval,evalTerm,push,evalNatTerm_generic,suc,nv]

/-- Source variables: m and four table strings in left/right/output/tag order. -/
def sourceCheck : Formula :=
  .and (subBound (fun _=>.var 0) id gateWFFormula) acyclicFormula

/-- Existential body: number indices 0=D,1=m; string indices 0=O,1=I,
    2..5=source left/right/output/tag. All remaining symbols are bound. -/
def geometricBody : FullFormula :=
  .and (.bounded (subBound (fun _=>.var 1) (fun i=>if i=4 then 1 else i+2) gateWordFormula))
    (.and (.bounded ((eq (succ (free 0)) (rectArea (free 1) (free 1))) 0))
      (.and (.bounded (subBound (fun _=>.var 1) (fun i=>if i=0 then 1 else 0) emittedWordFormula))
        (FullFormula.subst (fun i=>if i=0 then .var 0 else (outRows (free 1) (free 1)) 0) id sparseRankOnly)))

/-- Literal closed totality of exact normalized rank-one geometric charts
    arising from acyclic AND/XOR circuits, not arbitrary sparse systems. -/
def geometricSentence : FullFormula :=
  .allN (.allS (.allS (.allS (.allS (.implies (.bounded sourceCheck)
    (.someN (.someS (.someS geometricBody))))))))

def ExactAcyclicGeometricTotal (M:Model):Prop :=
  ∀ m q,GateWF M m m q→AcyclicRows M m q→∃ D I O,
    GateWord M m m q I ∧ suc M D=rectAreaM M m m ∧ EmittedWord M m m I O ∧
      Holds M (numEnv D (outRowsM M m m)) (fun _=>O) sparseRankOnly

theorem source_check_semantics (M:Model)(n:NEnv M)(s:SEnv M):
    Eval M n s sourceCheck ↔ GateWF M (n 0) (n 0) s ∧ AcyclicRows M (n 0) s := by
  unfold sourceCheck
  rw [show Eval M n s (.and (subBound (fun _=>.var 0) id gateWFFormula) acyclicFormula)=
      (Eval M n s (subBound (fun _=>.var 0) id gateWFFormula) ∧ Eval M n s acyclicFormula) from rfl,
    eval_subBound,gateWF_semantics,acyclic_semantics]
  rfl

theorem sparse_rank_env (M:Model)(n:NEnv M)(s:SEnv M):
    Holds M n s sparseRankOnly ↔ Holds M n (fun _=>s 0) sparseRankOnly := by
  have hs (W:M.Str) : subSEnv M (push W s) (fun i=>if i=0 then 1 else 0)=strEnv (s 0) W := by
    funext i;by_cases hi:i=0 <;> simp [subSEnv,push,strEnv,hi]
  change (∃ W,Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseRankSpec)) ↔
    ∃ W,Eval M n (push W (fun _=>s 0)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseRankSpec)
  simp only [eval_subBound,hs,substEnv]
  rfl

theorem body_semantics (M:Model)(n:NEnv M)(s:SEnv M):
    Holds M n s geometricBody ↔
      GateWord M (n 1) (n 1) (fun i=>s (i+2)) (s 1) ∧ suc M (n 0)=rectAreaM M (n 1) (n 1) ∧
      EmittedWord M (n 1) (n 1) (s 1) (s 0) ∧
      Holds M (numEnv (n 0) (outRowsM M (n 1) (n 1))) s sparseRankOnly := by
  unfold geometricBody
  simp only [Holds,eval_subBound,gate_word_semantics,emitted_word_semantics,holds_subst,
    subNEnv,subSEnv,eq,succ,rectArea,free,add,mul,one,Eval,evalTerm,suc,rectAreaM]
  have hg : GateWord M (n 1) (n 1) (fun i=>s (if i=4 then 1 else i+2)) (s 1) ↔
      GateWord M (n 1) (n 1) (fun i=>s (i+2)) (s 1) := by
    simp [GateWord,GateMonomial,Slots,tableM]
  change (GateWord M (n 1) (n 1) (fun i=>s (if i=4 then 1 else i+2)) (s 1) ∧
    M.add (n 0) M.one=M.mul (M.add (n 1) M.one) (M.add (n 1) M.one) ∧
    EmittedWord M (n 1) (n 1) (s 1) (s 0) ∧
    Holds M (subNEnv M n s (fun i=>if i=0 then .var 0 else (outRows (free 1) (free 1)) 0)) s sparseRankOnly)↔_
  rw [hg]
  have hn:subNEnv M n s (fun i=>if i=0 then .var 0 else (outRows (free 1) (free 1)) 0)=numEnv (n 0) (outRowsM M (n 1) (n 1)) := by
    funext i;by_cases h:i=0 <;> simp [subNEnv,numEnv,h,evalTerm,outRows,outRowsM,add,mul,succ,free,one,suc]
  rw [hn]
theorem gateWF_env_iff (M:Model)(m:M.Num)(q q':SEnv M)
    (h0:q 0=q' 0)(h1:q 1=q' 1)(h2:q 2=q' 2) :
    GateWF M m m q↔GateWF M m m q' := by
  unfold GateWF Triple
  rw [h0,h1,h2]

theorem acyclic_env_iff (M:Model)(m:M.Num)(q q':SEnv M)
    (h0:q 0=q' 0)(h1:q 1=q' 1)(h2:q 2=q' 2) :
    AcyclicRows M m q↔AcyclicRows M m q' := by
  unfold AcyclicRows Triple
  rw [h0,h1,h2]

theorem gateWord_env_iff (M:Model)(m:M.Num)(q q':SEnv M)(I:M.Str)
    (h0:q 0=q' 0)(h1:q 1=q' 1)(h2:q 2=q' 2)(h3:q 3=q' 3) :
    GateWord M m m q I↔GateWord M m m q' I := by
  unfold GateWord GateMonomial Slots
  rw [h0,h1,h2,h3]

theorem closed_sentence_semantics (M:Model)(n:NEnv M)(s:SEnv M):
    Holds M n s geometricSentence↔ExactAcyclicGeometricTotal M := by
  change (∀ (m:M.Num) (Q3 Q2 Q1 Q0:M.Str),
    Eval M (push m n) (push Q0 (push Q1 (push Q2 (push Q3 s)))) sourceCheck→
      ∃ (D:M.Num) (I O:M.Str),
        Holds M (push D (push m n)) (push O (push I (push Q0 (push Q1 (push Q2 (push Q3 s)))))) geometricBody) ↔ _
  have body (m D:M.Num)(I O:M.Str)(q:SEnv M):
      Holds M (push D (push m n)) (push O (push I q)) geometricBody ↔
      GateWord M m m q I ∧ suc M D=rectAreaM M m m ∧ EmittedWord M m m I O ∧
      Holds M (numEnv D (outRowsM M m m)) (fun _=>O) sparseRankOnly := by
    rw [body_semantics,sparse_rank_env]
    rfl
  constructor
  · intro h m q hWF hA
    let q':SEnv M:=push (q 0) (push (q 1) (push (q 2) (push (q 3) s)))
    have hw':GateWF M m m q':=(gateWF_env_iff M m q q' rfl rfl rfl).mp hWF
    have ha':AcyclicRows M m q':=(acyclic_env_iff M m q q' rfl rfl rfl).mp hA
    have hp:Eval M (push m n) q' sourceCheck:=(source_check_semantics M _ _).mpr ⟨hw',ha'⟩
    obtain ⟨D,I,O,hbody⟩:=h m (q 3) (q 2) (q 1) (q 0) hp
    obtain ⟨hGate,hDim,hEmit,hRank⟩:=(body m D I O q').mp hbody
    exact ⟨D,I,O,(gateWord_env_iff M m q q' I rfl rfl rfl rfl).mpr hGate,hDim,hEmit,hRank⟩
  · intro h m Q3 Q2 Q1 Q0 hp
    let q:=push Q0 (push Q1 (push Q2 (push Q3 s)))
    obtain ⟨hWF,hA⟩:=(source_check_semantics M _ q).mp hp
    obtain ⟨D,I,O,hGate,hDim,hEmit,hRank⟩:=h m q hWF hA
    exact ⟨D,I,O,(body m D I O q).mpr ⟨hGate,hDim,hEmit,hRank⟩⟩

/-- Exact normalization recovers the same witness relation for *the actual*
    emitted coefficient word. -/
theorem actual_emitted_rank_gate_iff (M:Model)(HV:Satisfies M V0.Axiom)
    (m D:M.Num)(q:SEnv M)(I O:M.Str)(hWF:GateWF M m m q)
    (hI:GateWord M m m q I)(hD:suc M D=rectAreaM M m m)(hO:EmittedWord M m m I O):
    Holds M (numEnv D (outRowsM M m m)) (fun _=>O) sparseRankOnly ↔ ∃ W,GateWitness M m m q W := by
  obtain ⟨hL,hWidth⟩:=gate_legal M HV q m m I hI hWF
  exact (emitted_sparseRankOnly_iff M HV m m D I O hD hO hL hWidth).trans
    (gate_vector_iff M HV q m m I hI hWF)

theorem exact_total_iff_semantic (M:Model)(HV:Satisfies M V0.Axiom):
    ExactAcyclicGeometricTotal M ↔ AcyclicGeometricTotal M := by
  constructor
  · intro h m q hWF hA
    obtain ⟨D,I,O,hI,hD,hO,hRank⟩:=h m q hWF hA
    have hiff:=actual_emitted_rank_gate_iff M HV m D q I O hWF hI hD hO
    have hRank' := hRank
    obtain ⟨W,hW⟩:=hRank
    have hInput:Eval M (numEnv D (outRowsM M m m)) (strEnv O O) sparseInput := by
      change Eval M (numEnv D (outRowsM M m m)) (push W (fun _=>O))
        (subBound NTerm.var (fun i=>if i=0 then 1 else 0) sparseRankSpec) at hW
      rw [eval_subBound,substEnv M O W] at hW
      exact (sparseInput_independent M _ O O W).mpr hW.1
    exact ⟨D,outRowsM M m m,O,hInput,hiff,hRank'⟩
  · intro h m q hWF hA
    obtain ⟨_,_,_,_,hiff,hRank⟩:=h m q hWF hA
    obtain ⟨I,D,O,hI,hD,hO,_,_,he⟩:=uniform_gate_sparse_reduction M HV m m q hWF
    exact ⟨D,I,O,hI,hD,hO,he.mpr (hiff.mp hRank)⟩
theorem literal_geometric_implies_TV0 (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M)
    (h:Holds M n s geometricSentence):Satisfies M TV0Axiom := by
  exact acyclic_geometric_implies_TV0 M HV ((exact_total_iff_semantic M HV).mp
    ((closed_sentence_semantics M n s).mp h))
theorem literal_geometric_omission (M:Model)(HV:Satisfies M V0.Axiom)
    (hNot:¬Satisfies M TV0Axiom)(n:NEnv M)(s:SEnv M):
    ¬Holds M n s geometricSentence := by
  exact fun h=>hNot (literal_geometric_implies_TV0 M HV n s h)
open ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
theorem geometry_standard (n:NEnv stdCanonical)(s:SEnv stdCanonical):
    Holds stdCanonical n s geometricSentence := by
  apply (closed_sentence_semantics stdCanonical n s).mpr
  intro m q hWF hA
  obtain ⟨W,hW⟩:=ATG.PaperIVMCVPStandardGate1098.standard_gate_witness m q hWF hA
  obtain ⟨I,D,O,hI,hD,hO,_,_,he⟩:=uniform_gate_sparse_reduction stdCanonical std_satisfies_V0 m m q hWF
  exact ⟨D,I,O,hI,hD,hO,he.mpr ⟨W,hW⟩⟩
#print axioms geometry_standard
#print axioms closed_sentence_semantics
#print axioms actual_emitted_rank_gate_iff
#print axioms exact_total_iff_semantic
#print axioms literal_geometric_implies_TV0
#print axioms literal_geometric_omission
end ATG.PaperIVMCVPGeometricSentence1098

