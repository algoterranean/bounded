import ClockChange3502
namespace G3502
open G3446 G3494 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.PrefixInternal
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.PaperII.BinarySharpSAT1071
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def OffsetI (M:Model)(k:Nat):Prop:=
  ∃E:M.Str,∃d:M.Num,M.le M.one d∧ValidDecCodeI M E∧
    ∀F:M.Str,MarkedI M F→
      (OffsetClocked M true E F d k∧OrdinarySatI M F)∨
      (OffsetClocked M false E F d k∧¬OrdinarySatI M F)

theorem offset_D_equiv (M:Model)(HV:Satisfies M V0.Axiom)(HI:SigmaOneInd M):
    OffsetI M 3↔OrdinaryTDecI M:=by
  constructor
  · rintro ⟨E,d,hd,hE,h⟩
    let ss:SEnv M:=fun _=>E
    let B:=basic_facts M HV ss
    have hdd:M.le M.one (double M d):=
      le_trans B HV ss _ _ _ hd (B.B8 d d)
    refine ⟨E,double M d,hdd,hE,?_⟩
    intro F hF
    rcases h F hF with ⟨hc,hs⟩|⟨hc,hs⟩
    · exact Or.inl ⟨offset_3_to_2 M HV HI true E F d hc,hs⟩
    · exact Or.inr ⟨offset_3_to_2 M HV HI false E F d hc,hs⟩
  · rintro ⟨E,d,hd,hE,h⟩
    refine ⟨E,d,hd,hE,?_⟩
    intro F hF
    rcases h F hF with ⟨hc,hs⟩|⟨hc,hs⟩
    · exact Or.inl ⟨offset_2_to_3 M HV HI true E F d hc,hs⟩
    · exact Or.inr ⟨offset_2_to_3 M HV HI false E F d hc,hs⟩

-- Offset 3 is exactly the ordinary marked input's length plus two,
-- not an arbitrarily chosen adjacent numeral: firstRecord verifies |F|=n+1.
def PhysicalLengthClocked (M:Model)(v:Bool)(E F:M.Str)(d:M.Num):Prop:=
  ∃t q b n:M.Num,∃Z W:M.Str,
    Eval M (terminalNums M q b n t) (terminalStrings M E F Z) (PaperI.TerminalFormula.firstRecord v)∧
    Eval M (baseEnv M (M.add (M.length F) (nv M 2)) t d) (fun _=>W) clockFormula

theorem offset3_physical_length (M:Model)(HV:Satisfies M V0.Axiom)
    (v:Bool)(E F:M.Str)(d:M.Num):
    OffsetClocked M v E F d 3↔PhysicalLengthClocked M v E F d:=by
  let s:SEnv M:=fun _=>F
  let B:=basic_facts M HV s
  constructor <;> rintro ⟨t,q,b,n,Z,W,ht,hc⟩ <;> refine ⟨t,q,b,n,Z,W,ht,?_⟩
  all_goals
    have hn:M.length F=suc M n:=ht.1.2.1
    have he:M.add n (nv M 3)=M.add (M.length F) (nv M 2):=by
      rw [hn,nv_suc (M:=M) 2]
      unfold suc
      rw [add_assoc B HV s,add_comm B HV s M.one (nv M 2)]
    first | rw [←he];exact hc | rw [he];exact hc

-- Identical historical firstRecord, SAT verifier, degree binder,
-- and actual clock formula. The runtime base numeral alone changes.
def offsetFull (k:Nat)(v:Bool):FullFormula:=
  .someN (.someN (.someN (.someN (.someS (.someS (.and
    (.bounded (subBound (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)
      (fun i=>if i=0 then 3 else if i=1 then 1 else 2)
      (PaperI.TerminalFormula.firstRecord v)))
    (.bounded (subBound (fun i=>if i=0 then .add (.var 0) (PaperI.PrefixAcquire.C k) else if i=1 then .var 3 else .var 4)
      (fun _=>0) clockFormula))))))))

theorem offsetFull_exact (M:Model)(n:NEnv M)(s:SEnv M)(k:Nat)(v:Bool):
    FullFormula.Holds M n s (offsetFull k v)↔OffsetClocked M v (s 1) (s 0) (n 0) k:=by
  unfold offsetFull OffsetClocked
  simp only [FullFormula.Holds,eval_subBound]
  constructor <;> rintro ⟨t,q,b,m,Z,W,h,hclock⟩ <;> refine ⟨t,q,b,m,Z,W,?_,?_⟩
  all_goals
    have hn : subNEnv M (push m (push b (push q (push t n)))) (push W (push Z s))
      (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)=terminalNums M q b m t := by
      funext i
      unfold terminalNums
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0]
      · by_cases h1:i=1
        · simp [subNEnv,evalTerm,push,h0,h1]
        · by_cases h2:i=2 <;> simp [subNEnv,evalTerm,push,h0,h1,h2]
    have hs : subSEnv M (push W (push Z s)) (fun i=>if i=0 then 3 else if i=1 then 1 else 2)=terminalStrings M (s 1) (s 0) Z := by
      funext i;unfold terminalStrings
      by_cases h0:i=0
      · simp [subSEnv,Function.comp_def,push,h0]
      · by_cases h1:i=1 <;> simp [subSEnv,Function.comp_def,push,h0,h1]
    have hcn : subNEnv M (push m (push b (push q (push t n)))) (push W (push Z s))
      (fun i=>if i=0 then .add (.var 0) (PaperI.PrefixAcquire.C k) else if i=1 then .var 3 else .var 4)=
        baseEnv M (M.add m (nv M k)) t (n 0) := by
      funext i
      unfold baseEnv
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0,PaperI.PrefixAcquire.C,ATGPaperIIIModEntail.evalNatTerm_generic,nv]
      · by_cases h1:i=1 <;> simp [subNEnv,evalTerm,push,h0,h1]
    have hcs : subSEnv M (push W (push Z s)) (fun _=>0)=(fun _=>W) := by funext i;rfl
    first | simpa [hn,hs] using h | simpa [hcn,hcs] using hclock

def OffsetD (k:Nat):FullFormula:=
  .someS (.someN (.and (.bounded (.le .one (.var 0))) (.and validDecCodeFull
    (.allS (.implies (.bounded markedFormula)
      (.or (.and (offsetFull k true) ordinaryRawSatFull)
        (.and (offsetFull k false) (.not ordinaryRawSatFull))))))))

theorem offset_formula_exact (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M)(k:Nat):
    FullFormula.Holds M n s (OffsetD k)↔OffsetI M k:=by
  simp only [OffsetD,OffsetI,FullFormula.Holds,validDecCodeFull_semI,
    markedFormula_semI M HV,offsetFull_exact,ordinaryRawSatFull_sem,push,Eval,evalTerm]

theorem offset_formula_equiv (M:Model)(HV:Satisfies M V0.Axiom)(HI:SigmaOneInd M)(n:NEnv M)(s:SEnv M):
    FullFormula.Holds M n s (OffsetD 3)↔FullFormula.Holds M n s OrdinaryTDecFormula:=by
  exact (offset_formula_exact M HV n s 3).trans ((offset_D_equiv M HV HI).trans (OrdinaryTDecFormula_sem M HV n s).symm)

def BinaryOffset3:Form 0:=closed (OffsetD 3)

theorem binary_offset_equiv {P:Structure}(H:SmallFacts P)(HV:Satisfies (lenModel P H) V0.Axiom)
    (HI:SigmaOneInd (lenModel P H)):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryOffset3↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  unfold BinaryOffset3 BinaryTDec
  exact (literal_closed_exact P H _).trans ((offset_formula_equiv _ HV HI _ _).trans (literal_closed_exact P H _).symm)

#print axioms offset3_physical_length
#print axioms offset_D_equiv
#print axioms offsetFull_exact
#print axioms offset_formula_exact
#print axioms offset_formula_equiv
#print axioms binary_offset_equiv
end G3502
