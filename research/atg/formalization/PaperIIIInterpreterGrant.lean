import PaperIIIInterpreterCode
import PaperIIINativeCeiling

namespace ATGPaperIIIInterpreterGrant
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIIGenericScanHost ATGPaperIIICNClosedGuard ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIINativeCeiling ATGPaperIIINativeStaticChecker ATGPaperIIINativeOnly
open ATGPaperIIIInterpreterCode

def hostArea : NTerm := .mul (numeral 24 0) (.var 1)
def hostBody : Formula :=
  subBound (fun i=>if i=0 then .var 0 else .var 2) (fun _=>3) hostMatrix

/-- Original marked tautology host, explicitly stored in string slot 2;
    slot 3 is the arbitrary source word of block data bits. -/
def hostCheck : Formula :=
  .and (.eq (.length 2) (.add hostArea .one)) (.and (.bit hostArea 2)
    (.allLE hostArea (.and (.implies (.bit (.var 0) 2) hostBody)
                        (.implies hostBody (.bit (.var 0) 2)))))

def HostSem (M : Model) (x : M.Num) (F X : M.Str) :=
  let A:=M.mul (nv M 24) x
  M.length F=suc M A ∧ M.bit A F ∧
    ∀ u,M.le u A→(M.bit u F ↔ Eval M (pairEnv u x) (fun _=>X) hostMatrix)

theorem host_body_sem (M : Model) (n : NEnv M) (s : SEnv M) (u : M.Num) :
    Eval M (push u n) s hostBody ↔ Eval M (pairEnv u (n 1)) (fun _=>s 3) hostMatrix := by
  unfold hostBody
  rw [eval_subBound]
  have hn : subNEnv M (push u n) s (fun i=>if i=0 then .var 0 else .var 2)=pairEnv u (n 1) := by
    funext i
    by_cases hi:i=0 <;> simp [hi,subNEnv,evalTerm,push,pairEnv]
  rw [hn];rfl

theorem host_check_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s hostCheck ↔ HostSem M (n 1) (s 2) (s 3) := by
  simp only [hostCheck,hostArea,HostSem,Eval,evalTerm,evalNatTerm_generic,numeral]
  change (_ ∧ _ ∧ ∀ u, _ → (_ → Eval M (push u n) s hostBody) ∧
      (Eval M (push u n) s hostBody → _)) ↔ _
  simp only [host_body_sem,push,if_true]
  constructor
  · rintro ⟨hL,hM,H⟩
    exact ⟨hL,hM,fun u hu=>⟨(H u hu).1,(H u hu).2⟩⟩
  · rintro ⟨hL,hM,H⟩
    exact ⟨hL,hM,fun u hu=>⟨(H u hu).mp,(H u hu).mpr⟩⟩

theorem host_full_create (M : Model) (HV : Satisfies M V0.Axiom) (x : M.Num) (X : M.Str) :
    ∃ F,HostSem M x F X := by
  let s : SEnv M := fun _=>X
  let BF:=basic_facts M HV s
  let A:=M.mul (nv M 24) x
  obtain ⟨F,hL,H⟩:=comprehension_of_satisfies M HV hostMatrix (fun _=>x) s (suc M A)
  have hEq (u : M.Num) : push u (fun _=>x)=pairEnv u x := by funext i; cases i <;> rfl
  have hA : M.bit A F := by
    apply (H A ⟨le_suc BF _ _ (le_refl BF _),neq_suc_self BF _⟩).mpr
    exact Or.inl rfl
  refine ⟨F,BF.B7 _ _ hL (suc_le_of_strict BF _ _ (BF.L1 _ _ hA)),hA,?_⟩
  intro u hu
  have hh : strict M u (suc M A) := by
    refine ⟨le_suc BF _ _ hu,?_⟩
    intro he
    exact not_suc_le_self BF A (he ▸ hu)
  simpa only [hEq] using H u hh

def prefixCheck (C : Code) : Formula :=
  subBound (fun j=>if j=0 then numeral C.q 0 else if j=1 then numeral (width C.q) 0
    else if j=2 then hostArea else .add .one (.mul (numeral 24 0) (.var 0)))
    (fun j=>if j=0 then 1 else if j=1 then 0 else 2) (validNativeTraceFormula .search)

/-- Original guard free r,x,hr,hx; input block-source word X is slot 0.
    Three existential strings only: actual marked F, actual marked fixed
    E, actual chronological W. Code/host strings are V0-definable and
    uniquely determined; only the native history is a new resource. -/
def prefixGrant (p d : Nat) (E0 : Bits) (C : Code) : FullFormula :=
  .implies (.bounded (pureGuard cnExp p d))
    (.someS (.someS (.someS (.bounded
      (.and hostCheck (.and (fixedWordMatrix E0 1) (prefixCheck C)))))))

def BGrant (p d : Nat) : FullFormula := prefixGrant p d BMarked BCode

theorem prefix_check_sem (M : Model) (C : Code) (n : NEnv M) (s : SEnv M) :
    Eval M n s (prefixCheck C) ↔
      Eval M (env (nv M C.q) (nv M (width C.q)) (M.mul (nv M 24) (n 1)) (timeM M (n 0)))
        (strings (s 1) (s 0) (s 2)) (validNativeTraceFormula .search) := by
  unfold prefixCheck
  rw [eval_subBound]
  have hn : subNEnv M n s (fun j=>if j=0 then numeral C.q 0 else if j=1 then numeral (width C.q) 0
      else if j=2 then hostArea else .add .one (.mul (numeral 24 0) (.var 0)))=
      env (nv M C.q) (nv M (width C.q)) (M.mul (nv M 24) (n 1)) (timeM M (n 0)) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;>
      simp [subNEnv,env,h0,h1,h2,numeral,evalNatTerm_generic,evalTerm,hostArea,timeM] <;> rfl
  have hs : subSEnv M s (fun j=>if j=0 then 1 else if j=1 then 0 else 2)=
      strings (s 1) (s 0) (s 2) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [subSEnv,strings,h0,h1]
  rw [hn,hs]

/-- Every fixed ordinary legal native code has the exact block-prefix
    grant in TV0 over the original pure guard. -/
theorem TV0_prefix_grant (M : Model) (hTV : Satisfies M TV0Axiom) (p d : Nat)
    (E0 : Bits) (C : Code) (hp : parseMarked .search E0=some C) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (prefixGrant p d E0 C) := by
  intro n s hg
  let HV : Satisfies M V0.Axiom := fun z hz=>hTV z (Or.inl hz)
  obtain ⟨F,hF⟩:=host_full_create M HV (n 1) (s 0)
  obtain ⟨body,he,hq,hbody,hrows,hlegal⟩:=parseMarked_exact hp
  have hmark : ∃ k,E0.length=k+1 ∧ bitAt E0 k := by
    let L := List.replicate C.q true++false::body
    refine ⟨L.length,?_ ,?_⟩
    · rw [he]; simp [L,mark,Nat.add_assoc]
    · rw [he]; change bitAt (mark L) L.length; simp [mark,bitAt]
  obtain ⟨E,hE,hw⟩:=fixedWord_create M HV E0 s hmark
  let ss:=push E (push F s)
  have hWrd:=word_matrix_model M HV n (push F (push E s)) E0 1 (hw n _ 1 rfl)
  obtain ⟨W,hW⟩:=TV0_native_valid M HV hTV C E0 hp E F hE hWrd.1
      (M.mul (nv M 24) (n 1)) (timeM M (n 0)) hF.1 hF.2.1
  refine ⟨F,E,W,?_,?_,?_⟩
  · exact (host_check_sem M n (push W ss)).mpr hF
  · exact hw n (push W ss) 1 rfl
  · exact (prefix_check_sem M C n (push W ss)).mpr hW

theorem TV0_BGrant (M : Model) (hTV : Satisfies M TV0Axiom) (p d : Nat) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p d) :=
  TV0_prefix_grant M hTV p d BMarked BCode BCode_valid

end ATGPaperIIIInterpreterGrant
#print axioms ATGPaperIIIInterpreterGrant.host_body_sem
#print axioms ATGPaperIIIInterpreterGrant.host_check_sem
#print axioms ATGPaperIIIInterpreterGrant.host_full_create
#print axioms ATGPaperIIIInterpreterGrant.prefix_check_sem
#print axioms ATGPaperIIIInterpreterGrant.TV0_prefix_grant
#print axioms ATGPaperIIIInterpreterGrant.TV0_BGrant
