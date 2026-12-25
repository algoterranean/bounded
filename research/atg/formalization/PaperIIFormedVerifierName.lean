import PaperIIFormedVerifierComplete
/-! The actual fourth intrinsic native predicate name, not a
hypothesis about existence of an equivalent verifier. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.FormedVerifierName
open ATG.PaperII.FormedVerifierRecursion ATG.PaperII.FormedVerifierComplete
open ATG.PaperII.MarkedTypedBridge ATG.PaperII.NativeNamesAssembly
open ATG.PaperII.LiteralNativeSentence
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler
open ATG.GrammarVPVNamed ATG.GrammarVPVLanguage ATG.GrammarRecords
noncomputable section
abbrev Bits := PaperI.Native.Bits
abbrev T0 := prepend VCtx
abbrev T1 := prepend T0
abbrev T2 := prepend T1
abbrev T3 := prepend T2

-- h,n,l,dummy,F,A
def recInput : ∀ j:Fin 4,CTerm 6 T3 ((prepend Arg) j) :=
  Fin.cases (motive:=fun j=>CTerm 6 T3 ((prepend Arg) j)) (clen (.var 4))
    (Fin.cases (.var 2) (Fin.cases (.var 4) (fun _=>.var 5)))

def recTerm : CTerm 6 T3 .str := .app recCode recInput

def mat : CMatrix 6 T3 :=
  cand (clt zT (clen (.var 4)))
    (cand (.equal (cplus (.var 2) oT) (clen (.var 5)))
      (.equal (clen recTerm)
        (baseTerm (.add (.add (.mul (constB 140) (.sizeVar 1))
          (.mul (constB 14) (.sizeVar 0))) (constB 9)))))

def body : BFormula T0 :=
  .ex (.sizeVar 2) (.ex (.add (.sizeVar 0) .one) (.ex (constB 2) (.atom mat)))

def formedV : Code 2 VCtx .num := decision (compile body)

theorem recInput_exact (x:Env VCtx) (l n h:Nat) :
    (fun j=>eval (extend h (extend n (extend l (extend 0 x)))) (realizeTerm (recInput j)))=
      extend (x 0).val.length (extend l x) := by
  funext j
  fin_cases j <;> rfl

theorem mat_exact (x:Env VCtx) (l n h:Nat) :
    satisfies (extend h (extend n (extend l (extend 0 x)))) (realizeMatrix mat) ↔
      0<(x 0).val.length ∧ l+1=(x 1).val.length ∧
      ((realizeCode recCode).run (extend (x 0).val.length (extend l x))).val.length=
        140*n+14*h+9 := by
  unfold mat
  rw [sat_and,sat_and,sat_lt]
  change (0<(x 0).val.length ∧ l+1=(x 1).val.length ∧
    ((realizeCode recCode).run (fun j=>eval (extend h (extend n (extend l (extend 0 x)))) (realizeTerm (recInput j)))).val.length=
      eval _ (realizeTerm (baseTerm (.add (.add (.mul (constB 140) (.sizeVar 1)) (.mul (constB 14) (.sizeVar 0))) (constB 9))))) ↔ _
  rw [recInput_exact,baseTerm_value]
  simp only [Base.op,badd,bmul,constB_eval]
  rfl

theorem formedV_search (x:Env VCtx) :
    (realizeCode formedV).run x=1 ↔ ∃ l<(x 1).val.length,∃ n≤l,∃ h≤1,
      0<(x 0).val.length ∧ l+1=(x 1).val.length ∧
      ((realizeCode recCode).run (extend (x 0).val.length (extend l x))).val.length=
        140*n+14*h+9 := by
  rw [formedV,decision_one,compile_correct]
  simp only [body,bsat,Base.op,badd,bvar,bconst]
  change (∃ l<(x 1).val.length,∃ n<l+1,
    ∃ h<(constB 2).op.run (extend n (extend l (extend 0 x))),
      satisfies (extend h (extend n (extend l (extend 0 x)))) (realizeMatrix mat)) ↔ _
  simp only [constB_eval,Nat.lt_succ_iff,mat_exact]

theorem formedV_exact (x:Env VCtx) :
    (realizeCode formedV).run x=1 ↔ markedVerify (x 0) (x 1) := by
  rw [formedV_search]
  constructor
  · rintro ⟨l,hl,n,hn,h,hh,hF,ha,he⟩
    have hneF:(x 0).val≠[]:=List.length_pos_iff.mp hF
    have hnea:(x 1).val≠[]:=List.length_pos_iff.mp (by omega)
    let F:=rawOf (x 0)
    let a:=rawOf (x 1)
    have hx:x=(![markedStr F,markedStr a]:Env VCtx):=by
      funext j; fin_cases j
      · exact (marked_raw (x 0) hneF).symm
      · exact (marked_raw (x 1) hnea).symm
    have hla:l=a.length:=by rw [hx] at ha; change l+1=(PaperI.Native.mark a).length at ha; simp [PaperI.Native.mark] at ha; exact ha
    subst l
    rw [hx] at he
    exact ⟨hneF,hnea,(run_verifies a F).mp ⟨n,hn,h,hh,he⟩⟩
  · rintro ⟨hF,ha,hv⟩
    let F:=rawOf (x 0)
    let a:=rawOf (x 1)
    have hx:x=(![markedStr F,markedStr a]:Env VCtx):=by
      funext j; fin_cases j
      · exact (marked_raw (x 0) hF).symm
      · exact (marked_raw (x 1) ha).symm
    obtain ⟨n,hn,h,hh,he⟩:=(run_verifies a F).mpr hv
    rw [hx]
    exact ⟨a.length,by simp [markedStr,PaperI.Native.mark],n,hn,h,hh,
      by simp [markedStr,PaperI.Native.mark],by simp [markedStr,PaperI.Native.mark],he⟩

def nativeNames : NativeNames := assemble formedV formedV_exact

#print axioms recInput_exact
#print axioms mat_exact
#print axioms formedV_search
#print axioms formedV_exact
#print axioms nativeNames
end
end ATG.PaperII.FormedVerifierName
