import ProofTransforms2709
namespace ATG.PAResearch.L2709
open PNP.Meta.PA Primrec ATG.PAResearch.L2677 ATG.PAResearch.L2701
set_option maxHeartbeats 1000000

def generalizeLines (p:List Line):List Line:=p++[(11,[0])]
def generalizeCode (p:Nat):Nat:=Encodable.encode (generalizeLines (Denumerable.ofNat (List Line) p))

theorem generalizeLines_PR:Primrec generalizeLines:=
  list_append.comp Primrec.id (const [(11,[0])])
theorem generalizeCode_PR:Primrec generalizeCode:=
  Primrec.encode.comp (generalizeLines_PR.comp (Primrec.ofNat (List Line)))

theorem generalizeLines_correct {p:List Line} {f:DFormula}
    (hp:checkProofPlus p (gnumDF f)=true):
    checkProofPlus (generalizeLines p) (gnumDF (.all f))=true:=by
  unfold checkProofPlus at hp
  split at hp
  · rename_i _ a r hp'
    have ha:a=f:=by
      have e:=congrArg decodeDF (of_decide_eq_true hp)
      simpa only [decodeDF_gnumDF,Option.some.injEq] using e
    subst a
    have hstep:checkLinePlus (f::r) (11,[0])=some (.all f):=by simp [checkLinePlus,checkLine]
    have hfinal:=runPlus_add_line hp' hstep
    unfold generalizeLines checkProofPlus
    rw [hfinal];simp
  · simp at hp

theorem generalizeCode_correct {p:Nat} {f:DFormula}
    (hp:numericProofPlus p (gnumDF f)=true):
    numericProofPlus (generalizeCode p) (gnumDF (.all f))=true:=by
  simp [numericProofPlus,checkNumericPlus_exact] at hp
  simpa [numericProofPlus,generalizeCode,checkNumericPlus_exact] using generalizeLines_correct hp

#print axioms generalizeCode_PR
#print axioms generalizeCode_correct
end ATG.PAResearch.L2709
