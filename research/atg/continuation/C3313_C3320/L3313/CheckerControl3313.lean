import PlusNumericExact2709
namespace ATG.PAResearch.L3313
open PNP.Meta.PA ATG.PAResearch.L2677 ATG.PAResearch.L2701
def p3313:Nat:=Encodable.encode ([(7,[gnumTerm (.zero)])] : List Line)
def refl3313:DFormula:=.eq .zero .zero
def contra3313:DFormula:=ATG.PAResearch.L2693.contradictionFormula
#eval (p3313, numericProofPlus p3313 (gnumDF refl3313), numericProofPlus p3313 (gnumDF contra3313))
#eval (List.range 32).countP (fun p=>numericProofPlus p (gnumDF contra3313))
end ATG.PAResearch.L3313
