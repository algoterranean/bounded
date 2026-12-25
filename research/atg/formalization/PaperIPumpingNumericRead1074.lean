import PaperIPumpingNumericRec1074
namespace ATG.PaperIPumpingNumericCode1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def NumericBit (M : Model) (s : SEnv M) (cap c j : M.Num) : Prop :=
  ∃ p,M.le p cap∧Rel M cnExp s j p∧LenBitM M p c

def numericBitF (cap c j : E) : P :=
  existsN cap fun p=>PaperI.NativeFormula.and (GraphAt cnExp j p) (lenBit p c)

def numericReadFormula : Formula := numericBitF (free 2) (free 1) (free 0) 0

theorem numeric_read_sem (M : Model) (s : SEnv M) (j c cap : M.Num) :
    Eval M (push j (pairEnv c cap)) s numericReadFormula↔NumericBit M s cap c j := by
  simp only [numericReadFormula,numericBitF,NumericBit,existsN,PaperI.NativeFormula.and,graphAt_eval,
    lenBit,rem,qr,PaperI.NativeFormula.or,eq,lt,free,zero,one,numeral,add,mul,Eval,evalTerm,push,pairEnv,
    if_true,if_false,Nat.one_ne_zero,evalNatTerm_generic,LenBitM,RemM,QRM,strict,nv]

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem numeric_bit_agrees {i p cap c : M.Num} (hp:M.le p cap) (H:Rel M cnExp s i p) :
    NumericBit M s cap c i↔LenBitM M p c := by
  constructor
  · rintro ⟨q,hq,hQ,hBit⟩
    exact (cn_graphLaws M HV s).functional _ _ _ hQ H ▸ hBit
  · exact fun h=>⟨p,hp,H,h⟩

theorem prefix_read_agrees {i j p q c r cap : M.Num}
    (hi:strict M j i) (hp:Rel M cnExp s i p) (hq:Rel M cnExp s j q) (hqC:M.le q cap)
    (hR:RemM M c p r) :
    NumericBit M s cap c j↔NumericBit M s cap r j := by
  obtain ⟨d,_,hd⟩:=hR
  have hL:strict M q p:=power_strict F HV s hi hq hp
  rw [numeric_bit_agrees F HV s hqC hq,numeric_bit_agrees F HV s hqC hq,hd.1,add_comm F HV s]
  exact lenBit_add_power F HV s _ _ _ (cn_image_pow2 F HV s _ _ hq) (cn_image_pow2 F HV s _ _ hp) hL d

theorem numeric_read_word (t cap c : M.Num) :
    ∃ Z,M.le (M.length Z) t∧∀ j,strict M j t→(M.bit j Z↔NumericBit M s cap c j) := by
  obtain ⟨Z,hL,hBits⟩:=comprehension_of_satisfies M HV numericReadFormula (pairEnv c cap) s t
  exact ⟨Z,hL,fun j hj=>(hBits _ hj).trans (numeric_read_sem _ _ _ _ _)⟩

theorem code_prefix_exists {i cap c : M.Num} {psi : Formula} {n : NEnv M}
    (H:CodeValid M psi n s i cap c) {j : M.Num} (hj:strict M j i) :
    ∃ p r,M.le p cap∧M.le r cap∧Rel M cnExp s j p∧RemM M c p r∧
      (NumericBit M s cap c j↔RuleEval M psi n s j r)∧
      ∀ k,strict M k j→(NumericBit M s cap c k↔NumericBit M s cap r k) := by
  obtain ⟨pI,hpI,hI,hC⟩:=H.1
  obtain ⟨p,hp,hP⟩:=powers_below F HV s cnExp (cn_graphLaws M HV s) i pI hI j hj.1
  have hpCap:=le_trans F HV s _ _ _ hp hpI
  obtain ⟨r,hR⟩:=rem_total F HV s c p ((cn_graphLaws M HV s).pos _ _ hP)
  have hrCap:M.le r cap:=by
    obtain ⟨d,_,hd⟩:=hR
    exact le_trans F HV s _ _ _ hd.2.1 hpCap
  refine ⟨p,r,hpCap,hrCap,hP,hR,(numeric_bit_agrees F HV s hpCap hP).trans (H.2 _ _ _ hj hpCap hrCap hP hR),?_⟩
  intro k hk
  obtain ⟨q,hq,hQ⟩:=powers_below F HV s cnExp (cn_graphLaws M HV s) j p hP k hk.1
  exact prefix_read_agrees F HV s hk hP hQ (le_trans F HV s _ _ _ hq hpCap) hR

#print axioms numeric_read_sem
#print axioms numeric_bit_agrees
#print axioms prefix_read_agrees
#print axioms numeric_read_word
#print axioms code_prefix_exists
end
end ATG.PaperIPumpingNumericCode1074
