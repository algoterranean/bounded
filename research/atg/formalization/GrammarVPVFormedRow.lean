import GrammarVPVFormedField
import GrammarVPVFormedCYK

/-! Actual formed checker of one physical marked grammar row, including
exact unused fields and epsilon/start prohibition. -/
namespace ATG.GrammarVPVFormedRow
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormation ATG.GrammarVPVLanguage ATG.GrammarVPVFormedPower
open ATG.GrammarVPVFormedField ATG.GrammarVPVAxiomSchemas
open ATG.GrammarRecords ATG.GrammarWholeFormula ATG.GrammarPhysicalRows
open ATG.GrammarRecordCheck ATG.GrammarField ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1000000

def fieldArgs {k : Nat} {ctx : Fin k→Ty} (w o cap : CTerm k ctx Ty.num)
    (G : CTerm k ctx Ty.str) : (j : Fin 4)→CTerm k ctx (prepend Arg j) :=
  fun j=>by
    refine Fin.cases ?_ (fun i=>?_) j
    · exact w
    · refine Fin.cases ?_ (fun i=>?_) i
      · exact o
      · refine Fin.cases ?_ (fun i=>?_) i
        · exact cap
        · refine Fin.cases ?_ (fun j=>Fin.elim0 j) i
          exact G

def fieldT {k : Nat} {ctx : Fin k→Ty} (w o cap : CTerm k ctx Ty.num)
    (G : CTerm k ctx Ty.str) : CTerm k ctx Ty.num :=
  clen (.app reader (fieldArgs w o cap G))

theorem fieldT_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx)
    (w o cap : CTerm k ctx Ty.num) (G : CTerm k ctx Ty.str) :
    eval x (realizeTerm (fieldT w o cap G))=
      (read (eval x (realizeTerm o)) (eval x (realizeTerm cap))
        (eval x (realizeTerm G)) (eval x (realizeTerm w))).val.length := by
  change ((realizeCode reader).run (fun j=>eval x (realizeTerm (fieldArgs w o cap G j)))).val.length=_
  unfold GrammarVPVFormedField.read
  congr 2
  apply congrArg (realizeCode reader).run
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · rfl
  · refine Fin.cases ?_ (fun i=>?_) i
    · rfl
    · refine Fin.cases ?_ (fun i=>?_) i
      · rfl
      · refine Fin.cases ?_ (fun j=>Fin.elim0 j) i
        rfl

def cor {k : Nat} {ctx : Fin k→Ty} (p q : CMatrix k ctx) := cneg (cand (cneg p) (cneg q))
theorem sat_cor {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (p q : CMatrix k ctx) :
    satisfies x (realizeMatrix (cor p q)) ↔
    satisfies x (realizeMatrix p) ∨ satisfies x (realizeMatrix q) := by
  rw [cor,sat_neg,sat_and,sat_neg,sat_neg]
  tauto

abbrev RowArg : Fin 5→Ty := ![Ty.num,Ty.num,Ty.num,Ty.num,Ty.str]
abbrev Dctx := prepend RowArg

def twoT {k : Nat} {ctx : Fin k→Ty} : CTerm k ctx Ty.num := cplus oT oT
def threeT {k : Nat} {ctx : Fin k→Ty} : CTerm k ctx Ty.num := cplus twoT oT
def Gterm : CTerm 6 Dctx Ty.str := .var 5
def qterm : CTerm 6 Dctx Ty.num := .var 1
def wterm : CTerm 6 Dctx Ty.num := .var 2
def rterm : CTerm 6 Dctx Ty.num := .var 3
def eterm : CTerm 6 Dctx Ty.num := .var 4
def startTerm : CTerm 6 Dctx Ty.num :=
  cplus (cplus qterm twoT) (cmul rterm (cplus (cmul threeT wterm) twoT))
def offsetTerm (f : CTerm 6 Dctx Ty.num) : CTerm 6 Dctx Ty.num :=
  cplus (cplus startTerm oT) (cmul f wterm)
def aTerm := fieldT wterm (offsetTerm zT) qterm Gterm
def bTerm := fieldT wterm (offsetTerm oT) qterm Gterm
def cTerm := fieldT wterm (offsetTerm twoT) qterm Gterm
def tag : CMatrix 6 Dctx := .bit startTerm Gterm
def endBit : CMatrix 6 Dctx := .bit (offsetTerm threeT) Gterm

def rowForm : CMatrix 6 Dctx :=
  cand (clt aTerm qterm)
    (cor (cand tag (cand (clt bTerm qterm) (cand (clt cTerm qterm)
      (cand (cneg endBit) (cor (.equal eterm zT)
        (cand (cneg (.equal bTerm zT)) (cneg (.equal cTerm zT))))))))
      (cand (cneg tag) (cand (.equal bTerm zT) (.equal cTerm zT))))

def rowCode : Code 5 RowArg Ty.num := decision rowForm

def rowArgs (q w r e : Nat) (G : Str) : Env RowArg :=
  fun i=>by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact q
    · refine Fin.cases ?_ (fun i=>?_) i
      · exact w
      · refine Fin.cases ?_ (fun i=>?_) i
        · exact r
        · refine Fin.cases ?_ (fun i=>?_) i
          · exact e
          · refine Fin.cases ?_ (fun i=>Fin.elim0 i) i
            exact G

def fieldValue (G : Str) (q w r f : Nat) := pval G.val (offset q w r f) w
def RowGood (G : Str) (q w r e : Nat) : Prop :=
  let a:=fieldValue G q w r 0
  let b:=fieldValue G q w r 1
  let c:=fieldValue G q w r 2
  a<q ∧ ((rawBit (start q w r) G.val ∧ b<q ∧ c<q ∧
      ¬rawBit (start q w r+1+3*w) G.val ∧ (e=0 ∨ b≠0 ∧ c≠0)) ∨
    (¬rawBit (start q w r) G.val ∧ b=0 ∧ c=0))

theorem row_offsets {G : Str} {q w m e r f : Nat} (h : HeaderLocal q w m e G.val)
    (hr : r<m) (hf : f<3) : offset q w r f+w≤G.val.length := by
  have hl:=h.2.2.1
  have hrow := Nat.mul_le_mul_right (stride w) (show r+1≤m by omega)
  have hf' := Nat.mul_le_mul_right w (show f≤2 by omega)
  unfold offset start stride at *
  rw [Nat.succ_mul] at hrow
  omega

theorem rowCode_correct {G : Str} {q m e r : Nat} (h : HeaderLocal q (width q) m e G.val)
    (hr : r<m) :
    (realizeCode rowCode).run (rowArgs q (width q) r e G)=(1:Nat) ↔
      RowGood G q (width q) r e := by
  rw [rowCode,decision_one]
  simp only [rowForm,sat_and,sat_cor,sat_lt,sat_neg,tag,endBit,realizeMatrix,
    ATG.GrammarVPVBase.eval_bit,satisfies,aTerm,bTerm,cTerm,fieldT_value]
  let w:=width q
  change ((read (offset q w r 0) q G w).val.length<q ∧
      ((rawBit (start q w r) G.val ∧
        (read (offset q w r 1) q G w).val.length<q ∧
        (read (offset q w r 2) q G w).val.length<q ∧
        ¬rawBit (start q w r+1+3*w) G.val ∧
        (e=0 ∨ (read (offset q w r 1) q G w).val.length≠0 ∧
            (read (offset q w r 2) q G w).val.length≠0)) ∨
      (¬rawBit (start q w r) G.val ∧
        (read (offset q w r 1) q G w).val.length=0 ∧
        (read (offset q w r 2) q G w).val.length=0))) ↔ _
  rw [read_correct _ _ _ _ (row_offsets h hr (by decide : 0<3)),
      read_correct _ _ _ _ (row_offsets h hr (by decide : 1<3)),
      read_correct _ _ _ _ (row_offsets h hr (by decide : 2<3))]
  unfold RowGood fieldValue
  have hq:=h.1
  have z (a : Nat) : min q a=0 ↔ a=0 := by omega
  have lt (a : Nat) : min q a<q ↔ a<q := by omega
  simp only [lt,ne_eq,z]; rfl

theorem rowGood_decoder {G : Str} {q m e r : Nat} (h : HeaderLocal q (width q) m e G.val)
    (hr : r<m) : RowGood G q (width q) r e ↔
    ∃ R,decodeRule q (physical G.val q (width q) r)=some R ∧ (e=1→noStartRhs R=true) := by
  let w:=width q
  let W:=physical G.val q w r
  have hl : W.length=ruleWidth q := physical_length h hr
  have ha : pval W 1 w=fieldValue G q w r 0 := by
    simpa [W,fieldValue] using physical_value G.val q w r 0 (by omega)
  have hb : pval W (1+w) w=fieldValue G q w r 1 := by
    simpa [W,fieldValue] using physical_value G.val q w r 1 (by omega)
  have hc : pval W (1+2*w) w=fieldValue G q w r 2 :=
    physical_value G.val q w r 2 (by omega)
  have ht : rawBit 0 W ↔ rawBit (start q w r) G.val := by
    unfold W physical
    simpa using slice_bit G.val (start q w r) (stride w) 0 (by unfold stride;omega)
  have he : rawBit (1+3*w) W ↔ rawBit (start q w r+1+3*w) G.val := by
    unfold W physical
    simpa [Nat.add_assoc] using slice_bit G.val (start q w r) (stride w) (1+3*w) (by unfold stride;omega)
  have h1 : 1+w≤W.length := by rw [hl]; unfold w ruleWidth;omega
  have h2 : 1+w+w≤W.length := by rw [hl]; unfold w ruleWidth;omega
  have h3 : 1+2*w+w≤W.length := by rw [hl]; unfold w ruleWidth;omega
  unfold RowGood
  rw [← ha,← hb,← hc,← ht,← he]
  constructor
  · rintro ⟨hA,⟨hT,hB,hC,hE,hS⟩|⟨hT,hB,hC⟩⟩
    · refine ⟨.binary (pval W 1 w) (pval W (1+w) w) (pval W (1+2*w) w),
        (decodeRule_certificate _ _ _).mpr ?_,?_⟩
      · exact ⟨hl,hT,hA,hB,hC,
          (fieldCertificate_correct _ _ _ _ _).mpr ⟨h1,rfl,by omega⟩,
          (fieldCertificate_correct _ _ _ _ _).mpr ⟨h2,rfl,by omega⟩,
          (fieldCertificate_correct _ _ _ _ _).mpr ⟨h3,rfl,by omega⟩,hE⟩
      · intro hE'
        rcases hS with hS|hS
        · omega
        · simpa [noStartRhs] using hS
    · refine ⟨.terminal (pval W 1 w) (W[1+3*w]?.getD false),(decodeRule_certificate _ _ _).mpr ?_,fun _=>rfl⟩
      exact ⟨hl,hT,hA,
        (fieldCertificate_correct _ _ _ _ _).mpr ⟨h1,rfl,by omega⟩,
        (fieldCertificate_correct _ _ _ _ _).mpr ⟨h2,hB,by omega⟩,
        (fieldCertificate_correct _ _ _ _ _).mpr ⟨h3,hC,by omega⟩,rfl⟩
  · rintro ⟨R,hR,hS⟩
    have hh := (decodeRule_certificate _ _ _).mp hR
    cases R with
    | terminal a t=>
      obtain ⟨_,hT,hA,hfa,hfb,hfc,_⟩:=hh
      exact ⟨by rw [((fieldCertificate_correct _ _ _ _ _).mp hfa).2.1];exact hA,
        Or.inr ⟨hT,((fieldCertificate_correct _ _ _ _ _).mp hfb).2.1,((fieldCertificate_correct _ _ _ _ _).mp hfc).2.1⟩⟩
    | binary a b c=>
      obtain ⟨_,hT,hA,hB,hC,hfa,hfb,hfc,hE⟩:=hh
      rw [((fieldCertificate_correct _ _ _ _ _).mp hfa).2.1,((fieldCertificate_correct _ _ _ _ _).mp hfb).2.1,((fieldCertificate_correct _ _ _ _ _).mp hfc).2.1]
      refine ⟨hA,Or.inl ⟨hT,hB,hC,hE,?_⟩⟩
      by_cases hzero : e=0
      · exact Or.inl hzero
      · have hOne : e=1 := by have :=h.2.1;omega
        exact Or.inr (by simpa [noStartRhs] using hS hOne)

#print axioms fieldT_value
#print axioms sat_cor
#print axioms row_offsets
#print axioms rowCode_correct
#print axioms rowGood_decoder
end
end ATG.GrammarVPVFormedRow
