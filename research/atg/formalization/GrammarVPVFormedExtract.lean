import GrammarVPVFormedValid

/-! Concrete intrinsic formed extraction of the actual raw grammar header
count, width, physical rule count and epsilon bit. Values on malformed
strings are not used without the checked formed valid guard. -/
namespace ATG.GrammarVPVFormedExtract
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormation ATG.GrammarVPVLanguage ATG.GrammarVPVFormedPower
open ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVFormedCYK ATG.GrammarVPVFormedRow
open ATG.GrammarVPVFormedValid ATG.GrammarVPVAxiomSchemas
open ATG.GrammarRecords ATG.GrammarWholeFormula ATG.GrammarPhysicalRows ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1200000

def qForm : CMatrix 2 D := cneg (.bit (.var 0) (.var 1))
def qCode : Code 1 Sctx Ty.num := .mini qForm (.sizeVar 0)

def qTerm {k : Nat} {ctx : Fin k→Ty} (G : CTerm k ctx Ty.str) : CTerm k ctx Ty.num :=
  .app qCode ![G]

def wTerm {k : Nat} {ctx : Fin k→Ty} (G : CTerm k ctx Ty.str) : CTerm k ctx Ty.num :=
  widthT (qTerm G)

def mForm : CMatrix 2 D :=
  let G : CTerm 2 D Ty.str := .var 1
  let q := qTerm G
  let w := wTerm G
  .equal (clen G) (suc (cplus (cplus q twoT) (cmul (.var 0) (cplus (cmul threeT w) twoT))))

def mCode : Code 1 Sctx Ty.num := .mini mForm (.add (.sizeVar 0) .one)
def mTerm {k : Nat} {ctx : Fin k→Ty} (G : CTerm k ctx Ty.str) : CTerm k ctx Ty.num :=
  .app mCode ![G]

def eForm : CMatrix 2 D :=
  .bit (suc (qTerm (.var 1))) (.var 1)
def eCode : Code 1 Sctx Ty.num := decision eForm
def eTerm {k : Nat} {ctx : Fin k→Ty} (G : CTerm k ctx Ty.str) : CTerm k ctx Ty.num :=
  .app eCode ![G]

def nTerm {k : Nat} {ctx : Fin k→Ty} (F : CTerm k ctx Ty.str) : CTerm k ctx Ty.num :=
  cpd (clen F)

theorem eval_unary {k : Nat} {ctx : Fin k→Ty} (x : Env ctx)
    (f : Code 1 Sctx Ty.num) (G : CTerm k ctx Ty.str) :
    eval x (realizeTerm (.app f ![G]))=(realizeCode f).run ![eval x (realizeTerm G)] := by
  change (realizeCode f).run (fun j=>eval x (realizeTerm (![G] j)))=_
  rw [ATG.GrammarVPVCodedLK.tuple1 (fun j : Fin 1=>eval x (realizeTerm (![G] j)))]
  rfl

theorem qTerm_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (G : CTerm k ctx Ty.str) :
    eval x (realizeTerm (qTerm G))=(realizeCode qCode).run ![eval x (realizeTerm G)] :=
  eval_unary x qCode G

theorem mTerm_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (G : CTerm k ctx Ty.str) :
    eval x (realizeTerm (mTerm G))=(realizeCode mCode).run ![eval x (realizeTerm G)] :=
  eval_unary x mCode G

theorem eTerm_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (G : CTerm k ctx Ty.str) :
    eval x (realizeTerm (eTerm G))=(realizeCode eCode).run ![eval x (realizeTerm G)] :=
  eval_unary x eCode G

theorem q_code_exact {G : Str} {q w m e : Nat} (h : HeaderLocal q w m e G.val) :
    (realizeCode qCode).run ![G]=q := by
  let p : Nat→Prop := fun z=>¬rawBit z G.val
  have he : (realizeCode qCode).run ![G]=least G.val.length p := by
    change least G.val.length (fun z=>predicate (realizeMatrix qForm) z ![G])=_
    congr 1
    funext z
    apply propext
    unfold predicate qForm p
    rw [sat_neg]
    simp only [realizeMatrix,ATG.GrammarVPVBase.eval_bit]
    rfl
  rw [he]
  have hq : q<G.val.length := by have hl:=h.2.2.1;unfold start at hl;omega
  have hh := least_spec G.val.length p q
  have hle : least G.val.length p≤q := by
    by_contra hn
    exact hh.2.2 (by omega) h.2.2.2.2.1
  have hlt : least G.val.length p<G.val.length := by omega
  have hp := hh.2.1 hlt
  have hge : q≤least G.val.length p := by
    by_contra hn
    exact hp (h.2.2.2.1 _ (by omega))
  exact Nat.le_antisymm hle hge

theorem w_term_exact {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (Gterm : CTerm k ctx Ty.str)
    {G : Str} {q w m e : Nat} (hG : eval x (realizeTerm Gterm)=G)
    (h : HeaderLocal q w m e G.val) :
    eval x (realizeTerm (wTerm Gterm))=width q := by
  have hq : eval x (realizeTerm (qTerm Gterm))=q := by rw [qTerm_value,hG,q_code_exact h]
  unfold wTerm
  have hq' : 0<(eval x (realizeTerm (qTerm Gterm)) : Nat) := hq.symm ▸ h.1
  rw [widthT_value _ _ hq',hq]

theorem m_pred_value {G : Str} {q m e : Nat} (h : HeaderLocal q (width q) m e G.val)
    (j : Nat) : predicate (realizeMatrix mForm) j ![G] ↔ G.val.length=start q (width q) j+1 := by
  unfold predicate mForm
  simp only [realizeMatrix,satisfies]
  change _ ↔ G.val.length=q+2+j*(3*width q+2)+1
  have hq : eval (extend j ![G]) (realizeTerm (qTerm (.var 1)))=q := by
    rw [qTerm_value]
    exact q_code_exact h
  have hw : eval (extend j ![G]) (realizeTerm (wTerm (.var 1)))=width q :=
    w_term_exact _ _ rfl h
  -- Explicitly transport the two computed header terms.
  change (G.val.length=(eval (extend j ![G]) (realizeTerm (qTerm (.var 1))) : Nat)+2+
      j*(3*(eval (extend j ![G]) (realizeTerm (wTerm (.var 1))) : Nat)+2)+1) ↔ _
  rw [hq,hw]

theorem m_code_exact {G : Str} {q m e : Nat} (h : HeaderLocal q (width q) m e G.val) :
    (realizeCode mCode).run ![G]=m := by
  let p := predicate (realizeMatrix mForm)
  change least (G.val.length+1) (fun j=>p j ![G])=m
  have hlen:=h.2.2.1
  have hm : m<G.val.length+1 := by
    unfold start stride at hlen
    have hh := Nat.mul_le_mul_left m (show 1≤3*width q+2 by omega)
    omega
  have hmp := (m_pred_value h m).mpr hlen
  have he := least_spec (G.val.length+1) (fun j=>p j ![G]) m
  have hle : least (G.val.length+1) (fun j=>p j ![G])≤m := by
    by_contra hh
    exact he.2.2 (by omega) hmp
  have hp := (m_pred_value h _).mp (he.2.1 (by omega))
  unfold start at hp hlen
  have hc : least (G.val.length+1) (fun j=>p j ![G])*stride (width q)=m*stride (width q) := by omega
  exact Nat.mul_right_cancel (by unfold stride;omega) hc

theorem e_code_exact {G : Str} {q w m e : Nat} (h : HeaderLocal q w m e G.val) :
    (realizeCode eCode).run ![G]=e := by
  have he:=decision_one eForm ![G]
  unfold eForm at he
  simp only [realizeMatrix,ATG.GrammarVPVBase.eval_bit] at he
  have hq : eval (extend 0 ![G]) (realizeTerm (qTerm (.var 1)))=q := by
    rw [qTerm_value]
    exact q_code_exact h
  change (realizeCode eCode).run ![G]=(1:Nat) ↔ rawBit ((eval (extend 0 ![G]) (realizeTerm (qTerm (.var 1))) : Nat)+1) G.val at he
  rw [hq,h.2.2.2.2.2.1] at he
  have hb : ((realizeCode eCode).run ![G] : Nat)≤1 := least_le 1 _
  have hb' : e≤1 := h.2.1
  by_cases he' : e=1
  · exact (he.mpr he').trans he'.symm
  · have h0 := fun h1=>he' (he.mp h1)
    have hzero : (realizeCode eCode).run ![G]=(0:Nat) := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (Nat.lt_iff_le_and_ne.mpr ⟨hb,h0⟩))
    rw [hzero]
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_iff_le_and_ne.mpr ⟨hb',he'⟩))).symm

#print axioms eval_unary
#print axioms qTerm_value
#print axioms mTerm_value
#print axioms eTerm_value
#print axioms q_code_exact
#print axioms w_term_exact
#print axioms m_pred_value
#print axioms m_code_exact
#print axioms e_code_exact
end
end ATG.GrammarVPVFormedExtract
