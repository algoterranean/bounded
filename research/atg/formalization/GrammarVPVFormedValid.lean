import GrammarVPVFormedWidth
import GrammarVPVFormedRow

/-! Concrete raw grammar validator formation. Each physical row is
checked through the capped field reader, and exact width is formed. -/
namespace ATG.GrammarVPVFormedValid
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormation ATG.GrammarVPVLanguage ATG.GrammarVPVFormedPower
open ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVFormedCYK ATG.GrammarVPVFormedRow
open ATG.GrammarVPVAxiomSchemas ATG.GrammarRecords ATG.GrammarWholeFormula
open ATG.GrammarPhysicalRows ATG.GrammarListCheck ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1800000

def widthT {k : Nat} {ctx : Fin k→Ty} (q : CTerm k ctx Ty.num) : CTerm k ctx Ty.num :=
  .app ATG.GrammarVPVFormedWidth.widthCode ![q]

theorem widthT_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (q : CTerm k ctx Ty.num)
    (h : 0<(eval x (realizeTerm q) : Nat)) :
    eval x (realizeTerm (widthT q))=width (eval x (realizeTerm q)) := by
  change (realizeCode ATG.GrammarVPVFormedWidth.widthCode).run (fun j=>eval x (realizeTerm (![q] j)))=_
  rw [ATG.GrammarVPVCodedLK.tuple1 (fun j : Fin 1=>eval x (realizeTerm (![q] j)))]
  exact ATG.GrammarVPVFormedWidth.widthCode_correct _ h

def rowTermArgs {k : Nat} {ctx : Fin k→Ty} (q w r e : CTerm k ctx Ty.num) (G : CTerm k ctx Ty.str) :
    (j : Fin 5)→CTerm k ctx (RowArg j) :=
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

def rowTerm {k : Nat} {ctx : Fin k→Ty} (q w r e : CTerm k ctx Ty.num) (G : CTerm k ctx Ty.str) :=
  CTerm.app rowCode (rowTermArgs q w r e G)

theorem rowTerm_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx)
    (q w r e : CTerm k ctx Ty.num) (G : CTerm k ctx Ty.str) :
    eval x (realizeTerm (rowTerm q w r e G))=
      (realizeCode rowCode).run (rowArgs (eval x (realizeTerm q)) (eval x (realizeTerm w))
        (eval x (realizeTerm r)) (eval x (realizeTerm e)) (eval x (realizeTerm G))) := by
  change (realizeCode rowCode).run (fun i=>eval x (realizeTerm (rowTermArgs q w r e G i)))=_
  congr 1
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · refine Fin.cases ?_ (fun i=>?_) j
    · rfl
    · refine Fin.cases ?_ (fun j=>?_) i
      · rfl
      · refine Fin.cases ?_ (fun i=>?_) j
        · rfl
        · refine Fin.cases ?_ (fun j=>Fin.elim0 j) i
          rfl

abbrev D := prepend Sctx
abbrev Q := prepend D
abbrev W := prepend Q
abbrev M := prepend W
abbrev E := prepend M
abbrev R := prepend E
def qT : CTerm 6 E Ty.num := .var 3
def wT : CTerm 6 E Ty.num := .var 2
def mT : CTerm 6 E Ty.num := .var 1
def eT : CTerm 6 E Ty.num := .var 0
def gT : CTerm 6 E Ty.str := .var 5
def startT' : CTerm 6 E Ty.num :=
  cplus (cplus qT twoT) (cmul mT (cplus (cmul threeT wT) twoT))
def biff {k : Nat} {ctx : Fin k→Ty} (p q : BFormula ctx) : BFormula ctx :=
  .and (.or (.neg p) q) (.or (.neg q) p)

def goodHeader : BFormula E :=
  .and (bLt zT qT)
    (.and (bEq wT (widthT qT))
      (.and (bEq (clen gT) (suc startT'))
        (.and (.all (.sizeVar 3) (bBit (.var 0) (.var 6)))
          (.and (.neg (bBit qT gT))
            (.and (biff (bBit (suc qT) gT) (bEq eT oT)) (bBit startT' gT))))))

-- R: r,e,m,w,q,dummy,G
def goodRows : BFormula E :=
  .all (.sizeVar 1) (bEq (rowTerm (.var 4) (.var 3) (.var 0) (.var 1) (.var 6)) oT)

def validBody : BFormula D :=
  .ex (.add (.sizeVar 1) .one)
    (.ex (.add (.sizeVar 2) .one)
      (.ex (.add (.sizeVar 3) .one)
        (.ex (.add .one .one) (.and goodHeader goodRows))))

def validCode : Code 1 Sctx Ty.num := decision (compile validBody)

theorem biff_sat {k : Nat} {ctx : Fin k→Ty} (p q : BFormula ctx) (x : Env ctx) :
    bsat x (biff p q) ↔ (bsat x p ↔ bsat x q) := by
  simp only [biff,bsat,bsat_or]; tauto

def params (G : Str) (q w m e : Nat) : Env E :=
  extend e (extend m (extend w (extend q (extend 0 ![G]))))

theorem goodHeader_correct (G : Str) (q w m e : Nat) (he : e<2) :
    bsat (params G q w m e) goodHeader ↔ w=width q ∧ HeaderLocal q w m e G.val := by
  simp only [goodHeader,bsat,bsat_all,bEq_sat,bLt_sat,bBit_sat,biff_sat]
  change (0<q ∧ w=eval (params G q w m e) (realizeTerm (widthT qT)) ∧
    G.val.length=start q w m+1 ∧ (∀ i<q,rawBit i G.val) ∧
      ¬rawBit q G.val ∧ (rawBit (q+1) G.val↔e=1) ∧ rawBit (start q w m) G.val) ↔ _
  unfold HeaderLocal
  constructor
  · rintro ⟨hq,hw,hl,hh,hdel,hflag,hm⟩
    rw [widthT_value (params G q w m e) qT hq] at hw
    exact ⟨hw,hq,by omega,hl,hh,hdel,hflag,hm⟩
  · rintro ⟨hw,hq,he,hl,hh,hdel,hflag,hm⟩
    refine ⟨hq,?_,hl,hh,hdel,hflag,hm⟩
    rw [widthT_value (params G q w m e) qT hq]
    exact hw

theorem goodRows_correct (G : Str) (q m e : Nat) (h : HeaderLocal q (width q) m e G.val) :
    bsat (params G q (width q) m e) goodRows ↔
      ∀ r<m,∃ R,decodeRule q (physical G.val q (width q) r)=some R ∧ (e=1→noStartRhs R=true) := by
  simp only [goodRows,bsat_all,bEq_sat,rowTerm_value]
  change (∀ r<m,(realizeCode rowCode).run (rowArgs q (width q) r e G)=(1:Nat)) ↔ _
  apply forall_congr'
  intro r
  by_cases hr : r<m
  · simp only [hr,true_implies]
    exact (rowCode_correct h hr).trans (rowGood_decoder h hr)
  · simp [hr]

theorem validity_standard (G : Str) :
    bsat (extend 0 ![G]) validBody ↔ (decodeGrammar G.val).isSome=true := by
  simp only [validBody,bsat]
  change (∃ q<G.val.length+1,∃ w<G.val.length+1,∃ m<G.val.length+1,∃ e<2,
    bsat (params G q w m e) goodHeader ∧ bsat (params G q w m e) goodRows) ↔ _
  constructor
  · rintro ⟨q,hq,w,hw,m,hm,e,he,hH,hR⟩
    obtain ⟨rfl,hH⟩ := (goodHeader_correct G q w m e he).mp hH
    have hr := (goodRows_correct G q m e hH).mp hR
    obtain ⟨body,hbody,hG⟩ := header_split hH
    have hlen : body.length=m*ruleWidth q := hbody
    have hrows : ∀ r<m,∃ R,decodeRule q ((body.drop (r*ruleWidth q)).take (ruleWidth q))=some R ∧
        (e=1→noStartRhs R=true) := by
      intro r hh
      have hp:=physical_body hbody hG hh
      change physical G.val q (width q) r=(body.drop (r*ruleWidth q)).take (ruleWidth q) at hp
      rw [← hp]
      exact hr r hh
    obtain ⟨rs,hdec,hstart⟩ := decodeRows_of_indexed q m body (fun R=>e=1→noStartRhs R=true) hlen hrows
    have hc : GrammarCertificate G.val q (decide (e=1)) rs := by
      refine ⟨hH.1,body,?_,(decodeRows_iff _ _ _ _).mp hdec |>.2,?_⟩
      · simpa [List.cons_append] using hG
      · intro he'
        have he'' : e=1 := of_decide_eq_true he'
        exact List.all_eq_true.mpr (fun R hR=>hstart R hR he'')
    have hdec' := (decodeGrammar_certificate _ _ _ _).mpr hc
    simp [hdec']
  · intro h
    cases hd : decodeGrammar G.val with
    | none=>simp [hd] at h
    | some pair=>
      obtain ⟨q,eps,rs⟩:=pair
      let e:=if eps then 1 else 0
      have he : e≤1 := by cases eps <;> decide
      have hd' : decodeGrammar G.val=some (q,decide (e=1),rs) := by cases eps <;> simpa [e]
      have hH := header_of_decode he hd'
      have hlen:=hH.2.2.1
      have hq : q<G.val.length+1 := by unfold start at hlen;omega
      have hm : rs.length<G.val.length+1 := by
        unfold start stride at hlen
        have hh:=Nat.mul_le_mul_left rs.length (show 1≤3*width q+2 by omega)
        omega
      have hw : width q<G.val.length+1 := by unfold width; unfold start stride at hlen; have :=Nat.log2_le_self q;omega
      refine ⟨q,hq,width q,hw,rs.length,hm,e,by omega,
        (goodHeader_correct G q _ _ _ (by omega)).mpr ⟨rfl,hH⟩,?_⟩
      apply (goodRows_correct G q _ _ hH).mpr
      obtain ⟨_,body,hG,hrows,hstart⟩ := (decodeGrammar_certificate _ _ _ _).mp hd'
      have hbody:=rowsLocal_length _ _ _ hrows
      intro r hr
      obtain ⟨R,hmem,hR⟩:=rows_indexed hrows r hr
      have hp:=physical_body hbody (by simpa [List.cons_append] using hG) hr
      change physical G.val q (width q) r=(body.drop (r*ruleWidth q)).take (ruleWidth q) at hp
      rw [hp]
      exact ⟨R,hR,fun he'=>List.all_eq_true.mp (hstart (decide_eq_true he')) R hmem⟩

theorem validCode_correct (G : Str) :
    (realizeCode validCode).run ![G]=valid.run ![G] := by
  have he := decision_one (compile validBody) ![G]
  rw [compile_correct,validity_standard] at he
  have hb : ((realizeCode validCode).run ![G] : Nat)≤1 := least_le 1 _
  change (realizeCode validCode).run ![G]=bnum (decodeGrammar G.val).isSome
  cases hh : (decodeGrammar G.val).isSome
  · have hn : (realizeCode validCode).run ![G]≠(1:Nat) := fun h=>by simpa [hh] using he.mp h
    change (realizeCode validCode).run ![G]=(0:Nat)
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_iff_le_and_ne.mpr ⟨hb,hn⟩))
  · exact he.mpr hh

#print axioms widthT_value
#print axioms rowTerm_value
#print axioms biff_sat
#print axioms goodHeader_correct
#print axioms goodRows_correct
#print axioms validity_standard
#print axioms validCode_correct
end
end ATG.GrammarVPVFormedValid
