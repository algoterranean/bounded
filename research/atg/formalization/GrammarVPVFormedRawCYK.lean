import GrammarVPVFormedProjection
import GrammarVPVFormedExtract

/-! The complete intrinsic CN formation of the actual raw grammar
CYK membership decision, including invalid grammar, unmarked/empty
word, epsilon and nonempty derivation branches. -/
namespace ATG.GrammarVPVFormedRawCYK
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormation ATG.GrammarVPVLanguage ATG.GrammarVPVFormedPower
open ATG.GrammarVPVFormedCYK ATG.GrammarVPVFormedRow ATG.GrammarVPVFormedValid
open ATG.GrammarVPVFormedExtract ATG.GrammarVPVFormedProjection
open ATG.GrammarVPVAxiomSchemas ATG.GrammarRecords ATG.GrammarWholeFormula
open ATG.GrammarPhysicalRows ATG.GrammarListCheck ATG.GrammarArbitraryCYK
open ATG.GrammarCYK ATG.GrammarCYKAlgorithm ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section
set_option maxHeartbeats 2200000

def projectionTerm {k : Nat} {ctx : Fin k→Ty} (p : Code 5 RowArg Ty.str)
    (q w m e : CTerm k ctx Ty.num) (G : CTerm k ctx Ty.str) : CTerm k ctx Ty.str :=
  .app p (rowTermArgs q w m e G)

theorem projectionTerm_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx)
    (p : Code 5 RowArg Ty.str) (q w m e : CTerm k ctx Ty.num) (G : CTerm k ctx Ty.str) :
    eval x (realizeTerm (projectionTerm p q w m e G))=
      (realizeCode p).run (rowArgs (eval x (realizeTerm q)) (eval x (realizeTerm w))
        (eval x (realizeTerm m)) (eval x (realizeTerm e)) (eval x (realizeTerm G))) := by
  change (realizeCode p).run (fun i=>eval x (realizeTerm (rowTermArgs q w m e G i)))=_
  apply congrArg (realizeCode p).run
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

def terminalTerm {k : Nat} {ctx : Fin k→Ty} (G : CTerm k ctx Ty.str) :=
  projectionTerm terminalCode (qTerm G) (wTerm G) (mTerm G) (eTerm G) G
def binaryTerm {k : Nat} {ctx : Fin k→Ty} (G : CTerm k ctx Ty.str) :=
  projectionTerm binaryCode (qTerm G) (wTerm G) (mTerm G) (eTerm G) G

theorem terminalTerm_exact {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (g : CTerm k ctx Ty.str)
    {G : Str} {q m e : Nat} (hg : eval x (realizeTerm g)=G)
    (h : HeaderLocal q (width q) m e G.val) :
    eval x (realizeTerm (terminalTerm g))=terminalArray q (width q) m e G := by
  unfold terminalTerm terminalArray
  rw [projectionTerm_value,w_term_exact x g hg h,qTerm_value,mTerm_value,eTerm_value,hg,
    q_code_exact h,m_code_exact h,e_code_exact h]

theorem binaryTerm_exact {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (g : CTerm k ctx Ty.str)
    {G : Str} {q m e : Nat} (hg : eval x (realizeTerm g)=G)
    (h : HeaderLocal q (width q) m e G.val) :
    eval x (realizeTerm (binaryTerm g))=binaryArray q (width q) m e G := by
  unfold binaryTerm binaryArray
  rw [projectionTerm_value,w_term_exact x g hg h,qTerm_value,mTerm_value,eTerm_value,hg,
    q_code_exact h,m_code_exact h,e_code_exact h]

def tableTermArgs {k : Nat} {ctx : Fin k→Ty}
    (y q n : CTerm k ctx Ty.num) (F T B : CTerm k ctx Ty.str) :
    (j : Fin 6)→CTerm k ctx (prepend ATG.GrammarVPVFormedCYK.Arg j) :=
  fun i=>by
    refine Fin.cases ?_ (fun i=>?_) i
    · exact y
    · refine Fin.cases ?_ (fun i=>?_) i
      · exact q
      · refine Fin.cases ?_ (fun i=>?_) i
        · exact n
        · refine Fin.cases ?_ (fun i=>?_) i
          · exact F
          · refine Fin.cases ?_ (fun i=>?_) i
            · exact T
            · refine Fin.cases ?_ (fun j=>Fin.elim0 j) i
              exact B

def tableTerm {k : Nat} {ctx : Fin k→Ty} (y q n : CTerm k ctx Ty.num)
    (F T B : CTerm k ctx Ty.str) : CTerm k ctx Ty.str :=
  .app recCode (tableTermArgs y q n F T B)

theorem tableTerm_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx)
    (y q n : CTerm k ctx Ty.num) (F T B : CTerm k ctx Ty.str) :
    eval x (realizeTerm (tableTerm y q n F T B))=
      stageTable (eval x (realizeTerm q)) (eval x (realizeTerm n))
        (eval x (realizeTerm F)) (eval x (realizeTerm T)) (eval x (realizeTerm B))
          (eval x (realizeTerm y)) := by
  change (realizeCode recCode).run (fun i=>eval x (realizeTerm (tableTermArgs y q n F T B i)))=_
  unfold stageTable
  apply congrArg (realizeCode recCode).run
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · refine Fin.cases ?_ (fun i=>?_) j
    · rfl
    · refine Fin.cases ?_ (fun j=>?_) i
      · rfl
      · refine Fin.cases ?_ (fun i=>?_) j
        · rfl
        · refine Fin.cases ?_ (fun j=>?_) i
          · rfl
          · refine Fin.cases ?_ (fun j=>Fin.elim0 j) j
            rfl

def rawTableTerm {k : Nat} {ctx : Fin k→Ty} (G F : CTerm k ctx Ty.str) :=
  tableTerm (nTerm F) (qTerm G) (nTerm F) F (terminalTerm G) (binaryTerm G)

theorem rawTableTerm_exact {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (g f : CTerm k ctx Ty.str)
    {G F : Str} {q m e : Nat} (hg : eval x (realizeTerm g)=G) (hf : eval x (realizeTerm f)=F)
    (h : HeaderLocal q (width q) m e G.val) :
    eval x (realizeTerm (rawTableTerm g f))=
      stageTable q (F.val.length-1) F (terminalArray q (width q) m e G)
        (binaryArray q (width q) m e G) (F.val.length-1) := by
  rw [rawTableTerm,tableTerm_value,terminalTerm_exact x g hg h,binaryTerm_exact x g hg h,qTerm_value,hg,q_code_exact h,hf]
  have hn : eval x (realizeTerm (nTerm f))=F.val.length-1 := by
    change (eval x (realizeTerm f)).val.length-1=_
    rw [hf]
  rw [hn]

abbrev RawArg : Fin 2→Ty := fun _=>Ty.str
abbrev RawD := prepend RawArg
def gRaw : CTerm 3 RawD Ty.str := .var 1
def fRaw : CTerm 3 RawD Ty.str := .var 2
def validTerm {k : Nat} {ctx : Fin k→Ty} (G : CTerm k ctx Ty.str) : CTerm k ctx Ty.num :=
  .app validCode ![G]

def rawForm : CMatrix 3 RawD :=
  cand (.equal (validTerm gRaw) oT)
    (cand (clt zT (clen fRaw))
      (cor (cand (.equal (nTerm fRaw) zT) (.equal (eTerm gRaw) oT))
        (cand (clt zT (nTerm fRaw))
          (.bit (idxT zT zT (nTerm fRaw)) (rawTableTerm gRaw fRaw)))))

def rawCYKCode : Code 2 RawArg Ty.num := decision rawForm

theorem validTerm_value {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (G : CTerm k ctx Ty.str) :
    eval x (realizeTerm (validTerm G))=valid.run ![eval x (realizeTerm G)] := by
  rw [validTerm,eval_unary]
  exact validCode_correct _

theorem decoder_rows {G : Str} {q e : Nat} {rs : List Rule}
    (_he : e≤1) (hd : decodeGrammar G.val=some (q,decide (e=1),rs)) :
    ∀ r<rs.length,∃ R,decodeRule q (physical G.val q (width q) r)=some R := by
  obtain ⟨_,body,hG,hrows,_⟩:=(decodeGrammar_certificate _ _ _ _).mp hd
  have hbody:=rowsLocal_length _ _ _ hrows
  intro r hr
  obtain ⟨R,hmem,hR⟩:=rows_indexed hrows r hr
  have hp:=physical_body hbody (by simpa [List.cons_append] using hG) hr
  change physical G.val q (width q) r=(body.drop (r*ruleWidth q)).take (ruleWidth q) at hp
  exact ⟨R,hp.symm ▸ hR⟩

theorem formed_root_exact {G F : Str} {q e : Nat} {rs : List Rule}
    (he : e≤1) (hd : decodeGrammar G.val=some (q,decide (e=1),rs))
    (hn : 0<F.val.length-1) :
    bitAt (stageTable q (F.val.length-1) F
      (terminalArray q (width q) rs.length e G)
      (binaryArray q (width q) rs.length e G) (F.val.length-1)).val 0 0 (F.val.length-1) ↔
      Derive rs 0 (F.val.take (F.val.length-1)) := by
  have hH:=header_of_decode he hd
  have hR:=formedRuleRelation hH (decoder_rows he hd) hd
  have hv := ATG.GrammarLowerStandard.decodeGrammar_valid G.val q (decide (e=1)) rs hd
  exact full_root _ _ _ _ _ _ hH.1 hn (by omega) hR hv.2

def rawEnv (G F : Str) : Env RawD := extend 0 ![G,F]

theorem canonical_marked_iff (F : Str) :
    0<F.val.length ↔ F.val.length=(F.val.length-1)+1 ∧ rawBit (F.val.length-1) F.val := by
  constructor
  · intro h
    exact ⟨by omega,last_bit_of_canon F.val F.property (List.ne_nil_of_length_pos h)⟩
  · intro h;omega

theorem rawForm_exact (G F : Str) :
    satisfies (rawEnv G F) (realizeMatrix rawForm) ↔ cykMember G.val F.val (F.val.length-1)=true := by
  rw [rawForm,sat_and,sat_and,sat_cor,sat_and,sat_and,sat_lt,sat_lt]
  simp only [realizeMatrix,satisfies,ATG.GrammarVPVBase.eval_bit,validTerm_value]
  let n:=F.val.length-1
  change (valid.run ![G]=(1:Nat) ∧ (0<F.val.length) ∧
      ((n=0 ∧ eval (rawEnv G F) (realizeTerm (eTerm gRaw))=1) ∨
       (0<n ∧ bitAt (eval (rawEnv G F) (realizeTerm (rawTableTerm gRaw fRaw))).val 0 0 n))) ↔ _
  by_cases hF : 0<F.val.length
  · have hm := (canonical_marked_iff F).mp hF
    have hf : n≤F.val.length := by dsimp [n];omega
    cases hD : decodeGrammar G.val with
    | none=>
      have hval : valid.run ![G]=(0:Nat) := by
        change bnum (decodeGrammar G.val).isSome=0
        rw [hD]; rfl
      have hcyk : cykMember G.val F.val n=false := by simp [cykMember,hD]
      rw [hval,hcyk]
      simp only [Nat.zero_ne_one,false_and,Bool.false_eq_true]
    | some pair=>
      obtain ⟨q,eps,rs⟩:=pair
      let e := if eps then 1 else 0
      have he : e≤1 := by cases eps <;> decide
      have hd : decodeGrammar G.val=some (q,decide (e=1),rs) := by
        cases eps <;> simpa [e] using hD
      have hH := header_of_decode he hd
      have hval : valid.run ![G]=(1:Nat) := by
        change bnum (decodeGrammar G.val).isSome=1
        rw [hD]; rfl
      have heval : eval (rawEnv G F) (realizeTerm (eTerm gRaw))=e := by
        rw [eTerm_value]
        exact e_code_exact hH
      rw [heval,rawTableTerm_exact (rawEnv G F) gRaw fRaw (G:=G) (F:=F) rfl rfl hH]
      have hmark : (decide (F.val.length=n+1) && F.val[n]?.getD false)=true := by
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact hm
      have hcyk : cykMember G.val F.val n=(if n=0 then eps else lookup (stage q n rs F.val n) 0 0 n) := by
        unfold cykMember
        rw [hD]
        change (if (decide (F.val.length=n+1) && F.val[n]?.getD false) then _ else false)=_
        rw [hmark]
        rfl
      rw [hcyk,hval]
      change ((1:Nat)=1 ∧ (0<F.val.length) ∧ ((n=0 ∧ e=1) ∨
          (0<n ∧ bitAt (stageTable q n F (terminalArray q (width q) rs.length e G)
            (binaryArray q (width q) rs.length e G) n).val 0 0 n))) ↔ _
      by_cases hn : n=0
      · rw [if_pos hn]
        have heps : e=1 ↔ eps=true := by cases eps <;> decide
        simp only [true_and,hF,hn,Nat.lt_irrefl,false_and,or_false,heps]
      · rw [if_neg hn]
        have hn' : 0<n := Nat.pos_of_ne_zero hn
        simp only [true_and,hF,hn,false_and,false_or,hn']
        have hr := formed_root_exact he hd hn'
        have hv:=ATG.GrammarLowerStandard.decodeGrammar_valid G.val q eps rs hD
        have hs := stage_correct q n rs F.val hv.2 hf n 0 hv.1 0 n hn' (by omega) (by omega)
        exact hr.trans (by simpa [slice] using hs.symm)
  · have hz : F.val.length=0 := by omega
    have hz' : n=0 := by dsimp [n];omega
    have hmark : (decide (F.val.length=n+1) && F.val[n]?.getD false)=false := by simp [hz,hz']
    have hcyk : cykMember G.val F.val n=false := by
      unfold cykMember
      cases hd : decodeGrammar G.val with
      | none=>rfl
      | some p=>
        obtain ⟨q,e,rs⟩:=p
        change (if (decide (F.val.length=n+1) && F.val[n]?.getD false) then _ else false)=_
        rw [hmark]
        rfl
    rw [hcyk]
    simp only [hF,false_and,and_false,Bool.false_eq_true]

theorem rawCYKCode_correct (G F : Str) :
    (realizeCode rawCYKCode).run ![G,F]=cyk.run ![G,F] := by
  have he := decision_one rawForm ![G,F]
  change (realizeCode rawCYKCode).run ![G,F]=(1:Nat) ↔ satisfies (rawEnv G F) (realizeMatrix rawForm) at he
  rw [rawForm_exact] at he
  have hb : ((realizeCode rawCYKCode).run ![G,F] : Nat)≤1 := least_le 1 _
  change (realizeCode rawCYKCode).run ![G,F]=bnum (cykMember G.val F.val (F.val.length-1))
  cases hd : cykMember G.val F.val (F.val.length-1)
  · have hn : (realizeCode rawCYKCode).run ![G,F]≠(1:Nat) := fun h=>by simpa [hd] using he.mp h
    change (realizeCode rawCYKCode).run ![G,F]=(0:Nat)
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_iff_le_and_ne.mpr ⟨hb,hn⟩))
  · exact he.mpr hd

#print axioms projectionTerm_value
#print axioms terminalTerm_exact
#print axioms binaryTerm_exact
#print axioms tableTerm_value
#print axioms rawTableTerm_exact
#print axioms validTerm_value
#print axioms decoder_rows
#print axioms formed_root_exact
#print axioms canonical_marked_iff
#print axioms rawForm_exact
#print axioms rawCYKCode_correct
end
end ATG.GrammarVPVFormedRawCYK
