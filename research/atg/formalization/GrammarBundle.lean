import GrammarRuleProjection

/-! Actual old-language grammar validator + physical rule projection +
arbitrary complete CYK checker. -/
namespace ATG.GrammarBundle
open ATG.MonotoneTV0 ATG.TwoSorted ATG.GrammarRecords ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.GrammarPhysicalRows ATG.GrammarWholeFormula ATG.GrammarArbitraryCYK
open ATG.GrammarRuleProjection ATG.GrammarCYK ATG.GrammarPackedFields

/-- Number slots q,w,m,e,z,n; string slots D,G,W,T,B,C,F. -/
def nEnv (q w m e z n : Nat) : NEnv stdModel :=
  fun i=>if i=0 then q else if i=1 then w else if i=2 then m else if i=3 then e else if i=4 then z else n
def sEnv (D G W T B C F : List Bool) : SEnv stdModel :=
  fun i=>if i=0 then D else if i=1 then G else if i=2 then W else if i=3 then T else if i=4 then B else if i=5 then C else F

def gramN : NSub := fun i=>if i≤3 then .var i else .var 4
def gramS : SSub := fun i=>if i≤1 then i else 2
def projN : NSub := fun i=>if i≤1 then .var i else .var 2
def projS : SSub := fun i=>if i=0 then 0 else if i=1 then 1 else if i=2 then 3 else 4
def cykN : NSub := fun i=>if i=0 then .var 0 else .var 5
def cykS : SSub := fun i=>if i=0 then 5 else if i=1 then 6 else if i=2 then 3 else 4

def grammar : Formula := .and (subBound gramN gramS fullGrammarMatrix)
  (subBound projN projS projectionMatrix)
def cyk : Formula := subBound cykN cykS cykMatrix
def marked : Formula := .and (.eq (.length 6) (.add (.var 5) .one)) (.bit (.var 5) 6)
def root : Formula := .or (.and (.eq (.var 5) .zero) (.eq (.var 3) .one))
  (.and (V0.lt .zero (.var 5))
    (.bit (ATG.GrammarBounded.indexTerm .zero .zero (.var 5)) 5))
def target : Formula := subBound (fun _=>.var 5) (fun _=>6) ATG.PowerGrammarHorizon.P2Raw
def agrees : Formula := V0.iffB root target
def bundle : Formula := .and grammar (.and marked (.and cyk agrees))

theorem grammar_standard (q w m e z n : Nat) (D G W T B C F : List Bool) :
    Eval stdModel (nEnv q w m e z n) (sEnv D G W T B C F) grammar ↔
    ATG.GrammarWidth.WidthLocal q w z W ∧ HeaderLocal q w m e G ∧
      (∀ r<m,RecordLocal q w e r G D) ∧ ProjectionLocal q w m D G T B := by
  simp only [grammar,Eval,eval_subBound]
  have hn1 : subNEnv stdModel (nEnv q w m e z n) (sEnv D G W T B C F) gramN =
      fullN q w m e z := by
    funext i
    by_cases hi : i≤3
    · have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases h with rfl|rfl|rfl|rfl <;> rfl
    · have h0 : i≠0 := by omega
      have h1 : i≠1 := by omega
      have h2 : i≠2 := by omega
      have h3 : i≠3 := by omega
      simp [subNEnv,nEnv,fullN,gramN,hi,h0,h1,h2,h3,evalTerm]
  have hs1 : subSEnv stdModel (sEnv D G W T B C F) gramS = fullS D G W := by
    funext i
    by_cases hi : i≤1
    · have h : i=0 ∨ i=1 := by omega
      rcases h with rfl|rfl <;> rfl
    · have h0 : i≠0 := by omega
      have h1 : i≠1 := by omega
      simp [subSEnv,sEnv,fullS,gramS,hi,h0,h1,Function.comp_def]
  have hn2 : subNEnv stdModel (nEnv q w m e z n) (sEnv D G W T B C F) projN =
      ATG.GrammarRuleProjection.numEnv q w m := by
    funext i
    by_cases hi : i≤1
    · have h : i=0 ∨ i=1 := by omega
      rcases h with rfl|rfl <;> rfl
    · have h0 : i≠0 := by omega
      have h1 : i≠1 := by omega
      simp [subNEnv,nEnv,ATG.GrammarRuleProjection.numEnv,projN,hi,h0,h1,evalTerm]
  have hs2 : subSEnv stdModel (sEnv D G W T B C F) projS = ATG.GrammarRuleProjection.strEnv D G T B := by
    funext i
    by_cases hi : i≤2
    · have h : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases h with rfl|rfl|rfl <;> rfl
    · have h0 : i≠0 := by omega
      have h1 : i≠1 := by omega
      have h2 : i≠2 := by omega
      simp [subSEnv,sEnv,ATG.GrammarRuleProjection.strEnv,projS,h0,h1,h2,Function.comp_def]
  rw [hn1,hs1,hn2,hs2,fullGrammarMatrix_standard,projectionMatrix_standard]
  exact ⟨fun ⟨⟨h1,h2,h3⟩,h4⟩=>⟨h1,h2,h3,h4⟩,fun ⟨h1,h2,h3,h4⟩=>⟨⟨h1,h2,h3⟩,h4⟩⟩

theorem cyk_standard (q w m e z n : Nat) (D G W T B C F : List Bool)
    (rs : List Rule) (hF : n≤F.length) (hR : RuleRelation q rs T B) :
    Eval stdModel (nEnv q w m e z n) (sEnv D G W T B C F) cyk ↔ Check q n rs F C := by
  simp only [cyk,eval_subBound]
  have hn : subNEnv stdModel (nEnv q w m e z n) (sEnv D G W T B C F) cykN =
      ATG.GrammarArbitraryCYK.numEnv q n := by
    funext i; by_cases h : i=0 <;> simp [subNEnv,nEnv,ATG.GrammarArbitraryCYK.numEnv,cykN,evalTerm,h]
  have hs : subSEnv stdModel (sEnv D G W T B C F) cykS =
      ATG.GrammarArbitraryCYK.strEnv C F T B := by
    funext i
    by_cases hi : i≤2
    · have h : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases h with rfl|rfl|rfl <;> rfl
    · have h0 : i≠0 := by omega
      have h1 : i≠1 := by omega
      have h2 : i≠2 := by omega
      simp [subSEnv,sEnv,ATG.GrammarArbitraryCYK.strEnv,cykS,h0,h1,h2,Function.comp_def]
  rw [hn,hs,cykMatrix_standard _ _ rs _ _ _ _ hF hR]

theorem marker_standard (q w m e z n : Nat) (D G W T B C F : List Bool) :
    Eval stdModel (nEnv q w m e z n) (sEnv D G W T B C F) marked ↔
      F.length=n+1 ∧ rawBit n F := by rfl

theorem root_standard (q w m e z n : Nat) (D G W T B C F : List Bool) :
    Eval stdModel (nEnv q w m e z n) (sEnv D G W T B C F) root ↔
      (n=0 ∧ e=1) ∨ (0<n ∧ bitAt C 0 0 n) := by
  simp only [root,V0.lt,Eval,ATG.GrammarBounded.indexTerm,eval_pair]
  simp only [evalTerm,stdModel,nEnv,sEnv]
  change (n=0 ∧ e=1) ∨ ((0≤n ∧ 0≠n) ∧ bitAt C 0 0 n) ↔ _
  rw [← Nat.lt_iff_le_and_ne]

theorem target_standard (q w m e z n : Nat) (D G W T B C F : List Bool) :
    Eval stdModel (nEnv q w m e z n) (sEnv D G W T B C F) target ↔
      Eval stdModel (fun _=>n) (fun _=>F) ATG.PowerGrammarHorizon.P2Raw := by
  rw [target,eval_subBound]
  rfl

theorem grammar_decode {q w m e z n : Nat} {D G W T B C F : List Bool}
    (h : Eval stdModel (nEnv q w m e z n) (sEnv D G W T B C F) grammar) :
    ∃ rs,decodeGrammar G=some (q,decide (e=1),rs) ∧ RuleRelation q rs T B := by
  obtain ⟨hw,hh,hr,hp⟩ := (grammar_standard _ _ _ _ _ _ _ _ _ _ _ _ _).mp h
  have he := hw.correct
  rw [he.2.1] at hh hr hp
  obtain ⟨rs,hd⟩ := whole_sound ((grammarMatrix_standard _ _ _ _ _ _).mpr ⟨hh,hr⟩)
  exact ⟨rs,hd,(projection_exact hh hr hd).mp hp⟩

theorem grammar_complete {G : List Bool} {q e n : Nat} {rs : List Rule} (C F : List Bool)
    (he : e≤1) (hd : decodeGrammar G=some (q,decide (e=1),rs)) :
    Eval stdModel (nEnv q (width q) rs.length e (2^(width q)) n)
      (sEnv (packedTable q (width q) G) G (ATG.GrammarWidth.widthTable q (width q))
        (terminalTable q rs) (binaryTable q rs) C F) grammar := by
  have hq := (ATG.GrammarLowerStandard.decodeGrammar_valid _ _ _ _ hd).1
  obtain ⟨hh,hr⟩ := (grammarMatrix_standard _ _ _ _ _ _).mp
    (whole_complete hd (header_of_decode he hd))
  exact (grammar_standard _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨ATG.GrammarWidth.widthTable_valid q hq,hh,hr,
      (projection_exact hh hr hd).mpr (ruleTables_correct q rs)⟩

#print axioms grammar_standard
#print axioms cyk_standard
#print axioms marker_standard
#print axioms root_standard
#print axioms target_standard
#print axioms grammar_decode
#print axioms grammar_complete
end ATG.GrammarBundle
