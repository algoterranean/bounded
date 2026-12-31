import ReplyFormed3558
import FormedRank3558

namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSharpSearch1071 ATG.BinaryPVIteration
open ATG.BinaryPVOpenInduction ATG.BinaryPVCut ATG.BinaryPVConcreteBridge
open ATG.TwoSorted ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.ActualDecisionSyntax PaperI.StandardClocked PaperI.StandardUDec
open PaperI.PrefixStandard G3494
noncomputable section
set_option maxHeartbeats 4000000

def rankLead:Term 1:=substTerm ![qCarrier,bCarrier] rankEmit
def leadTerms : Fin 5→Term 2:=![.var 1,.var 0,substTerm (fun _=>.var 1) qCarrier,
  substTerm (fun _=>.var 1) bCarrier,substTerm (fun _=>.var 1) rankLead]

def leadActual (E D:Nat):Lead:=
  ⟨E,D,evalTerm qCarrier (fun _=>E),evalTerm bCarrier (fun _=>E),evalTerm rankLead (fun _=>E)⟩

theorem leadTerms_exact (E D:Nat):
    (fun j=>evalTerm (leadTerms j) ![D,E])=leadVec (leadActual E D):=by
  funext j
  fin_cases j
  · rfl
  · rfl
  · change evalTerm (substTerm (fun _=>.var 1) qCarrier) ![D,E]=_
    rw [eval_subst_std];rfl
  · change evalTerm (substTerm (fun _=>.var 1) bCarrier) ![D,E]=_
    rw [eval_subst_std];rfl
  · change evalTerm (substTerm (fun _=>.var 1) rankLead) ![D,E]=_
    rw [eval_subst_std];rfl

theorem leadActual_legal (l:Lead)(hl:legalLead l):legalLead (leadActual l.E l.D):=by
  obtain ⟨C,hp⟩:=std_code_legal (legalLead_valid l hl)
  change parseMarked .decision l.E.bits=some C at hp
  change 1≤l.D.size ∧ Eval stdCanonical
    (fun i=>if i=0 then (evalTerm qCarrier (fun _=>l.E)).size else (evalTerm bCarrier (fun _=>l.E)).size)
    (fun i=>if i=0 then stdStr l.E else stdStr (evalTerm rankLead (fun _=>l.E))) (staticFormula .decision)
  refine ⟨hl.1,?_⟩
  rw [qCarrier_exact hp,bCarrier_exact hp]
  apply (std_evalI _ _ _).mpr
  have he:(fun i=>(if i=0 then stdStr l.E else stdStr (evalTerm rankLead (fun _=>l.E))).val)=
      (fun i=>if i=0 then l.E.bits else (evalTerm rankLead (fun _=>l.E)).bits):=by
    funext i;by_cases h:i=0 <;> simp [h,stdStr]
  rw [he]
  apply (staticFormula_exact .decision C.q (width C.q) l.E.bits (evalTerm rankLead (fun _=>l.E)).bits).mpr
  refine ⟨C,rankRows C.q,hp,rfl,?_,rankRows_ok C.q⟩
  rw [rankLead,eval_subst_std]
  apply rankEmit_prefix
  · exact qCarrier_exact hp
  · exact bCarrier_exact hp


#print axioms leadTerms_exact
#print axioms leadActual_legal
end
end G3510

namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVLiteralGrammar
open ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000

theorem actual_projection (l:Lead)(c:Challenge)(r:Reply)(h:Game l c r):
    Game (leadActual l.E l.D) c (replyActual (leadActual l.E l.D) c r.Z r.a):=by
  obtain ⟨hl,hr⟩:=(game_components l c r).mp h
  have hlead:=leadActual_legal l hl
  have h':= (game_legal_replace l (leadActual l.E l.D) c r hl hlead rfl rfl).mp h
  exact (game_components _ _ _).mpr ⟨hlead,fun hc=>replyActual_valid _ _ _ (((game_components _ _ _).mp h').2 hc)⟩


def liftLeadActual (j:Fin 5):Term 6:=substTerm leadArgSub (leadTerms j)
def actualExpandMap:Sub 14 6:=
  ![replyTerms 6,replyTerms 5,replyTerms 4,replyTerms 3,replyTerms 2,replyTerms 1,replyTerms 0,
    .var 2,.var 3,liftLeadActual 4,liftLeadActual 3,liftLeadActual 2,liftLeadActual 1,liftLeadActual 0]
def leadValuesA (P:Structure)(x:Env P 6):Fin 5→P.Carrier:=
  fun j=>value P (leadTerms j) ![x 4,x 5]
def replyValuesA (P:Structure)(x:Env P 6):Fin 7→P.Carrier:=
  fun j=>value P (replyTerms j) x
def actualReducedAtom:OpenFormula 6:=openSub actualExpandMap flatAtom

theorem actual_expand_env (P:Structure)(x:Env P 6):
    envSub P x actualExpandMap=
      fullEnv (leadValuesA P x 0) (leadValuesA P x 1) (leadValuesA P x 2)
        (leadValuesA P x 3) (leadValuesA P x 4) (x 3) (x 2)
        (replyValuesA P x 0) (replyValuesA P x 1) (replyValuesA P x 2)
        (replyValuesA P x 3) (replyValuesA P x 4) (replyValuesA P x 5) (replyValuesA P x 6):=by
  have he:envSub P x leadArgSub=![x 4,x 5]:=by funext j;fin_cases j <;> rfl
  funext j
  fin_cases j <;> first
    | rfl
    | (change value P (liftLeadActual _) x=value P (leadTerms _) ![x 4,x 5];rw [liftLeadActual,value_subst,he])

theorem actual_expand_standard (x:Args 6):
    envSub standardStructure x actualExpandMap=
      gameEnv (leadActual (x 5) (x 4)) ⟨x 3,x 2⟩
        (replyActual (leadActual (x 5) (x 4)) ⟨x 3,x 2⟩ (x 1) (x 0)):=by
  have hl:leadValuesA standardStructure x=leadVec (leadActual (x 5) (x 4)):=by
    funext j
    unfold leadValuesA
    rw [standard_value]
    exact congrFun (leadTerms_exact (x 5) (x 4)) j
  have hr:replyValuesA standardStructure x=replyVec (replyActual (leadActual (x 5) (x 4))
      ⟨x 3,x 2⟩ (x 1) (x 0)):=by
    have hx:x=sixEnv (leadActual (x 5) (x 4)).E (leadActual (x 5) (x 4)).D (x 3) (x 2) (x 1) (x 0):=by
      funext j;fin_cases j <;> rfl
    funext j
    unfold replyValuesA
    rw [standard_value]
    exact (congrArg (evalTerm (replyTerms j)) hx).trans (congrFun (replyTerms_exact (leadActual (x 5) (x 4)) ⟨x 3,x 2⟩ (x 1) (x 0)) j)
  rw [actual_expand_env,hl,hr]
  rfl

theorem actual_open_project_standard (x:Args 14):
    standardEval x (.imp flatAtom (openSub projectMap actualReducedAtom)):=by
  rw [←standard_open]
  intro h
  let l:Lead:=⟨x 13,x 12,x 11,x 10,x 9⟩
  let c:Challenge:=⟨x 8,x 7⟩
  let r:Reply:=⟨x 6,x 5,x 4,x 3,x 2,x 1,x 0⟩
  have hx:x=gameEnv l c r:=by funext j;fin_cases j <;> rfl
  have hg:Game l c r:=by unfold Game;rw [←standard_open,←hx];exact h
  have hp:=actual_projection l c r hg
  apply (openSub_exact (P:=standardStructure) projectMap actualReducedAtom x).mpr
  unfold actualReducedAtom
  apply (openSub_exact (P:=standardStructure) actualExpandMap flatAtom (envSub standardStructure x projectMap)).mpr
  rw [actual_expand_standard]
  have hh:envSub standardStructure x projectMap=sixEnv l.E l.D c.F c.w r.Z r.a:=by
    funext j;fin_cases j <;> rfl
  rw [hh]
  exact (standard_open _ _).mpr hp

theorem actual_project_model {P:Structure}(HU:UOpen P)(x:Env P 14)
    (h:Holds P x (embedOpen flatAtom)):
    Holds P (envSub P x projectMap) (embedOpen actualReducedAtom):=
  (openSub_exact projectMap _ x).mp (HU _ actual_open_project_standard x h)

def ActualReducedD:Form 0:=
  .some (.some (.all (.all (.some (.some (embedOpen actualReducedAtom))))))

-- No external FP code existence premise. All actual terms above.
theorem actual_reduced_model_equiv {P:Structure}(HU:UOpen P):
    Holds P Fin.elim0 ActualReducedD↔Holds P Fin.elim0 BinaryTDec:=by
  rw [←normalized_flat_D_equiv HU,flat_shape]
  change (∃E D:P.Carrier,∀F w:P.Carrier,∃Z a:P.Carrier,
    Holds P (sixEnv E D F w Z a) (embedOpen actualReducedAtom))↔
    (∃E D Q0 B0 R:P.Carrier,∀F w:P.Carrier,∃T Q B N Z K a:P.Carrier,
      Holds P (fullEnv E D Q0 B0 R F w T Q B N Z K a) (embedOpen flatAtom))
  constructor
  · rintro ⟨E,D,h⟩
    let L:Fin 5→P.Carrier:=fun j=>value P (leadTerms j) ![D,E]
    refine ⟨L 0,L 1,L 2,L 3,L 4,?_⟩
    intro F w
    obtain ⟨Z,a,hr⟩:=h F w
    let x:=sixEnv E D F w Z a
    let R:=replyValuesA P x
    refine ⟨R 0,R 1,R 2,R 3,R 4,R 5,R 6,?_⟩
    have hh:leadValuesA P x=L:=rfl
    have hfull: Holds P (envSub P x actualExpandMap) (embedOpen flatAtom):=
      (openSub_exact actualExpandMap flatAtom x).mp hr
    rw [actual_expand_env,hh] at hfull
    exact hfull
  · rintro ⟨E,D,Q0,B0,R,h⟩
    refine ⟨E,D,?_⟩
    intro F w
    obtain ⟨T,Q,B,N,Z,K,a,hr⟩:=h F w
    have hh:=actual_project_model HU (fullEnv E D Q0 B0 R F w T Q B N Z K a) hr
    rw [projectEnv_exact] at hh
    exact ⟨Z,a,hh⟩

#print axioms actual_projection
#print axioms actual_expand_env
#print axioms actual_expand_standard
#print axioms actual_open_project_standard
#print axioms actual_project_model
#print axioms actual_reduced_model_equiv
end
end G3510
