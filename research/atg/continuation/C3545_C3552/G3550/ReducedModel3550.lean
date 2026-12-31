import RecoverReply3550

namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVLiteralGrammar
open ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000

-- Exact interface: genuine formed representatives of the two deterministic
-- standard decoders. Their correctness is a standard equality, not an
-- arbitrary-model hypothesis or a hidden search oracle.
def leadVec (l:Lead):Fin 5→Nat:=![l.E,l.D,l.Q0,l.B0,l.R]
def replyVec (r:Reply):Fin 7→Nat:=![r.T,r.Q,r.B,r.N,r.Z,r.K,r.a]

structure DecodeTerms where
  lead : Fin 5→Term 2
  reply : Fin 7→Term 6
  lead_correct : ∀x:Args 2,∀j,evalTerm (lead j) x=leadVec (canonicalLead (x 1) (x 0)) j
  reply_correct : ∀x:Args 6,∀j,evalTerm (reply j) x=
    replyVec (recoverReply (canonicalLead (x 5) (x 4)) ⟨x 3,x 2⟩ (x 1) (x 0)) j

def openSub {n m:Nat}(s:Sub n m):OpenFormula n→OpenFormula m
 | .falsum=>.falsum
 | .eq a b=>.eq (substTerm s a) (substTerm s b)
 | .le a b=>.le (substTerm s a) (substTerm s b)
 | .not p=>.not (openSub s p)
 | .and p q=>.and (openSub s p) (openSub s q)
 | .or p q=>.or (openSub s p) (openSub s q)
 | .imp p q=>.imp (openSub s p) (openSub s q)

theorem openSub_exact {P:Structure}{n m:Nat}(s:Sub n m)(p:OpenFormula n)(x:Env P m):
    Holds P x (embedOpen (openSub s p))↔Holds P (envSub P x s) (embedOpen p):=by
  induction p with
  | falsum=>rfl
  | eq a b | le a b=>simp only [openSub,embedOpen,Holds,value_subst]
  | not p hp=>simp only [openSub,embedOpen,Holds,hp]
  | and p q hp hq | or p q hp hq | imp p q hp hq=>simp only [openSub,embedOpen,Holds,hp,hq]

def sixEnv {α:Type}(E D F w Z a:α):Fin 6→α:=
  extend a (extend Z (extend w (extend F (extend D (extend E Fin.elim0)))))
def fullEnv {α:Type}(E D Q0 B0 R F w T Q B N Z K a:α):Fin 14→α:=
  extend a (extend K (extend Z (extend N (extend B (extend Q (extend T
    (extend w (extend F (extend R (extend B0 (extend Q0 (extend D (extend E Fin.elim0)))))))))))))

def leadArgSub:Sub 2 6:=![.var 4,.var 5]
def leadLift (dec:DecodeTerms)(j:Fin 5):Term 6:=substTerm leadArgSub (dec.lead j)
def expandMap (dec:DecodeTerms):Sub 14 6:=
  ![dec.reply 6,dec.reply 5,dec.reply 4,dec.reply 3,dec.reply 2,dec.reply 1,dec.reply 0,
    .var 2,.var 3,leadLift dec 4,leadLift dec 3,leadLift dec 2,leadLift dec 1,leadLift dec 0]
def projectMap:Sub 6 14:=![.var 0,.var 2,.var 7,.var 8,.var 12,.var 13]

def leadValues (P:Structure)(dec:DecodeTerms)(x:Env P 6):Fin 5→P.Carrier:=
  fun j=>value P (dec.lead j) ![x 4,x 5]
def replyValues (P:Structure)(dec:DecodeTerms)(x:Env P 6):Fin 7→P.Carrier:=
  fun j=>value P (dec.reply j) x

theorem expandEnv_exact (P:Structure)(dec:DecodeTerms)(x:Env P 6):
    envSub P x (expandMap dec)=
      fullEnv (leadValues P dec x 0) (leadValues P dec x 1) (leadValues P dec x 2)
        (leadValues P dec x 3) (leadValues P dec x 4) (x 3) (x 2)
        (replyValues P dec x 0) (replyValues P dec x 1) (replyValues P dec x 2)
        (replyValues P dec x 3) (replyValues P dec x 4) (replyValues P dec x 5) (replyValues P dec x 6):=by
  have he:envSub P x leadArgSub=![x 4,x 5]:=by funext j;fin_cases j <;> rfl
  funext j
  fin_cases j <;> first
    | rfl
    | (change value P (leadLift dec _) x=value P (dec.lead _) ![x 4,x 5];rw [leadLift,value_subst,he])

theorem projectEnv_exact (P:Structure)(E D Q0 B0 R F w T Q B N Z K a:P.Carrier):
    envSub P (fullEnv E D Q0 B0 R F w T Q B N Z K a) projectMap=sixEnv E D F w Z a:=by
  funext j;fin_cases j <;> rfl

theorem expandEnv_standard (dec:DecodeTerms)(x:Args 6):
    envSub standardStructure x (expandMap dec)=
      gameEnv (canonicalLead (x 5) (x 4)) ⟨x 3,x 2⟩
        (recoverReply (canonicalLead (x 5) (x 4)) ⟨x 3,x 2⟩ (x 1) (x 0)):=by
  have hl:leadValues standardStructure dec x=leadVec (canonicalLead (x 5) (x 4)):=by
    funext j
    unfold leadValues
    rw [standard_value,dec.lead_correct]
    rfl
  have hr:replyValues standardStructure dec x=replyVec (recoverReply (canonicalLead (x 5) (x 4))
      ⟨x 3,x 2⟩ (x 1) (x 0)):=by
    funext j;unfold replyValues;rw [standard_value,dec.reply_correct]
  rw [expandEnv_exact,hl,hr]
  rfl

def reducedAtom (dec:DecodeTerms):OpenFormula 6:=openSub (expandMap dec) flatAtom

-- The projection implication is a single standard-true open formula.
-- No quantified correctness or saturation premise is transferred.
theorem project_open_standard (dec:DecodeTerms)(x:Args 14):
    standardEval x (.imp flatAtom (openSub projectMap (reducedAtom dec))):=by
  rw [←standard_open]
  intro h
  let l:Lead:=⟨x 13,x 12,x 11,x 10,x 9⟩
  let c:Challenge:=⟨x 8,x 7⟩
  let r:Reply:=⟨x 6,x 5,x 4,x 3,x 2,x 1,x 0⟩
  have hx:x=gameEnv l c r:=by funext j;fin_cases j <;> rfl
  have hg:Game l c r:=by unfold Game;rw [←standard_open,←hx];exact h
  have hl:=((game_components l c r).mp hg).1
  have hp:=projectGame (canonicalLead l.E l.D) c r ((canonicalLead_game l hl c r).mp hg)
  apply (openSub_exact (P:=standardStructure) projectMap (reducedAtom dec) x).mpr
  unfold reducedAtom
  apply (openSub_exact (P:=standardStructure) (expandMap dec) flatAtom (envSub standardStructure x projectMap)).mpr
  rw [expandEnv_standard]
  have hh:envSub standardStructure x projectMap=sixEnv l.E l.D c.F c.w r.Z r.a:=by
    funext j;fin_cases j <;> rfl
  rw [hh]
  exact (standard_open _ _).mpr hp

theorem project_open_model {P:Structure}(HU:UOpen P)(dec:DecodeTerms)(x:Env P 14)
    (h:Holds P x (embedOpen flatAtom)):
    Holds P (envSub P x projectMap) (embedOpen (reducedAtom dec)):=
  (openSub_exact projectMap _ x).mp (HU _ (project_open_standard dec) x h)

def ReducedD (dec:DecodeTerms):Form 0:=
  .some (.some (.all (.all (.some (.some (embedOpen (reducedAtom dec)))))))

theorem reduced_model_equiv {P:Structure}(HU:UOpen P)(dec:DecodeTerms):
    Holds P Fin.elim0 (ReducedD dec)↔Holds P Fin.elim0 BinaryTDec:=by
  rw [←normalized_flat_D_equiv HU,flat_shape]
  change (∃E D:P.Carrier,∀F w:P.Carrier,∃Z a:P.Carrier,
    Holds P (sixEnv E D F w Z a) (embedOpen (reducedAtom dec)))↔
    (∃E D Q0 B0 R:P.Carrier,∀F w:P.Carrier,∃T Q B N Z K a:P.Carrier,
      Holds P (fullEnv E D Q0 B0 R F w T Q B N Z K a) (embedOpen flatAtom))
  constructor
  · rintro ⟨E,D,h⟩
    let L:Fin 5→P.Carrier:=fun j=>value P (dec.lead j) ![D,E]
    refine ⟨L 0,L 1,L 2,L 3,L 4,?_⟩
    intro F w
    obtain ⟨Z,a,hr⟩:=h F w
    let x:=sixEnv E D F w Z a
    let R:=replyValues P dec x
    refine ⟨R 0,R 1,R 2,R 3,R 4,R 5,R 6,?_⟩
    have hh:leadValues P dec x=L:=rfl
    have hfull: Holds P (envSub P x (expandMap dec)) (embedOpen flatAtom):=
      (openSub_exact (expandMap dec) flatAtom x).mp hr
    rw [expandEnv_exact,hh] at hfull
    exact hfull
  · rintro ⟨E,D,Q0,B0,R,h⟩
    refine ⟨E,D,?_⟩
    intro F w
    obtain ⟨T,Q,B,N,Z,K,a,hr⟩:=h F w
    have hh:=project_open_model HU dec (fullEnv E D Q0 B0 R F w T Q B N Z K a) hr
    rw [projectEnv_exact] at hh
    exact ⟨Z,a,hh⟩

#print axioms openSub_exact
#print axioms expandEnv_exact
#print axioms projectEnv_exact
#print axioms expandEnv_standard
#print axioms project_open_standard
#print axioms project_open_model
#print axioms reduced_model_equiv
end
end G3510
