import CheckExact2573
import NativePA2533
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open Arithmetic (feval)
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "M" => actual_PA_words A P

-- Explicit literal numeric calling conventions. Each checker graph is
-- computed by independently compiled Boolean operations and paid scans.
def rawCheckD : DFormula :=
  checkerGraph ordinaryRawVerifierFormula (fun _=>.zero) (fun i=>if i=0 then .var 0 else .var 1)

def staticCheckD : DFormula :=
  checkerGraph (PaperI.RankFormula.staticFormula .decision)
    (fun i=>if i=0 then .var 0 else .var 1) (fun i=>if i=0 then .var 2 else .var 3)

def terminalCheckD (v:Bool):DFormula :=
  checkerGraph (PaperI.TerminalFormula.firstRecord v)
    (fun i=>if i=0 then .var 0 else if i=1 then .var 1 else if i=2 then .var 2 else .var 3)
    (fun i=>if i=0 then .var 4 else if i=1 then .var 5 else .var 6)

def clockCheckD : DFormula :=
  checkerGraph PaperI.NativeFormula.clockFormula
    (fun i=>if i=0 then .add (.var 0) twoT else if i=1 then .var 1 else .var 2) (fun _=>.var 3)

def markCheckD : DFormula :=
  checkerGraph markedFormula (fun _=>.zero) (fun _=>.var 0)

def rawEnv (z w:A.α):A.Env
  | 0=>z
  | _=>w

def staticEnv (q b e R:A.α):A.Env
  | 0=>q
  | 1=>b
  | 2=>e
  | _=>R

def recordEnv (q b n t e Z z:A.α):A.Env
  | 0=>q
  | 1=>b
  | 2=>n
  | 3=>t
  | 4=>e
  | 5=>Z
  | _=>z

def clockEnv (n t d W:A.α):A.Env
  | 0=>n
  | 1=>t
  | 2=>d
  | _=>W

def Check (f:DFormula) (ρ:A.Env):Prop := feval E (Arithmetic.push (oneA A) ρ) f

theorem rawCheck_exact (z w:A.α):
    Check A P rawCheckD (rawEnv A z w) ↔
      Eval M (fun _=>A.zero) (rawInputs M z w) ordinaryRawVerifierFormula := by
  unfold Check rawCheckD
  rw [checker_graph_eval A P]
  have hn : Arithmetic.envT E (rawEnv A z w) (fun _=>.zero)=(fun _=>A.zero):=rfl
  have hs : Arithmetic.envT E (rawEnv A z w) (fun i=>if i=0 then .var 0 else .var 1)=rawInputs M z w:=by
    funext i; cases i <;> rfl
  rw [hn,hs]
  constructor
  · intro h;exact (boolRel_one A P _ _ h).mp rfl
  · intro h;exact Or.inl ⟨h,rfl⟩

theorem staticCheck_exact (q b e R:A.α):
    Check A P staticCheckD (staticEnv A q b e R) ↔
      Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (PaperI.RankFormula.staticFormula .decision) := by
  unfold Check staticCheckD
  rw [checker_graph_eval A P]
  have hn : Arithmetic.envT E (staticEnv A q b e R) (fun i=>if i=0 then .var 0 else .var 1)=(fun i=>if i=0 then q else b):=by funext i;cases i <;> rfl
  have hs : Arithmetic.envT E (staticEnv A q b e R) (fun i=>if i=0 then .var 2 else .var 3)=(fun i=>if i=0 then e else R):=by funext i;cases i <;> rfl
  rw [hn,hs]
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

theorem terminalCheck_exact (v:Bool) (q b n t e Z z:A.α):
    Check A P (terminalCheckD v) (recordEnv A q b n t e Z z) ↔
      Eval M (terminalNums M q b n t) (terminalStrings M e z Z) (PaperI.TerminalFormula.firstRecord v) := by
  unfold Check terminalCheckD
  rw [checker_graph_eval A P]
  have hn:Arithmetic.envT E (recordEnv A q b n t e Z z)
      (fun i=>if i=0 then .var 0 else if i=1 then .var 1 else if i=2 then .var 2 else .var 3)=terminalNums M q b n t:=by
    funext i;rcases i with _|_|_|i <;> rfl
  have hs:Arithmetic.envT E (recordEnv A q b n t e Z z)
      (fun i=>if i=0 then .var 4 else if i=1 then .var 5 else .var 6)=terminalStrings M e z Z:=by
    funext i;rcases i with _|_|i <;> rfl
  rw [hn,hs]
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

theorem clockCheck_exact (n t d W:A.α):
    Check A P clockCheckD (clockEnv A n t d W) ↔
      Eval M (clockNums M n t d) (fun _=>W) PaperI.NativeFormula.clockFormula := by
  unfold Check clockCheckD
  rw [checker_graph_eval A P]
  have hn:Arithmetic.envT E (clockEnv A n t d W)
      (fun i=>if i=0 then .add (.var 0) twoT else if i=1 then .var 1 else .var 2)=clockNums M n t d:=by
    funext i
    rcases i with _|_|i
    · change A.add n (twoA A)=A.add n (ATGPaperIIIV0Arith.nv M 2)
      congr 1
      change twoA A=A.add (A.add A.zero (oneA A)) (oneA A)
      rw [zero_add A C0,add_one A C0]; rfl
    · rfl
    · rfl
  have hs:Arithmetic.envT E (clockEnv A n t d W) (fun _=>.var 3)=(fun _=>W):=rfl
  rw [hn,hs]
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

theorem markCheck_exact (z:A.α):
    Check A P markCheckD (fun _=>z) ↔ Eval M (fun _=>A.zero) (fun _=>z) markedFormula := by
  unfold Check markCheckD
  rw [checker_graph_eval A P]
  change BoolRel A (oneA A) (Eval M (fun _=>A.zero) (fun _=>z) markedFormula)↔_
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

def NumericSat (z:A.α):Prop:=∃w,Check A P rawCheckD (rawEnv A z w)
def NumericValid (e:A.α):Prop:=∃q b R,Check A P staticCheckD (staticEnv A q b e R)
def NumericTerminal (v:Bool) (e z d:A.α):Prop:=
  ∃t q b n Z W,Check A P (terminalCheckD v) (recordEnv A q b n t e Z z)∧
                  Check A P clockCheckD (clockEnv A n t d W)

theorem numeric_sat_exact (z:A.α):NumericSat A P z↔OrdinarySatI M z:=by
  unfold NumericSat OrdinarySatI
  simp only [rawCheck_exact A P]
  rfl

theorem numeric_valid_exact (e:A.α):NumericValid A P e↔ValidDecCodeI M e:=by
  unfold NumericValid ValidDecCodeI
  simp only [staticCheck_exact A P]
  rfl

theorem numeric_terminal_exact (v:Bool) (e z d:A.α):NumericTerminal A P v e z d↔ClockedTerminalI M v e z d:=by
  unfold NumericTerminal ClockedTerminalI
  simp only [terminalCheck_exact A P,clockCheck_exact A P]
  rfl

-- This failure predicate uses independently compiled arithmetic scan
-- checks for the historical native fields. It is *not* claimed itself PR:
-- existential unbounded witnesses still need a verified finite bound.
def NumericBad (e d z:A.α):Prop :=
  Check A P markCheckD (fun _=>z) ∧
  ¬((NumericTerminal A P true e z d∧NumericSat A P z)∨
    (NumericTerminal A P false e z d∧¬NumericSat A P z))

def NumericD : Prop :=
  ∃e d,leP A (oneA A) d∧NumericValid A P e∧∀z,¬NumericBad A P e d z

theorem numericD_exact (ρ:A.Env):feval A ρ PA_TDec ↔ NumericD A P := by
  classical
  rw [ATG.PAResearch.L2533.actual_named_PA_semantics A P]
  unfold OrdinaryTDecI NumericD NumericBad
  simp only [numeric_valid_exact A P,numeric_terminal_exact A P,numeric_sat_exact A P,
    markCheck_exact A P,ATG.PAResearch.L2533.actual_marker_sem A P]
  constructor
  · rintro ⟨e,d,hd,he,h⟩
    exact ⟨e,d,hd,he,fun z hn=>hn.2 (h z hn.1)⟩
  · rintro ⟨e,d,hd,he,h⟩
    refine ⟨e,d,hd,he,?_⟩
    intro z hz
    exact Classical.byContradiction (fun hn=>h z ⟨hz,hn⟩)

#print axioms rawCheck_exact
#print axioms staticCheck_exact
#print axioms terminalCheck_exact
#print axioms clockCheck_exact
#print axioms numericD_exact
end ATG.PAResearch.L2573
