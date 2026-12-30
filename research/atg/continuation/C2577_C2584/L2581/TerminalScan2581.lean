import TerminalFinite2581
import SatScan2581
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval push teval)
open ATG.TwoSorted
open PaperI.Native
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "M" => actual_PA_words A P

def scanAtMap (o count:PATerm) (params:TS):TS
  | 0=>o
  | 1=>count
  | j+2=>params j

def scanAt (f:DFormula) (o count:PATerm) (params:TS):DFormula:=
  substF (scanAtMap o count params) (scanGraphD f)

theorem scanAt_eval (ρ:A.Env) (f:DFormula) (o count:PATerm) (params:TS) (p:A.α→Prop)
    (spec:∀i v,feval E (Arithmetic.push v (Arithmetic.push i (Arithmetic.envT E ρ params))) f↔BoolRel A v (p i)):
    feval E ρ (scanAt f o count params)↔BoolRel A (teval E ρ o) (∃i,ltP A i (teval E ρ count)∧p i) := by
  unfold scanAt
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ (scanAtMap o count params)=Arithmetic.push (teval E ρ o) (Arithmetic.push (teval E ρ count) (Arithmetic.envT E ρ params)):=by
    funext i;rcases i with _|_|i <;> rfl
  rw [he]
  exact scan_bool_eval A P f _ _ _ p spec

def termScanPerm : TS
  | 0=>.var 0
  | 1=>.var 4
  | 2=>.var 3
  | 3=>.var 5
  | 4=>.var 2
  | 5=>.var 6
  | 6=>.var 1
  | _=>.var 7

def termScanChild (v:Bool):DFormula:=substF termScanPerm (terminalCheckD v)

def terminalCell (v:Bool) (e z n q b t Z:A.α):Prop :=
  Check A P (terminalCheckD v) (recordEnv A q b n t e Z z)

theorem terminal_graph_bool (v:Bool) (o q b n t e Z z:A.α):
    feval E (Arithmetic.push o (recordEnv A q b n t e Z z)) (terminalCheckD v) ↔
      BoolRel A o (terminalCell A P v e z n q b t Z) := by
  unfold terminalCell Check terminalCheckD
  rw [checker_graph_eval A P,checker_graph_eval A P]
  exact boolRel_congr A _ (by
    constructor
    · intro h;exact Or.inl ⟨h,rfl⟩
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact h
      · exact False.elim ((C0).noZero A.zero h))

theorem termScanChild_eval (v:Bool) (ρ:A.Env):
    feval E ρ (termScanChild v) ↔BoolRel A (ρ 0) (terminalCell A P v (ρ 6) (ρ 7) (ρ 5) (ρ 4) (ρ 3) (ρ 2) (ρ 1)) := by
  unfold termScanChild
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ termScanPerm=Arithmetic.push (ρ 0) (recordEnv A (ρ 4) (ρ 3) (ρ 5) (ρ 2) (ρ 6) (ρ 1) (ρ 7)):=by
    funext i;rcases i with _|_|_|_|_|_|_|i <;> rfl
  rw [he]
  exact terminal_graph_bool A P _ _ _ _ _ _ _ _ _

def retainParams : TS := fun i=>.var (i+1)

def scanZ (v:Bool):DFormula:=scanAt (termScanChild v) (.var 0) (.var 9) retainParams
def scanT (v:Bool):DFormula:=scanAt (scanZ v) (.var 0) (.succ (.var 7)) retainParams
def scanB (v:Bool):DFormula:=scanAt (scanT v) (.var 0) (.succ (.var 5)) retainParams
def scanQ (v:Bool):DFormula:=scanAt (scanB v) (.var 0) (.succ (.var 4)) retainParams

theorem scanZ_eval (v:Bool) (ρ:A.Env):
    feval E ρ (scanZ v) ↔
      BoolRel A (ρ 0) (∃Z,ltP A Z (ρ 9)∧terminalCell A P v (ρ 5) (ρ 6) (ρ 4) (ρ 3) (ρ 2) (ρ 1) Z) := by
  unfold scanZ
  exact scanAt_eval A P ρ _ _ _ _ _ (fun i w=>termScanChild_eval A P v _)

theorem scanT_eval (v:Bool) (ρ:A.Env):
    feval E ρ (scanT v) ↔
      BoolRel A (ρ 0) (∃t,leP A t (ρ 7)∧∃Z,ltP A Z (ρ 8)∧terminalCell A P v (ρ 4) (ρ 5) (ρ 3) (ρ 2) (ρ 1) t Z) := by
  unfold scanT
  have he:=scanAt_eval A P ρ (scanZ v) (.var 0) (.succ (.var 7)) retainParams
    (fun t=>∃Z,ltP A Z (ρ 8)∧terminalCell A P v (ρ 4) (ρ 5) (ρ 3) (ρ 2) (ρ 1) t Z)
    (fun i w=>scanZ_eval A P v _)
  change (feval E ρ _↔BoolRel A (ρ 0) (∃t,ltP A t (A.succ (ρ 7))∧_)) at he
  simpa only [lt_succ_le A C0] using he

theorem scanB_eval (v:Bool) (ρ:A.Env):
    feval E ρ (scanB v) ↔
      BoolRel A (ρ 0) (∃b,leP A b (ρ 5)∧∃t,leP A t (ρ 6)∧∃Z,ltP A Z (ρ 7)∧terminalCell A P v (ρ 3) (ρ 4) (ρ 2) (ρ 1) b t Z) := by
  unfold scanB
  have he:=scanAt_eval A P ρ (scanT v) (.var 0) (.succ (.var 5)) retainParams
    (fun b=>∃t,leP A t (ρ 6)∧∃Z,ltP A Z (ρ 7)∧terminalCell A P v (ρ 3) (ρ 4) (ρ 2) (ρ 1) b t Z)
    (fun i w=>scanT_eval A P v _)
  change (feval E ρ _↔BoolRel A (ρ 0) (∃b,ltP A b (A.succ (ρ 5))∧_)) at he
  simpa only [lt_succ_le A C0] using he

theorem scanQ_eval (v:Bool) (ρ:A.Env):
    feval E ρ (scanQ v) ↔
      BoolRel A (ρ 0) (∃q,leP A q (ρ 4)∧∃b,leP A b (ρ 4)∧∃t,leP A t (ρ 5)∧∃Z,ltP A Z (ρ 6)∧terminalCell A P v (ρ 2) (ρ 3) (ρ 1) q b t Z) := by
  unfold scanQ
  have he:=scanAt_eval A P ρ (scanB v) (.var 0) (.succ (.var 4)) retainParams
    (fun q=>∃b,leP A b (ρ 4)∧∃t,leP A t (ρ 5)∧∃Z,ltP A Z (ρ 6)∧terminalCell A P v (ρ 2) (ρ 3) (ρ 1) q b t Z)
    (fun i w=>scanB_eval A P v _)
  change (feval E ρ _↔BoolRel A (ρ 0) (∃q,ltP A q (A.succ (ρ 4))∧_)) at he
  simpa only [lt_succ_le A C0] using he

#print axioms scanAt_eval
#print axioms termScanChild_eval
#print axioms scanQ_eval
end ATG.PAResearch.L2581
