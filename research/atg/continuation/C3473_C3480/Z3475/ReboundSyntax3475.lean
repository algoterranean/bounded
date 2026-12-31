import ClearSyntax3455
import RebindFrame3455
namespace ATG.PAResearch.Z3475
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.ROOT3455
open Arithmetic (feval teval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- ReboundFrame is an exact empty-append ClearFrame when metadata is
-- consumed only within the original variable width.
include P in
theorem reboundEmptyClear3475(q b n T row s ip h mx k U r out W:A.α)(hr:leP A r mx):
    ClearFrame A P q b n T row s ip h mx k U r A.zero A.zero out W↔
      ReboundFrame A P q b n T row s ip h mx k U r out W:=by
  have hh:=rebindClearFrame3455 A P q b n T row s ip h mx k U r A.zero A.zero U out W
    hr (fun _ _=>Iff.rfl) (fun i hi=>False.elim (not_lt_zero A C i hi))
  rw [(C).add0] at hh
  exact hh

-- Actual literal syntax, free [q,b,n,T,row,s,ip,h,mx,k,U,r,out,W].
def reboundMap3475:TS:=fun j=>match j with
  | 12 => .zero
  | 13 => .zero
  | 14 => .var 12
  | 15 => .var 13
  | _ => .var j
def reboundD3475:DFormula:=substF reboundMap3475 clearFrameD3455

include P in
theorem reboundDExact3475(ρ:A.Env)(hr:leP A (ρ 11) (ρ 8)):
    feval E ρ reboundD3475↔
      ReboundFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7)
        (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13):=by
  unfold reboundD3475
  rw [Arithmetic.substF_eval,clearFrameExact3455]
  simp only [reboundMap3475,Arithmetic.envT,Arithmetic.teval]
  exact reboundEmptyClear3475 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr

#print axioms reboundEmptyClear3475
#print axioms reboundDExact3475
end ATG.PAResearch.Z3475
