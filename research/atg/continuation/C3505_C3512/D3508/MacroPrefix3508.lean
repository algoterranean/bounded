import FiveWrites3508
import GrownGrid3505
import ReadChoose3492
namespace ATG.PAResearch.D3508
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229 ATG.PAResearch.L3237
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.D3500 ATG.PAResearch.A3505
open ATG.PAResearch.L2581
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def macroPrepTime3508(t i:A.α):A.α:=
  A.add t (A.succ (A.add (gridEnd3452 A P (A.succ (A.succ i))) (gridEnd3452 A P (A.succ (A.succ i)))))
noncomputable def macroReadCap3508(t i:A.α):A.α:=
  A.add (macroPrepTime3508 A P t i) (A.mul (readBudget3492 A P (A.succ i)) (num M 5))
noncomputable def macroWriteCap3508(t i:A.α):A.α:=
  A.add (A.succ (macroReadCap3508 A P t i)) (A.mul (writeTrackBudget3508 A P (A.succ (A.succ i))) (num M 5))

-- Actual source macro prefix from original boundary through growth,
-- five original source reads/choose, and five physical writes/moves
-- and rewinds. At genuine phase26 exact next original source cells,
-- headmarks, original row provenance, source destination/move
-- certificates. Only final virtual input/source dispatch remains.
include P in
theorem actualMacroPrefix3508(t srcN srcT srcI SW SF hsrc:A.α)(ans:Bool)
    (hrec:Eval M (stepEnvI M D.q D.b srcN srcT A.zero A.zero) (stringsI M D.E SW SF) (firstRecord ans))
    (hi:ltP A srcI srcT)
    (hgrid:GridMatches3452 A P D.q D.b srcN srcT srcI SW (A.succ srcI) (D.V (num M 0)))
    (hcur:shapeI2997 M D.q D.b srcN srcT srcI SW)
    (hnxt:shapeI2997 M D.q D.b srcN srcT (A.succ srcI) SW)
    (hstep:stepI M D.q D.b srcN srcT srcI D.E SW SF)
    (hsb:(M).bit (stateAtI M D.q D.b srcN srcT srcI D.s) SW)
    (hh:leP A hsrc (sc M srcN))(hhb:(M).bit (inputAtI M D.q D.b srcN srcT srcI hsrc) SW)
    (ha:inputSymbolI M srcN hsrc (num M (virtual D.side.val D.v)) SF)
    (hPaid:leP A (macroWriteCap3508 A P t srcI) D.T)
    (hf:scanFrame3484 A P D t 1 0 A.zero):
    ∃(time rid:A.α)(V:A.α→A.α→A.α),
      leP A time (macroWriteCap3508 A P t srcI)∧
      ltP A rid (A.mul (num M 972) D.q)∧
      nextStateI M D.q D.b srcN srcT srcI rid D.E SW∧nextInputI M D.q D.b srcN srcT srcI rid hsrc D.E SW∧workI M D.q D.b srcN srcT srcI rid D.E SW∧
      GridMatches3452 A P D.q D.b srcN srcT (A.succ srcI) SW (A.succ (A.succ srcI)) (V (num M 0))∧
      (∀x,V (num M 1) x=D.V (num M 1) x)∧
      writeFrame3492 A P D rid time 26 0 A.zero V:=by
  let cols:=A.succ srcI
  let newCols:=A.succ cols
  let tprep:=macroPrepTime3508 A P t srcI
  let readCap:=macroReadCap3508 A P t srcI
  let writeCap:=macroWriteCap3508 A P t srcI
  have hread:ltP A readCap D.T:=by
    apply lt_le_trans A C _ (A.succ readCap) _ (lt_self_succ A C _)
    exact le_trans A C _ _ _ (add_ge_left A _ _) hPaid
  have hprep:leP A tprep D.T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hread)
  have hp:leP A (A.succ (A.add (A.add (A.add t (A.succ (gridEnd3452 A P cols))) (num M 15)) (A.add (A.succ (gridEnd3452 A P cols)) (num M 13)))) D.T:=by
    rw [prepareTime3476 A P];exact hprep
  obtain ⟨f1,o1,p1⟩:=actualPreparePath3476 A P D.q D.b D.E D.R D.n D.T t D.e D.W D.F D.ip D.h D.k D.s D.side D.a D.v D.V D.q D.b srcN srcT srcI SW cols D.ctx D.hs D.ha D.hv D.hg hp hf.1 hgrid D.hIp D.hInput D.hV D.hk hf.2.1
  rw [prepareTime3476 A P] at f1 o1 p1
  let U:=appendTape3476 A P cols D.V
  have hQuery:∀x,U (num M 1) x=D.V (num M 1) x:=(appendGridFields3476 A P D.q D.b srcN srcT srcI SW cols D.V hgrid).2.2.2.2.2.2
  let D':ScanData3484 A P:={D with V:=U,hV:=(hQuery D.h).trans D.hV}
  have fprep:scanFrame3484 A P D' tprep 4 0 A.zero:=⟨f1,o1,fun j hj=>(hf.2.2 j hj).trans (p1 j hj)⟩
  have hcut:∀c,ltP A c cols→leP A c srcT:=fun c hc=>le_trans A C _ _ _ ((lt_succ_le A C _ _).mp hc) (lt_le A _ _ hi)
  have hReadPaid:leP A (A.succ (A.add tprep (A.mul (readBudget3492 A P cols) (num M 5)))) D.T:=(succ_le_lt A C _ _).mpr hread
  obtain ⟨tr,w,htr,hw,hreadI,hrid,hn,hm,hwork,f2,o2,p2⟩:=actualReadChoose3492 A P D' tprep srcN srcT srcI SW SF hsrc cols D.V rfl hgrid hcur hstep (lt_self_succ A C _) hcut hsb hh hhb ha hReadPaid fprep
  let rid:=scanRowI M D.s (num M (virtual D.side.val D.v)) (num M (w 0)) (num M (w 1)) (num M (w 2)) (num M (w 3)) (num M (w 4))
  let WD:WriteData3500 A P:={D:=D',rid:=rid,V:=U,hrid:=hrid,hV:=D'.hV}
  have hgrown:GridMatches3452 A P D.q D.b srcN srcT srcI SW newCols (U (num M 0)):=firstRecordGrowth3505 A P D.q D.b srcN srcT srcI D.E SW SF ans D.V hrec hi hgrid
  have hcut':∀c,ltP A c newCols→leP A c srcT:=fun c hc=>le_trans A C _ _ _ ((lt_succ_le A C _ _).mp hc) ((succ_le_lt A C _ _).mpr hi)
  have htr':leP A (sc M tr) (A.succ readCap):=by
    rw [scEq3005 A P]
    exact succ_mono A P _ _ htr
  have hWBound:leP A (A.add (sc M tr) (A.mul (writeTrackBudget3508 A P newCols) (num M 5))) writeCap:=
    addBoth3492 A P _ _ _ _ htr' (le_refl A C _)
  have hWritePaid:leP A (A.add (sc M tr) (A.mul (writeTrackBudget3508 A P newCols) (num M 5))) D.T:=le_trans A C _ _ _ hWBound hPaid
  have fw:wf3500 A P WD (sc M tr) 14 0 A.zero:=⟨f2,o2,p2⟩
  obtain ⟨time,V,hTime,hGrid,hQry,hFrame⟩:=actualFiveWrite3508 A P WD (sc M tr) srcN srcT srcI SW newCols hgrown
    (lt_self_succ A C cols) hcut' hcur hnxt hwork hWritePaid fw
  exact ⟨time,rid,V,le_trans A C _ _ _ hTime hWBound,hrid,hn,hm,hwork,hGrid,fun x=>(hQry x).trans (hQuery x),hFrame⟩
#print axioms actualMacroPrefix3508
end ATG.PAResearch.D3508
