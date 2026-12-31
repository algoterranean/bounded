import InitialMatches3460
import InitFull3460
namespace ATG.PAResearch.D3468
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387
open ATG.PAResearch.A3377 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
-- True initial source history, actual compiled target call entry,
-- exact 33-step physical source-grid synchronization.
include P in
theorem actualInitialSource3468(q b E R n T t e W F ip h k srcN srcT SW QUERY:A.α)(a:Nat)(query:A.α→A.α)
    (ctx:CoreCtx3452 A P q b E R n T e W F)
    (hPaid:leP A (A.add t (num M 33)) T)(ha:a<4)(hQ:query h=num M 2)
    (hFrame:SFrame A P (wrapQ A P q) (width3460 A P q) n T t (num M 67) ip W
      (initHead3452 A P h 0) (initTape3452 A P query 0))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) (width3460 A P q) n T t k) W)
    (hSrc:Eval M (stepEnvI M q b srcN srcT A.zero A.zero) (stringsI M E SW QUERY) (dynInitial .decision 0)):
    SFrame A P (wrapQ A P q) (width3460 A P q) n T (A.add t (num M 33)) (A.add (num M 67) (initBoundary3460 A P q)) ip W
      (initHead3452 A P h 0) (initTape3452 A P query 17)∧
    (M).bit (sOutLen M (wrapQ A P q) (width3460 A P q) n T (A.add t (num M 33)) k) W∧
    (∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q) (width3460 A P q) n T t j) W↔
      (M).bit (sOutBit M (wrapQ A P q) (width3460 A P q) n T (A.add t (num M 33)) j) W))∧
    GridMatches3452 A P q b srcN srcT A.zero SW (num M 1) (initTape3452 A P query 17 A.zero):=by
  obtain ⟨hf,ho,hprev⟩:=actualInitGrid3460 A P q b E R n T t e W F ip h k a query ctx hPaid ha hQ hFrame hIp hInput hk hOut
  exact ⟨hf,ho,hprev,initMatches3460 A P q b srcN srcT E SW QUERY query hSrc⟩
#print axioms actualInitialSource3468
end ATG.PAResearch.D3468
