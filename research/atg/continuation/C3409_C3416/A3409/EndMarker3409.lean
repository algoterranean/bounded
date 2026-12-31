import Canonical3409
namespace ATG.PAResearch.A3409
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

theorem endMarkerTable(a:Nat)(ha:a<4):staticTag (scanN 9 a 0 0)=10∧
    staticAction (scanN 9 a 0 0) 0=0∧staticAction (scanN 9 a 0 0) 1=2∧
    staticAction (scanN 9 a 0 0) 2=1∧staticAction (scanN 9 a 0 0) 3=1∧
    staticAction (scanN 9 a 0 0) 4=2∧staticAction (scanN 9 a 0 0) 5=0:=by
  have ht:=widthTableExact ⟨9,by decide⟩ ⟨a,ha⟩ ⟨0,by decide⟩ ⟨0,by decide⟩ (by decide)
  exact ⟨ht.1,ht.2 0,ht.2 1,ht.2 2,ht.2 3,ht.2 4,ht.2 5⟩

noncomputable def markedV(mx j p:A.α):A.α:=if j≠A.zero∧p=A.succ mx then num M 2 else scanV A P mx j p

def MarkedWidthFrame(q b n T i ip mx W:A.α):Prop:=
  SFrame A P q b n T i (num M 10) ip W (scanH A (A.succ (A.succ mx))) (markedV A P mx)∧
  (M).bit (sOutLen M q b n T i A.zero) W

include P in
theorem widthCellBlank(mx:A.α):widthCell A P mx (A.succ mx)=A.zero:=by
  have hne:A.succ mx≠A.zero:=by intro h;exact lt_irrefl A C A.zero (h ▸ succ_pos A C mx)
  have hnot:¬leP A (A.succ mx) mx:=lt_not_le A C _ _ (lt_self_succ A C _)
  simp [widthCell,hne,hnot]

include P in
theorem endMarkerStep(ρ:A.Env)(q b n T i e W F ip mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hip:leP A ip (sc M n))
    (hf:WidthFrame A P q b n T i (num M 9) ip (A.succ mx) mx W):
    MarkedWidthFrame A P q b n T (sc M i) ip mx W:=by
  obtain ⟨a,ha,hsym⟩:=inpTotalNat A P n ip F hip
  obtain ⟨hd,h0,h1,h2,h3,h4,h5⟩:=endMarkerTable a ha
  let H:=scanH A (A.succ mx)
  let H':=scanH A (A.succ (A.succ mx))
  have hm:inputMoveI M ip ip (num M (staticAction (scanN 9 a 0 0) 2)) (sc M n):=by
    rw [h2];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hHead:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (rowMv A P (scanN 9 a 0 0) j):=by
    intro j hj
    unfold H H' scanH rowMv
    rw [h3,h4]
    by_cases he:j=A.zero
    · simp [he];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
    · simp [he];exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→
      (p=H j→markedV A P mx j p=rowWr A P (scanN 9 a 0 0) j)∧(p≠H j→markedV A P mx j p=scanV A P mx j p):=by
    intro j p hj hp
    unfold H scanH markedV rowWr scanV
    rw [h0,h1]
    by_cases hz:j=A.zero <;> by_cases he:p=A.succ mx <;> simp [hz,he,show num M 0=A.zero by rfl]
  have hh:=staticSilentStep A P ρ q b n T i e W F ip ip A.zero 9 a 0 0 H H' (scanV A P mx) (markedV A P mx)
    ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht (by decide) ha (by decide) (by decide) hf.1 hip hsym
    (scanWorkZero A P _ _) ((scanWorkOne A P _ _).trans (widthCellBlank A P _)) hm hHead hNew h5 (zero_le A C _) hf.2
  unfold staticDestV at hh
  rw [hd,if_pos (by decide : 10<68)] at hh
  exact hh

#print axioms endMarkerTable
#print axioms widthCellBlank
#print axioms endMarkerStep
end ATG.PAResearch.A3409
