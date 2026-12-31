import StaticEmit3467
import RebindFrame3455
import CountBridge3439
import Canonical3409
namespace ATG.PAResearch.Z3467
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 13000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Original flipBack state27 scanning the actual left query marker.
-- The six physical fields are the historical literal row, not a
-- hypothesized output action.
theorem flipBackRow3467:
    staticTag (scanN 27 3 0 2)=13∧
    staticAction (scanN 27 3 0 2) 0=0∧staticAction (scanN 27 3 0 2) 1=2∧
    staticAction (scanN 27 3 0 2) 2=1∧staticAction (scanN 27 3 0 2) 3=1∧
    staticAction (scanN 27 3 0 2) 4=1∧staticAction (scanN 27 3 0 2) 5=2:=by decide

-- Actual post-NO positive-query rebind at the left marker emits a 1
-- and returns to genuine state13 with unchanged query, scratch, heads,
-- and all old output bits. NO-path sign mutation/rewind separately.
include P in
theorem flipBackEmit3467(ρ:A.Env)(q b n T i e W F mx k U r out:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hr:leP A r mx)(hout:leP A out T)
    (hf:ReboundFrame A P q b n T i (num M 27) (A.succ n) (A.succ mx) mx k U r out W):
    ReboundFrame A P q b n T (A.succ i) (num M 13) (A.succ n) (A.succ mx) mx k U r (A.succ out) W∧
      leP A (A.succ out) T∧(M).bit (sOutBit M q b n T (A.succ i) out) W∧
      ∀j,ltP A j out→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (A.succ i) j) W):=by
  let H:=CountH A A.zero (A.succ mx)
  let V:=ReboundV A P mx k U r
  let I:=scanN 27 3 0 2
  obtain ⟨hd,h0,h1,h2,h3,h4,h5⟩:=flipBackRow3467
  have hv0:V A.zero (H A.zero)=num M 0:=by simp [H,V,CountH,ReboundV];rfl
  have hv1:V (num M 1) (H (num M 1))=num M 2:=by
    simpa [H,V,CountH,ReboundV,nOneNe A P] using countDelimiter3439 A P mx k U A.zero r hr
  have hHead:∀j,ltP A j (num M 2)→moveI M (H j) (H j) (rowMv A P I j):=by
    intro j hj
    have he:rowMv A P I j=num M 1:=by unfold rowMv;change _=num M 1;rw [show staticAction I 3=1 from h3,show staticAction I 4=1 from h4];split<;>rfl
    rw [he];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→
    (p=H j→V j p=rowWr A P I j)∧(p≠H j→V j p=V j p):=by
    intro j p hj hp
    refine ⟨?_,fun _=>rfl⟩
    intro he;subst p
    unfold rowWr
    rw [show staticAction I 0=0 from h0,show staticAction I 1=2 from h1]
    rcases finiteTape A P j hj with rfl|rfl
    · simpa using hv0
    · simpa [nOneNe A P] using hv1
  have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact le_refl A C _
  have hb:=staticEmitStep3467 A P ρ q b n T i e W F (A.succ n) (A.succ n) out 27 3 0 2 H H V V
    ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht (by decide) (by decide) (by decide) (by decide)
    hf.1 hip (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)) hv0 hv1
    (by rw [h2];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hHead hNew true h5 hout hf.2
  have hdest:staticDestV A P q I=num M 13:=by unfold staticDestV;rw [show staticTag I=13 from hd,if_pos (by decide:13<68)]
  change SFrame A P q b n T (sc M i) (staticDestV A P q I) (A.succ n) W H V∧_ at hb
  rw [hdest,scEq3005 A P i,scEq3005 A P out] at hb
  exact ⟨⟨hb.1,hb.2.2.1⟩,hb.2.1,hb.2.2.2.1.mpr rfl,hb.2.2.2.2⟩

#print axioms flipBackRow3467
#print axioms flipBackEmit3467
end ATG.PAResearch.Z3467
