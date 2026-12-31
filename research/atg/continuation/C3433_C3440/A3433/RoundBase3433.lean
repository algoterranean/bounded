import CopyCells3425
import QueryRead3431
namespace ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C





def StillFrame(q b n T i s W:A.α)(heads:A.α→A.α)(cells:A.α→A.α→A.α):Prop:=
 SFrame A P q b n T i s (A.succ n) W heads cells∧(M).bit (sOutLen M q b n T i A.zero) W

def StillTable(s w v d wr0 wr1 mv0 mv1:Nat):Prop:=
 staticTag (scanN s 3 w v)=d∧staticAction (scanN s 3 w v) 0=wr0∧staticAction (scanN s 3 w v) 1=wr1∧
 staticAction (scanN s 3 w v) 2=1∧staticAction (scanN s 3 w v) 3=mv0∧staticAction (scanN s 3 w v) 4=mv1∧staticAction (scanN s 3 w v) 5=0

theorem roundTable:StillTable 13 0 2 14 2 2 2 0:=by unfold StillTable;decide
theorem metaTable(v:Nat)(hv:v<3):StillTable 14 0 v (if v=2 then 15 else 14) 0 v 1 (if v=2 then 2 else 0):=by
 interval_cases v <;> unfold StillTable <;> decide
theorem countFirstTable:StillTable 15 0 1 16 1 0 2 2:=by unfold StillTable;decide
theorem countEndTable:StillTable 15 0 2 68 0 2 1 1:=by unfold StillTable;decide

include P in
theorem stillPhysical(ρ:A.Env)(q b n T i e W F:A.α)(s w v d wr0 wr1 mv0 mv1:Nat)
 (heads headsNext:A.α→A.α)(cells cellsNext:A.α→A.α→A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hs:s<67)(hw:w<3)(hv:v<3)
 (tab:StillTable s w v d wr0 wr1 mv0 mv1)
 (hRead0:cells A.zero (heads A.zero)=num M w)
 (hRead1:cells (num M 1) (heads (num M 1))=num M v)
 (hM0:moveI M (heads A.zero) (headsNext A.zero) (num M mv0))
 (hM1:moveI M (heads (num M 1)) (headsNext (num M 1)) (num M mv1))
 (hUpd0:∀p,leP A p T→(p=heads A.zero→cellsNext A.zero p=num M wr0)∧(p≠heads A.zero→cellsNext A.zero p=cells A.zero p))
 (hUpd1:∀p,leP A p T→(p=heads (num M 1)→cellsNext (num M 1) p=num M wr1)∧(p≠heads (num M 1)→cellsNext (num M 1) p=cells (num M 1) p))
 (hf:StillFrame A P q b n T i (num M s) W heads cells):
 StillFrame A P q b n T (sc M i) (staticDestV A P q (scanN s 3 w v)) W headsNext cellsNext:=by
 obtain ⟨hd,h0,h1,h2,h3,h4,h5⟩:=tab
 have hHead:∀j,ltP A j (num M 2)→moveI M (heads j) (headsNext j) (rowMv A P (scanN s 3 w v) j):=by
   intro j hj
   unfold rowMv;rw [h3,h4]
   rcases finiteTape A P j hj with rfl|rfl
   · simpa using hM0
   · simpa [nOneNe A P] using hM1
 have hNew:∀j p,ltP A j (num M 2)→leP A p T→
   (p=heads j→cellsNext j p=rowWr A P (scanN s 3 w v) j)∧(p≠heads j→cellsNext j p=cells j p):=by
   intro j p hj hp;unfold rowWr;rw [h0,h1]
   rcases finiteTape A P j hj with rfl|rfl
   · simpa using hUpd0 p hp
   · simpa [nOneNe A P] using hUpd1 p hp
 have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact le_refl A C _
 exact staticSilentStep A P ρ q b n T i e W F (A.succ n) (A.succ n) A.zero s 3 w v heads headsNext cells cellsNext
   ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht hs (by decide) hw hv hf.1 hip
   (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)) hRead0 hRead1
   (by rw [h2];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hHead hNew h5 (zero_le A C _) hf.2

#print axioms roundTable
#print axioms metaTable
#print axioms countFirstTable
#print axioms countEndTable
#print axioms stillPhysical
end ATG.PAResearch.A3433
