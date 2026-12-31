import CopyCells3425
namespace ATG.PAResearch.A3425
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
local notation "Q" => expanded_half A C



def CopyTable(a d wr im mv:Nat):Prop:=
 staticTag (scanN 11 a 0 0)=d∧staticAction (scanN 11 a 0 0) 0=0∧
 staticAction (scanN 11 a 0 0) 1=wr∧staticAction (scanN 11 a 0 0) 2=im∧
 staticAction (scanN 11 a 0 0) 3=1∧staticAction (scanN 11 a 0 0) 4=mv∧staticAction (scanN 11 a 0 0) 5=0
theorem copyTable(a:Nat)(ha:1≤a)(ha':a≤2):CopyTable a 11 (a-1) 2 2:=by interval_cases a <;> unfold CopyTable <;> decide
theorem sealTable:CopyTable 3 12 2 1 0:=by unfold CopyTable;decide

include P in
theorem copyPhysical(ρ:A.Env)(q b n T i e W F ip ip' mx k k' sealed h':A.α)
 (a d wr im mv:Nat)(ctx:WidthCtx A P ρ q b n T e W F)
 (ht:ltP A i T)(hip:leP A ip (sc M n))(ha:a<4)(hd:d<68)
 (tab:CopyTable a d wr im mv)
 (hsym:inputSymbolI M n ip (num M a) F)
 (him:inputMoveI M ip ip' (num M im) (sc M n))
 (hm:moveI M (A.add (queryBase3431 A mx) k) h' (num M mv))
 (hUpd:∀j p,j≠A.zero→
 (p=A.add (queryBase3431 A mx) k→QV A P mx k' sealed F j p=num M wr)∧
 (p≠A.add (queryBase3431 A mx) k→QV A P mx k' sealed F j p=QV A P mx k A.zero F j p))
 (hf:QFrame A P q b n T i (num M 11) ip (A.add (queryBase3431 A mx) k) mx k A.zero F W):
 QFrame A P q b n T (sc M i) (num M d) ip' h' mx k' sealed F W:=by
 obtain ⟨hD,h0,h1,h2,h3,h4,h5⟩:=tab
 let h:=A.add (queryBase3431 A mx) k
 let heads:=scanH A h
 let headsNext:=scanH A h'
 have hHead:∀j,ltP A j (num M 2)→moveI M (heads j) (headsNext j) (rowMv A P (scanN 11 a 0 0) j):=by
   intro j hj
   unfold heads headsNext scanH rowMv
   rw [h3,h4]
   by_cases he:j=A.zero
   · simp [he];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
   · simp [he];exact hm
 have hNew:∀j p,ltP A j (num M 2)→leP A p T→
   (p=heads j→QV A P mx k' sealed F j p=rowWr A P (scanN 11 a 0 0) j)∧
   (p≠heads j→QV A P mx k' sealed F j p=QV A P mx k A.zero F j p):=by
   intro j p hj hp
   unfold heads scanH rowWr
   rw [h0,h1]
   by_cases hz:j=A.zero
   · simp [QV,hz,show num M 0=A.zero by rfl]
   · simp only [if_neg hz];exact hUpd j p hz
 have hw:QV A P mx k A.zero F (num M 0) (heads (num M 0))=num M 0:=by simp [QV,show num M 0=A.zero by rfl]
 have hv:QV A P mx k A.zero F (num M 1) (heads (num M 1))=num M 0:=by unfold heads;rw [scanHOne A P];exact queryHeadBlank A P mx k F
 have hh:=staticSilentStep A P ρ q b n T i e W F ip ip' A.zero 11 a 0 0 heads headsNext (QV A P mx k A.zero F) (QV A P mx k' sealed F)
   ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht (by decide) ha (by decide) (by decide) hf.1 hip hsym hw hv
   (by rw [h2];exact him) hHead hNew h5 (zero_le A C _) hf.2
 unfold staticDestV at hh
 rw [hD,if_pos hd] at hh
 exact hh

include P in
theorem copyOne(ρ:A.Env)(q b n T i e W F mx k:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hk:ltP A k n)
 (hf:QFrame A P q b n T i (num M 11) (A.succ k) (A.add (queryBase3431 A mx) k) mx k A.zero F W):
 QFrame A P q b n T (sc M i) (num M 11) (A.succ (A.succ k)) (A.add (queryBase3431 A mx) (A.succ k)) mx (A.succ k) A.zero F W:=by
 have hip:ltP A (A.succ k) (sc M n):=by rw [scEq3005 A P]; exact (lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr hk)
 have hmove:inputMoveI M (A.succ k) (A.succ (A.succ k)) (num M 2) (sc M n):=
   Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr hip,(scEq3005 A P _).symm⟩⟩)
 have hm:moveI M (A.add (queryBase3431 A mx) k) (A.add (queryBase3431 A mx) (A.succ k)) (num M 2):=
   Or.inr (Or.inr ⟨rfl,by rw [(C).addS,scEq3005 A P]⟩)
 by_cases hbit:(M).bit k F
 · apply copyPhysical A P ρ q b n T i e W F _ _ mx k (A.succ k) A.zero _ 2 11 1 2 2 ctx ht (lt_le A _ _ hip) (by decide) (by decide) (copyTable 2 (by decide) (by decide)) _ hmove hm _ hf
   · exact Or.inr (Or.inr ⟨k,lt_le A _ _ hk,(strictPA3085 A P _ _).mpr hk,(scEq3005 A P _).symm,Or.inr ⟨hbit,rfl⟩⟩)
   · intro j p hj;simpa [hbit] using copyUpdate A P mx k F j p hj
 · apply copyPhysical A P ρ q b n T i e W F _ _ mx k (A.succ k) A.zero _ 1 11 0 2 2 ctx ht (lt_le A _ _ hip) (by decide) (by decide) (copyTable 1 (by decide) (by decide)) _ hmove hm _ hf
   · exact Or.inr (Or.inr ⟨k,lt_le A _ _ hk,(strictPA3085 A P _ _).mpr hk,(scEq3005 A P _).symm,Or.inl ⟨hbit,zero_add A C _⟩⟩)
   · intro j p hj;simpa [hbit] using copyUpdate A P mx k F j p hj

include P in
theorem copySeal(ρ:A.Env)(q b n T i e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hf:QFrame A P q b n T i (num M 11) (A.succ n) (A.add (queryBase3431 A mx) n) mx n A.zero F W):
 QFrame A P q b n T (sc M i) (num M 12) (A.succ n) (A.add (A.succ mx) n) mx n (oneA A) F W:=by
 have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact le_refl A C _
 apply copyPhysical A P ρ q b n T i e W F _ _ mx n n (oneA A) _ 3 12 2 1 0 ctx ht hip (by decide) (by decide) sealTable _ _ _ _ hf
 · exact Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)
 · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 · exact Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P,queryBase3431,succ_add A C])⟩
 · intro j p hj;exact sealUpdate A P mx n F j p hj

#print axioms copyTable
#print axioms sealTable
#print axioms copyPhysical
#print axioms copyOne
#print axioms copySeal
end ATG.PAResearch.A3425
