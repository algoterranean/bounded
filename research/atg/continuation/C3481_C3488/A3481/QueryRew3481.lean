import ReturnStep3444
import CoreSilent3452
import ClearSyntax3455

namespace ATG.PAResearch.A3481
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.L2549 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
noncomputable def qrewState3481(q0:A.α)(sg:Nat):A.α:=
 A.add (num M 67) (rewindOrdinal3436 A P q0 sg)
noncomputable def qrewRow3481(q0:A.α)(sg v:Nat):RowVals A:=
 ⟨rewindOrdinal3436 A P q0 sg,A.zero,num M v,num M 1,num M 1,A.zero,A.zero⟩

-- Exact actual dynamic qrew row when scanner is on binary query data.
-- Scratch already clear. No source terminal or action guessed.
include P in
theorem qrewDataRow3481(ρ:A.Env)(sg v:Nat)(hsg:sg<2)(hv:v<2):
 CoreRel A P ρ (rewindOrdinal3436 A P (ρ 2) sg) A.zero (num M v)
  (qrewRow3481 A P (ρ 2) sg v):=by
 let x:=rewindOrdinal3436 A P (ρ 2) sg
 let c:=qrewRow3481 A P (ρ 2) sg v
 let η:=openEnv3380 A (valsEnv A c (coreTail A ρ x A.zero (num M v))) A.zero A.zero
 apply coreCase3444 A P ρ x 0 v c (.qrew ⟨sg,hsg⟩) A.zero (by decide) (by omega)
 · refine ⟨trivial,?_⟩
   change affineI3356 A P (1018433,70+sg) (ρ 2)=A.add (affineI3356 A P (1018433,70) (ρ 2)) (num M sg)
   exact affineConst3380 A P (ρ 2) (1018433,70) sg
 · trivial
 · have hbody:bodyFor3380 A (.qrew ⟨sg,hsg⟩) 0 v=outD3364 (qrewT sg) 0 v 1 0:=by interval_cases v <;> rfl
   rw [hbody]
   change feval E η (outD3364 (qrewT sg) 0 v 1 0)
   rw [outExact3364 A P]
   unfold qrewT
   rw [affineTExact3356 A P]
   exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

include P in
theorem qrewDataStep3481(q0 b0 E0 R0 n T i e W F mx K U r a B out h:A.α)
 (sg v:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(ht:ltP A i T)(hsg:sg<2)(hv:v<2)(ho:leP A out T)
 (hread:ClearV A P mx K U r a B (num M 1) (A.succ h)=num M v)
 (hf:ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i (qrewState3481 A P q0 sg) (A.succ n)
    (A.succ h) mx K U r a B out W):
 ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.succ i)
   (qrewState3481 A P q0 sg) (A.succ n) h mx K U r a B out W:=by
 let x:=rewindOrdinal3436 A P q0 sg
 let c:=qrewRow3481 A P q0 sg v
 let H:=CountH A A.zero (A.succ h)
 let H':=CountH A A.zero h
 let V:=ClearV A P mx K U r a B
 have hx:=rewOrdinalBound3444 A P q0 sg hsg
 have hc:=qrewDataRow3481 A P (wrapParams A P q0 b0 E0 R0) sg v hsg hv
 have hm:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (dynMv A c j):=by
   intro j hj;rcases finiteTape A P j hj with rfl|rfl
   · simp [H,H',CountH,dynMv,c,qrewRow3481]
     exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
   · simp [H,H',CountH,dynMv,c,qrewRow3481,nOneNe A P]
     exact Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩
 have hn:∀j p,ltP A j (num M 2)→leP A p T→(p=H j→V j p=dynWr A c j)∧(p≠H j→V j p=V j p):=by
   intro j p hj hp;refine ⟨?_,fun _=>rfl⟩
   intro he;subst p
   rcases finiteTape A P j hj with rfl|rfl
   · simp [V,H,CountH,ClearV,dynWr,c,qrewRow3481]
   · simpa [V,H,CountH,dynWr,c,qrewRow3481,nOneNe A P] using hread
 have hs:=silentCoreStep3452 A P q0 b0 E0 R0 n T i e W F (A.succ n) out x (num M 3) A.zero (num M v) c H H' V V
    ctx ht hx hx (numeralLt A P 3 4 (by decide)) (numeralLt A P 0 3 (by decide)) (numeralLt A P v 3 (by omega))
    hc rfl rfl hf.1 (by rw [scEq3005 A P];exact le_refl A C _)
    (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩))
    (by simp [V,H,CountH,ClearV,show num M 0=A.zero by rfl])
    (by simpa [V,H,CountH,nOneNe A P] using hread) hm hn ho hf.2
 dsimp at hs
 rw [scEq3005 A P] at hs
 exact ⟨hs.1,hs.2.1⟩

include P in
theorem qrewDataEither3481(q0 b0 E0 R0 n T i e W F mx K U r a B out h:A.α)
 (sg:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(ht:ltP A i T)(hsg:sg<2)(ho:leP A out T)
 (hread:ClearV A P mx K U r a B (num M 1) (A.succ h)=A.zero∨ClearV A P mx K U r a B (num M 1) (A.succ h)=num M 1)
 (hf:ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i (qrewState3481 A P q0 sg) (A.succ n)
    (A.succ h) mx K U r a B out W):
 ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.succ i)
   (qrewState3481 A P q0 sg) (A.succ n) h mx K U r a B out W:=by
 rcases hread with h0|h1
 · exact qrewDataStep3481 A P q0 b0 E0 R0 n T i e W F mx K U r a B out h sg 0 ctx ht hsg (by decide) ho h0 hf
 · exact qrewDataStep3481 A P q0 b0 E0 R0 n T i e W F mx K U r a B out h sg 1 ctx ht hsg (by decide) ho h1 hf

#print axioms qrewDataRow3481
#print axioms qrewDataStep3481
#print axioms qrewDataEither3481
end ATG.PAResearch.A3481
