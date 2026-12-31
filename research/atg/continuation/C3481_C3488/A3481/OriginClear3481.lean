import QueryReturn3481
namespace ATG.PAResearch.A3481
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Final cleanup-left frame: the complete scratch grid is gone except
-- its literal origin marker2, which is read and erased in this row.
noncomputable def OriginV3481(mx K U r a B j p:A.α):A.α:=
 if j=A.zero then if p=A.zero then num M 2 else A.zero
 else ClearV A P mx K U r a B j p
def OriginFrame3481(q b n T row s h mx K U r a B out W:A.α):Prop:=
 SFrame A P q b n T row s (A.succ n) W (CountH A A.zero h) (OriginV3481 A P mx K U r a B)∧
 (M).bit (sOutLen M q b n T row out) W
noncomputable def originState3481(q0:A.α)(side sg:Nat):A.α:=
 A.add (num M 67) (cleanLeftOrdinal3436 A P q0 side sg)

include P in
theorem originOrdinalBound3481(q0:A.α)(side:Fin 3)(sg:Nat)(hsg:sg<2):
 ltP A (cleanLeftOrdinal3436 A P q0 side.val sg) (coreCnt A P q0):=by
 apply shapeAddressBound A P q0 _ (.clean 1 side ⟨sg,hsg⟩)
 refine ⟨trivial,?_⟩
 change affineI3356 A P (1018433,64+2*side.val+sg) q0=
  A.add (affineI3356 A P (predictedOff3372 84) q0) (num M (2*side.val+sg))
 rw [show predictedOff3372 84=(1018433,64) by decide]
 have he:64+2*side.val+sg=64+(2*side.val+sg):=by omega
 rw [he]
 exact affineConst3380 A P q0 (1018433,64) (2*side.val+sg)

-- Exact physical erase of scratch origin at actual clear-left state
-- when the virtual input is already on the left delimiter.
include P in
theorem originLeftReturn3481(q0 b0 E0 R0 n T i e W F mx K U r a B out:A.α)(sg:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(hsg:sg<2)(ht:ltP A i T)(ho:leP A out T)(hr:leP A r mx)
 (hf:OriginFrame3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
  (originState3481 A P q0 0 sg) (A.succ mx) mx K U r a B out W):
 Returned3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.succ i) mx K U r a B out W sg:=by
 let x:=cleanLeftOrdinal3436 A P q0 0 sg
 let c:=returnCore3436 A P q0 sg 0
 let o:=returnWrapped3436 A P sg 0
 let H:=CountH A A.zero (A.succ mx)
 let V:=OriginV3481 A P mx K U r a B
 let V':=ClearV A P mx K U r a B
 have hV:=clearQueryMarker3455 A P mx K U r a B hr
 have hc:=cleanLeftReturnRow3436 A P (wrapParams A P q0 b0 E0 R0) sg hsg
 obtain ⟨hco,hroute⟩:=returnRoute3436 A P q0 sg 0 hsg
 have hm:∀j,ltP A j (num M 2)→moveI M (H j) (H j) (dynMv A o j):=by
   intro j hj
   have he:dynMv A o j=num M 1:=by unfold dynMv;split <;> rfl
   rw [he];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hn:∀j p,ltP A j (num M 2)→leP A p T→(p=H j→V' j p=dynWr A o j)∧(p≠H j→V' j p=V j p):=by
   intro j p hj hp
   rcases finiteTape A P j hj with rfl|rfl
   · by_cases hp0:p=A.zero <;> simp [H,CountH,V,V',OriginV3481,ClearV,dynWr,o,returnWrapped3436,hp0,show num M 0=A.zero from rfl]
   · constructor
     · intro he;subst p
       simpa [H,CountH,V',dynWr,o,returnWrapped3436,nOneNe A P] using hV
     · intro _;simp [V,V',OriginV3481,nOneNe A P]
 have hs:=actualCoreStep3436 A P q0 b0 E0 R0 n T i e W F (A.succ n) (A.succ n) out x (num M 3) (num M 2) (num M 2)
   o c H H V V' ctx.source ctx.bits ctx.rank ctx.body ht (originOrdinalBound3481 A P q0 0 sg hsg)
   (numeralLt A P 3 4 (by decide)) (numeralLt A P 2 3 (by decide)) (numeralLt A P 2 3 (by decide))
   hc hco hroute hf.1 (by rw [scEq3005 A P];exact le_refl A C _)
   (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩))
   (by simp [V,H,CountH,OriginV3481,show num M 0=A.zero by rfl])
   (by simpa [V,H,CountH,OriginV3481,nOneNe A P] using hV)
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hm hn ho hf.2
 unfold Returned3481
 dsimp [o,returnWrapped3436] at hs
 rw [scEq3005 A P] at hs
 by_cases he:sg=0
 · simp only [if_pos he] at hs ⊢
   rw [scEq3005 A P] at hs
   rcases hs.2.1 with ⟨hz,_⟩|⟨_,hb,hl,hv⟩
   · have hh:=numInj2981 A P (show num M 1=num M 0 from hz);omega
   · refine ⟨⟨hs.1,hl⟩,?_⟩
     intro hbit
     have hh:=numInj2981 A P (hv.mp hbit);omega
 · simp only [if_neg he] at hs ⊢
   rcases hs.2.1 with ⟨_,hl⟩|⟨hn,_⟩
   · exact ⟨hs.1,hl⟩
   · exact False.elim (hn rfl)

noncomputable def originRewRow3481(q0:A.α)(sg v:Nat):RowVals A:=
 ⟨rewindOrdinal3436 A P q0 sg,A.zero,num M v,num M 1,num M 1,A.zero,A.zero⟩
include P in
theorem originRewCore3481(ρ:A.Env)(side:Fin 3)(sg v:Nat)(hs:side.val≠0)(hsg:sg<2)(hv:v<3):
 CoreRel A P ρ (cleanLeftOrdinal3436 A P (ρ 2) side.val sg) (num M 2) (num M v)
   (originRewRow3481 A P (ρ 2) sg v):=by
 let x:=cleanLeftOrdinal3436 A P (ρ 2) side.val sg
 let c:=originRewRow3481 A P (ρ 2) sg v
 let η:=openEnv3380 A (valsEnv A c (coreTail A ρ x (num M 2) (num M v))) A.zero A.zero
 apply coreCase3444 A P ρ x 2 v c (.clean 1 side ⟨sg,hsg⟩) A.zero (by decide) hv
 · refine ⟨trivial,?_⟩
   change x=A.add (affineI3356 A P (predictedOff3372 84) (ρ 2)) (num M (2*side.val+sg))
   rw [show predictedOff3372 84=(1018433,64) by decide]
   change affineI3356 A P (1018433,64+2*side.val+sg) (ρ 2)=A.add (affineI3356 A P (1018433,64) (ρ 2)) (num M (2*side.val+sg))
   rw [show 64+2*side.val+sg=64+(2*side.val+sg) by omega]
   exact affineConst3380 A P (ρ 2) (1018433,64) (2*side.val+sg)
 · trivial
 · have hbody:bodyFor3380 A (.clean 1 side ⟨sg,hsg⟩) 2 v=outD3364 (qrewT sg) 0 v 1 0:=by simp [bodyFor3380,cleanupD3364,hs]
   rw [hbody]
   change feval E η (outD3364 (qrewT sg) 0 v 1 0)
   rw [outExact3364 A P]
   unfold qrewT;rw [affineTExact3356 A P]
   exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

include P in
theorem originRewStep3481(q0 b0 E0 R0 n T i e W F mx K U r a B out h:A.α)
 (side:Fin 3)(sg v:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(hside:side.val≠0)(hsg:sg<2)(hv:v<3)(ht:ltP A i T)(ho:leP A out T)
 (hread:ClearV A P mx K U r a B (num M 1) (A.succ h)=num M v)
 (hf:OriginFrame3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
   (originState3481 A P q0 side.val sg) (A.succ h) mx K U r a B out W):
 ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.succ i)
    (qrewState3481 A P q0 sg) (A.succ n) h mx K U r a B out W:=by
 let x:=cleanLeftOrdinal3436 A P q0 side.val sg
 let c:=originRewRow3481 A P q0 sg v
 let H:=CountH A A.zero (A.succ h)
 let H':=CountH A A.zero h
 let V:=OriginV3481 A P mx K U r a B
 let V':=ClearV A P mx K U r a B
 have hc:=originRewCore3481 A P (wrapParams A P q0 b0 E0 R0) side sg v hside hsg hv
 have hm:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (dynMv A c j):=by
   intro j hj;rcases finiteTape A P j hj with rfl|rfl
   · simp [H,H',CountH,dynMv,c,originRewRow3481]
     exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
   · simp [H,H',CountH,dynMv,c,originRewRow3481,nOneNe A P]
     exact Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩
 have hn:∀j p,ltP A j (num M 2)→leP A p T→(p=H j→V' j p=dynWr A c j)∧(p≠H j→V' j p=V j p):=by
   intro j p hj hp
   rcases finiteTape A P j hj with rfl|rfl
   · by_cases hp0:p=A.zero <;> simp [H,CountH,V,V',OriginV3481,ClearV,dynWr,c,originRewRow3481,hp0]
   · constructor
     · intro he;subst p
       simpa [H,CountH,V',dynWr,c,originRewRow3481,nOneNe A P] using hread
     · intro _;simp [V,V',OriginV3481,nOneNe A P]
 have hs:=silentCoreStep3452 A P q0 b0 E0 R0 n T i e W F (A.succ n) out x (num M 3) (num M 2) (num M v) c H H' V V'
   ctx ht (originOrdinalBound3481 A P q0 side sg hsg) (rewOrdinalBound3444 A P q0 sg hsg)
   (numeralLt A P 3 4 (by decide)) (numeralLt A P 2 3 (by decide)) (numeralLt A P v 3 hv)
   hc rfl rfl hf.1 (by rw [scEq3005 A P];exact le_refl A C _)
   (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩))
   (by simp [V,H,CountH,OriginV3481,show num M 0=A.zero by rfl])
   (by simpa [V,H,CountH,OriginV3481,nOneNe A P] using hread) hm hn ho hf.2
 dsimp at hs
 rw [scEq3005 A P] at hs
 exact ⟨hs.1,hs.2.1⟩

#print axioms originOrdinalBound3481
#print axioms originLeftReturn3481
#print axioms originRewCore3481
#print axioms originRewStep3481
end ATG.PAResearch.A3481
