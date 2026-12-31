import WipeBackCompose3626
import InputBack3626
namespace ATG.PAResearch.L3634
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.PAResearch.L3346 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
open Arithmetic (feval teval)

open ATG.PAResearch.L3618 ATG.PAResearch.L3626 ATG.PAResearch.L3554
include P in
theorem findMeasureCoverage3634(raw:List Bool)(q b:Nat)(hq:11<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width n)(hn:leP A (sc M n) T)
 (hBase:FindMeasure3618 A P (N q) (N b) n T start W width ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 1 9 1 0 1):
 ∀t,leP A start t→ltP A t (sc M (A.add start width))→StateIn3514 A P (N q) (N b) n T t W [9]:=by
 intro t hs hf
 obtain ⟨k,hk⟩:=hs
 have hK:leP A k width:=by
   rw [scEq3005 A P] at hf
   have h:= (lt_succ_le A C _ _).mp hf
   rw [←hk] at h
   exact add_le_cancel_left A C _ _ _ h
 obtain ⟨r,hr,hF⟩:=findMeasureAt3618 A P raw q b hq n T start W F x width ip hTrace hEnd hip hSize hn hBase hTable k hK
 exact ⟨9,by simp,hk ▸ hF.1⟩

include P in
theorem findMeasureQuiet3634(raw:List Bool)(q b j:Nat)(hq:11<q)(hj:j<5)
 (n T start W F x width ip h:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width n)(hn:leP A (sc M n) T)
 (hBase:FindMeasure3618 A P (N q) (N b) n T start W width ip)
 (hTable:∀a:Nat,a≤3→StdMeasureRow3618 raw q b 9 a 1 9 1 0 1)
 (ho:leP A h T)(hHead:(M).bit (headAtI M (N q) (N b) n T start (N j) h) W)
 (hQuiet:StdQuietTape3538 raw q b 9 j true):
 QuietFrame3538 A P (N q) (N b) n T start (sc M (A.add start width)) W h j true:=by
 have hB:leP A (sc M (A.add start width)) T:=by
   rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hEnd
 have hL:leP A start (sc M (A.add start width)):=le_trans A C _ _ _ (add_ge_left A _ _) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 exact quietByCoverage3578 A P raw q b j hj [9] n T start _ W F h hTrace hB hL ho
   (findMeasureCoverage3634 A P raw q b hq n T start W F x width ip hTrace hEnd hip hSize hn hBase hTable)
   (fun s hs=>by simp at hs;subst s;omega)
   (fun s hs=>by simp at hs;subst s;exact hQuiet) hHead

include P in
theorem inputBackCoverage3634(raw:List Bool)(q b:Nat)(hq:21<q)
 (n T start W F x width ip:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width (sc M n))(hn:leP A (sc M n) T)
 (hBase:InputBack3626 A P (N q) (N b) n T start W width)
 (hTable:∀a:Nat,0<a→a≤3→StdVerifyRow3410 raw q b 19 a 0 19 0 1 0):
 ∀t,leP A start t→ltP A t (sc M (A.add start width))→StateIn3514 A P (N q) (N b) n T t W [19]:=by
 intro t hs hf
 obtain ⟨k,hk⟩:=hs
 have hK:leP A k width:=by
   rw [scEq3005 A P] at hf
   have h:= (lt_succ_le A C _ _).mp hf
   rw [←hk] at h
   exact add_le_cancel_left A C _ _ _ h
 obtain ⟨r,hr,hF⟩:=inputBackAt3626 A P raw q b hq n T start W F x width ip hTrace hEnd hip hSize hn hBase hTable k hK
 exact ⟨19,by simp,hk ▸ hF.1⟩

include P in
theorem inputBackQuiet3634(raw:List Bool)(q b j:Nat)(hq:21<q)(hj:j<5)
 (n T start W F x width ip h:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (A.add start width) T)(hip:leP A ip (sc M n))(hSize:leP A width (sc M n))(hn:leP A (sc M n) T)
 (hBase:InputBack3626 A P (N q) (N b) n T start W width)
 (hTable:∀a:Nat,0<a→a≤3→StdVerifyRow3410 raw q b 19 a 0 19 0 1 0)
 (ho:leP A h T)(hHead:(M).bit (headAtI M (N q) (N b) n T start (N j) h) W)
 (hQuiet:StdQuietTape3538 raw q b 19 j true):
 QuietFrame3538 A P (N q) (N b) n T start (sc M (A.add start width)) W h j true:=by
 have hB:leP A (sc M (A.add start width)) T:=by
   rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hEnd
 have hL:leP A start (sc M (A.add start width)):=le_trans A C _ _ _ (add_ge_left A _ _) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 exact quietByCoverage3578 A P raw q b j hj [19] n T start _ W F h hTrace hB hL ho
   (inputBackCoverage3634 A P raw q b hq n T start W F x width ip hTrace hEnd hip hSize hn hBase hTable)
   (fun s hs=>by simp at hs;subst s;omega)
   (fun s hs=>by simp at hs;subst s;exact hQuiet) hHead
#print axioms findMeasureCoverage3634
#print axioms findMeasureQuiet3634
#print axioms inputBackCoverage3634
#print axioms inputBackQuiet3634

include P in
theorem quietCellsTrans3634(q b n T i r z W j:A.α)
 (h1:QuietCells3538 A P q b n T i r W j)(h2:QuietCells3538 A P q b n T r z W j):
 QuietCells3538 A P q b n T i z W j:=by
 intro p hp
 exact ⟨(h1 p hp).1.trans (h2 p hp).1,(h1 p hp).2.trans (h2 p hp).2⟩

include P in
theorem quietBlank3634(q b n T i r W j:A.α)
 (h:QuietCells3538 A P q b n T i r W j)
 (hB:∀p,leP A p T→pairAtI M W (cellAtI M q b n T i j p) (N 0)):
 ∀p,leP A p T→pairAtI M W (cellAtI M q b n T r j p) (N 0):=
 fun p hp=>quietPair3538 A P _ _ _ _ _ _ _ _ _ _ h hp (hB p hp)
#print axioms quietCellsTrans3634
#print axioms quietBlank3634
end ATG.PAResearch.L3634

namespace ATG.PAResearch.L3634
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
open ATG.PAResearch.L3410 ATG.PAResearch.L3418 ATG.PAResearch.L3434 ATG.PAResearch.L3426 ATG.PAResearch.L3506
local notation "J" => num M 3
local notation "K" => num M 3


-- Literal unchanged-pair rule on any genuine live row, no finite
-- table-specific action assumption. Only physical old head is written.
include P in
theorem measureTailRow3634(raw:List Bool)(q b:Nat)
 (n T i W F state h p:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hs:ltP A state (num M q))
 (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i state) W)
 (hBound:leP A h T)(hp:leP A p T)(he:p≠h)
 (hHead:(M).bit (headAtI M (num M q) (num M b) n T i K h) W):
 ((M).bit (cellAtI M (num M q) (num M b) n T i K p) W↔
  (M).bit (cellAtI M (num M q) (num M b) n T (sc M i) K p) W)∧
 ((M).bit (sc M (cellAtI M (num M q) (num M b) n T i K p)) W↔
  (M).bit (sc M (cellAtI M (num M q) (num M b) n T (sc M i) K p)) W):=by
 let q':=num M q
 let b':=num M b
 let e:=embedWord2973 A raw
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
 obtain ⟨o,_,hstU⟩:=hShape.1
 have hsB:leP A state (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hs) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have hEq:st=state:=((hstU st hst).mp hstBit).trans ((hstU state hsB).mp hSt).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hs)
 have hj:=tapeLt3370 A P 3 (by decide)
 obtain ⟨old,hold,hOld,new,hn,hNew,wr,hwr,hWr,mv,hmv,hMv,hMove,hUpdate⟩:=hwork K (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
 obtain ⟨o,_,_,hu⟩:=(hShape.2.2 K (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 have hEq:old=h:=((hu old hold).mp hOld).trans ((hu h hBound).mp hHead).symm
 subst old
 exact (hUpdate p hp).2 he

#print axioms measureTailRow3634
end ATG.PAResearch.L3634
namespace ATG.PAResearch.L3634
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

-- free [k,L,q,b,n,T,start,W,p]. Each fixed cell location
-- has a literal arithmetic invariant relative to origin.
def measureTailOld3634:PATerm:=cellT3386 (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 8)
def measureTailNew3634:PATerm:=cellT3386 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)
def measureTailCore3634:DFormula:=dand
 (iffD3402 (bitD (.var 7) measureTailOld3634) (bitD (.var 7) measureTailNew3634))
 (iffD3402 (bitD (.var 7) (.add measureTailOld3634 (nTerm3101 1)))
   (bitD (.var 7) (.add measureTailNew3634 (nTerm3101 1))))
def measureTailD3634:DFormula:=.imp (dle (.var 0) (.var 1)) measureTailCore3634
def measureTailEnv3634(A:Arithmetic.{0})(L q b n T start W p:A.α):A.Env:=
 fun j=>if j=0 then L else if j=1 then q else if j=2 then b else if j=3 then n else
 if j=4 then T else if j=5 then start else if j=6 then W else p
def MeasureTailEq3634(q b n T start row W p:A.α):Prop:=
 ((M).bit (cellAtI M q b n T start J p) W↔(M).bit (cellAtI M q b n T row J p) W)∧
 ((M).bit (sc M (cellAtI M q b n T start J p)) W↔(M).bit (sc M (cellAtI M q b n T row J p)) W)
theorem measureTailExact3634(k L q b n T start W p:A.α):
 feval E (Arithmetic.push k (measureTailEnv3634 A L q b n T start W p)) measureTailD3634↔
 (leP A k L→MeasureTailEq3634 A P q b n T start (A.add start k) W p):=by
 unfold measureTailD3634
 change (feval E _ (dle _ _)→feval E _ measureTailCore3634)↔_
 rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
 unfold measureTailCore3634 MeasureTailEq3634
 rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
 simp only [bitD_internal E H Q,measureTailOld3634,measureTailNew3634,cellTExact3386 A P,Arithmetic.teval,nTermEval3101 A P,sc]
 rw [show num M 1=(M).one from zero_add A C _];rfl
#print axioms measureTailExact3634
end ATG.PAResearch.L3634
namespace ATG.PAResearch.L3634
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386 ATG.PAResearch.L3394 ATG.PAResearch.L3506 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3245
open ATG.PAResearch.L3362
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

-- The physical candidate work head stays on or below a represented
-- boundary; the entire strict tail beyond it stays unchanged.
def MeasureHeadBound3634(q b n T row W bound:A.α):Prop:=
 ∃state h,ltP A state q∧(M).bit (stateAtI M q b n T row state) W∧
   leP A h T∧leP A h bound∧(M).bit (headAtI M q b n T row J h) W
include P in
theorem measureTailSegment3634(raw:List Bool)(q b:Nat)
 (n T start L W F bound p:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hp:leP A p T)(hP:ltP A bound p)
 (hHead:∀k,ltP A k L→MeasureHeadBound3634 A P (num M q) (num M b) n T (A.add start k) W bound):
 MeasureTailEq3634 A P (num M q) (num M b) n T start (A.add start L) W p:=by
 let ρ:=measureTailEnv3634 A L (num M q) (num M b) n T start W p
 have hb:feval E (Arithmetic.push A.zero ρ) measureTailD3634:=
  (measureTailExact3634 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0];exact ⟨Iff.rfl,Iff.rfl⟩)
 have hs(k:A.α)(hPrev:feval E (Arithmetic.push k ρ) measureTailD3634):
     feval E (Arithmetic.push (A.succ k) ρ) measureTailD3634:=by
   apply (measureTailExact3634 A P _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨hOld,hEq⟩:=(measureTailExact3634 A P _ _ _ _ _ _ _ _ _).mp hPrev (lt_le A _ _ hlt)
   obtain ⟨s,h,hs,hSt,ho,hB,hH⟩:=hHead k hlt
   have hne:p≠h:=by
     intro he;subst p
     exact lt_irrefl A C h (le_lt_trans A C _ _ _ hB hP)
   have hKeep:=measureTailRow3634 A P raw q b n T (A.add start k) W F s h p hTrace hi hs hSt ho hp hne hH
   rw [shiftedSucc2989 A P start k] at hKeep
   exact ⟨hOld.trans hKeep.1,hEq.trans hKeep.2⟩
 exact (measureTailExact3634 A P _ _ _ _ _ _ _ _ _).mp
    (expanded_induction A C measureTailD3634 ρ hb hs L) (le_refl A C _)


#print axioms measureTailSegment3634
end ATG.PAResearch.L3634
