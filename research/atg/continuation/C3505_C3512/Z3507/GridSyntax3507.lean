import FrameSyntax3409
import GridRead3452
import FrozenBridge3468
namespace ATG.PAResearch.Z3507
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3452
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.D3460 ATG.PAResearch.D3468
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Literal addresses for the original five-work source decision trace,
-- not the two-work wrapper trace. Both physical formats remain intact.
def sourceHeadBaseT3507(q n:PATerm):PATerm:=.add (.add q (coeffT3356 2)) (.add n (coeffT3356 2))
def sourceCellBaseT3507(q n T:PATerm):PATerm:=.add (sourceHeadBaseT3507 q n) (.mul (coeffT3356 5) (.succ T))
def sourceRowT3507(q b n T i:PATerm):PATerm:=
 .add (.mul (.add q (coeffT3356 2)) b) (.mul i (.add (.add (sourceCellBaseT3507 q n T) (.mul (coeffT3356 10) (.succ T))) .zero))
def sourceStateT3507(q b n T i s:PATerm):PATerm:=.add (sourceRowT3507 q b n T i) s
def sourceInputT3507(q b n T i h:PATerm):PATerm:=.add (sourceRowT3507 q b n T i) (.add (.add q (coeffT3356 2)) h)
def sourceHeadT3507(q b n T i j h:PATerm):PATerm:=
 .add (sourceRowT3507 q b n T i) (.add (sourceHeadBaseT3507 q n) (.add (.mul j (.succ T)) h))
def sourceCellT3507(q b n T i j p:PATerm):PATerm:=
 .add (sourceRowT3507 q b n T i) (.add (sourceCellBaseT3507 q n T) (.mul (coeffT3356 2) (.add (.mul j (.succ T)) p)))

include P in
theorem sourceStateExact3507(ρ:A.Env)(q b n T i s:PATerm):
 teval E ρ (sourceStateT3507 q b n T i s)=stateAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ s):=by
 simp only [sourceStateT3507,sourceRowT3507,sourceCellBaseT3507,sourceHeadBaseT3507,Arithmetic.teval,coeffTExact3356 A P,stateAtI,rowBaseI,rowSizeI,scEq3005 A P]
 rfl
include P in
theorem sourceInputExact3507(ρ:A.Env)(q b n T i h:PATerm):
 teval E ρ (sourceInputT3507 q b n T i h)=inputAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ h):=by
 simp only [sourceInputT3507,sourceRowT3507,sourceCellBaseT3507,sourceHeadBaseT3507,Arithmetic.teval,coeffTExact3356 A P,inputAtI,rowBaseI,rowSizeI,scEq3005 A P]
 rfl
include P in
theorem sourceHeadExact3507(ρ:A.Env)(q b n T i j h:PATerm):
 teval E ρ (sourceHeadT3507 q b n T i j h)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ j) (teval E ρ h):=by
 simp only [sourceHeadT3507,sourceRowT3507,sourceCellBaseT3507,sourceHeadBaseT3507,Arithmetic.teval,coeffTExact3356 A P,headAtI,rowBaseI,rowSizeI,scEq3005 A P]
 rfl
include P in
theorem sourceCellExact3507(ρ:A.Env)(q b n T i j p:PATerm):
 teval E ρ (sourceCellT3507 q b n T i j p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ j) (teval E ρ p):=by
 simp only [sourceCellT3507,sourceRowT3507,sourceCellBaseT3507,sourceHeadBaseT3507,Arithmetic.teval,coeffTExact3356 A P,cellAtI,rowBaseI,rowSizeI,scEq3005 A P]
 rfl

def gridPosT3507(c:PATerm)(j p:Nat):PATerm:=.add (.succ (.mul (coeffT3356 15) c)) (coeffT3356 (3*j+p))
def gridEndT3507(c:PATerm):PATerm:=.succ (.mul (coeffT3356 15) c)
include P in
theorem gridPosExact3507(ρ:A.Env)(c:PATerm)(j p:Nat):
 teval E ρ (gridPosT3507 c j p)=gridPos3452 A P (teval E ρ c) j p:=by
 unfold gridPosT3507 gridPos3452;simp only [Arithmetic.teval,coeffTExact3356 A P];rfl
include P in
theorem gridEndExact3507(ρ:A.Env)(c:PATerm):
 teval E ρ (gridEndT3507 c)=gridEnd3452 A P (teval E ρ c):=by
 unfold gridEndT3507 gridEnd3452;simp only [Arithmetic.teval,coeffTExact3356 A P];rfl

-- Physical trit exactly represents the specified source bit. No arbitrary
-- decoded function is quantified in the literal formula.
def linkBitD3507(W Z dst src:PATerm):DFormula:=
 dand (.imp (bitD Z src) (pairD3356 W dst (coeffT3356 1)))
      (.imp (.neg (bitD Z src)) (pairD3356 W dst .zero))
include P in
theorem linkBitExact3507(ρ:A.Env)(W Z dst src:PATerm):
 feval E ρ (linkBitD3507 W Z dst src)↔pairAtI M (teval E ρ W) (teval E ρ dst)
   (bitTrit3452 A P ((M).bit (teval E ρ src) (teval E ρ Z))):=by
 unfold linkBitD3507 bitTrit3452
 simp only [Arithmetic.dand_eval,Arithmetic.feval,bitD_internal E H Q,pairDExact3356 A P,coeffTExact3356 A P,Arithmetic.teval]
 change (((M).bit (teval E ρ src) (teval E ρ Z)→pairAtI M (teval E ρ W) (teval E ρ dst) (num M 1))∧
   (¬(M).bit (teval E ρ src) (teval E ρ Z)→pairAtI M (teval E ρ W) (teval E ρ dst) A.zero))↔_
 by_cases hb:(M).bit (teval E ρ src) (teval E ρ Z)
 · simp [hb]
 · simp [hb]

-- Track/part fields quantified externally only over five fixed tracks.
-- Free [c,q,b,n,T,i,Z,Qw,Bw,Nw,Tw,row,W,cols].
def trackD3507(j:Nat):DFormula:=
 let dst:=fun p:Nat=>cellT (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) .zero (gridPosT3507 (.var 0) j p)
 let sCell:=sourceCellT3507 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 j) (.var 0)
 let sHead:=sourceHeadT3507 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 j) (.var 0)
 dand (linkBitD3507 (.var 12) (.var 6) (dst 0) sCell)
 (dand (linkBitD3507 (.var 12) (.var 6) (dst 1) (.succ sCell))
       (linkBitD3507 (.var 12) (.var 6) (dst 2) sHead))
def tracksD3507:DFormula:=
 dand (trackD3507 0) (dand (trackD3507 1) (dand (trackD3507 2) (dand (trackD3507 3) (trackD3507 4))))
def TrackPacked3507(q b n T i Z Qw Bw Nw Tw row W c:A.α)(j:Nat):Prop:=
 let dst:=fun p:Nat=>sCellAt M Qw Bw Nw Tw row A.zero (gridPos3452 A P c j p)
 pairAtI M W (dst 0) (bitTrit3452 A P ((M).bit (cellAtI M q b n T i (num M j) c) Z))∧
 pairAtI M W (dst 1) (bitTrit3452 A P ((M).bit (sc M (cellAtI M q b n T i (num M j) c)) Z))∧
 pairAtI M W (dst 2) (bitTrit3452 A P ((M).bit (headAtI M q b n T i (num M j) c) Z))
include P in
theorem trackExact3507(ρ:A.Env)(j:Nat):
 feval E ρ (trackD3507 j)↔TrackPacked3507 A P (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 0) j:=by
 unfold trackD3507 TrackPacked3507
 simp only [Arithmetic.dand_eval,linkBitExact3507 A P,cellTExact A P,sourceCellExact3507 A P,sourceHeadExact3507 A P,
   gridPosExact3507 A P,Arithmetic.teval,coeffTExact3356 A P,scEq3005 A P]
 rfl
include P in
theorem tracksExact3507(ρ:A.Env):
 feval E ρ tracksD3507↔∀j:Nat,j<5→TrackPacked3507 A P (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 0) j:=by
 unfold tracksD3507
 simp only [Arithmetic.dand_eval,trackExact3507 A P]
 constructor
 · rintro ⟨h0,h1,h2,h3,h4⟩ j hj
   interval_cases j <;> assumption
 · intro h;exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

-- Free [q,b,n,T,i,Z,Qw,Bw,Nw,Tw,row,W,cols].
-- All scratch cells, both delimiters, and the entire paid tail.
def gridD3507:DFormula:=
 dand (dle (gridEndT3507 (.var 12)) (.var 9))
 (dand (pairD3356 (.var 11) (cellT (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) .zero .zero) (coeffT3356 2))
 (dand (pairD3356 (.var 11) (cellT (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) .zero (gridEndT3507 (.var 12))) (coeffT3356 2))
 (dand (.all (.imp (dlt (.var 0) (.var 13)) tracksD3507))
 (.all (.imp (dand (dle (.var 0) (.var 10)) (dlt (gridEndT3507 (.var 13)) (.var 0)))
    (pairD3356 (.var 12) (cellT (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) .zero (.var 0)) .zero))))))
def GridPacked3507(q b n T i Z Qw Bw Nw Tw row W cols:A.α):Prop:=
 leP A (gridEnd3452 A P cols) Tw∧
 pairAtI M W (sCellAt M Qw Bw Nw Tw row A.zero A.zero) (num M 2)∧
 pairAtI M W (sCellAt M Qw Bw Nw Tw row A.zero (gridEnd3452 A P cols)) (num M 2)∧
 (∀c j,ltP A c cols→j<5→TrackPacked3507 A P q b n T i Z Qw Bw Nw Tw row W c j)∧
 ∀p,leP A p Tw→ltP A (gridEnd3452 A P cols) p→pairAtI M W (sCellAt M Qw Bw Nw Tw row A.zero p) A.zero

include P in
theorem gridExact3507(ρ:A.Env):
 feval E ρ gridD3507↔GridPacked3507 A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12):=by
 unfold gridD3507 GridPacked3507
 simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,pairDExact3356 A P,cellTExact A P,gridEndExact3507 A P,Arithmetic.teval,coeffTExact3356 A P]
 apply and_congr Iff.rfl;apply and_congr Iff.rfl;apply and_congr Iff.rfl
 apply and_congr
 · change (∀c,feval E (Arithmetic.push c ρ) (dlt (.var 0) (.var 13))→feval E (Arithmetic.push c ρ) tracksD3507)↔_
   simp only [Arithmetic.dlt_eval E H,tracksExact3507 A P]
   constructor
   · intro h c j hc hj;exact h c hc j hj
   · intro h c hc j hj;exact h c j hc hj
 · change (∀p,feval E (Arithmetic.push p ρ) (dand _ _)→feval E (Arithmetic.push p ρ) (pairD3356 _ _ _))↔_
   simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,pairDExact3356 A P,cellTExact A P,gridEndExact3507 A P,Arithmetic.teval]
   exact ⟨fun h p hp hl=>h p ⟨hp,hl⟩,fun h p hp=>h p hp.1 hp.2⟩

#print axioms sourceStateExact3507
#print axioms sourceInputExact3507
#print axioms sourceHeadExact3507
#print axioms sourceCellExact3507
#print axioms gridPosExact3507
#print axioms gridEndExact3507
#print axioms linkBitExact3507
#print axioms trackExact3507
#print axioms tracksExact3507
#print axioms gridExact3507
end ATG.PAResearch.Z3507
