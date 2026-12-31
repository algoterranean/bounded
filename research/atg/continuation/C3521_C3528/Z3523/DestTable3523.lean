import SearchCode3407
import RankInject3229
import VirtualPA3444
namespace ATG.PAResearch.Z3523
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3407 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval beta push)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- The original historical .search static code, not an assumed row oracle.
def SearchDest3523(q b e R r z:A.α):Prop:=
 leP A z (A.succ q)∧∀j,ltP A j b→
   ((M).bit (A.add (sCodeRow M q b r) j) e↔(M).bit (A.add (A.mul z b) j) R)

def searchRowT3523(q b r:PATerm):PATerm:=
 .add (.succ q) (.mul r (.add b (coeffT3356 12)))
def searchActionT3523(q b r j:PATerm):PATerm:=
 .add (searchRowT3523 q b r) (.add b (.mul (coeffT3356 2) j))

include P in
theorem searchRowExact3523(ρ:A.Env)(q b r:PATerm):
 teval E ρ (searchRowT3523 q b r)=sCodeRow M (teval E ρ q) (teval E ρ b) (teval E ρ r):=by
 unfold searchRowT3523 sCodeRow
 simp only [Arithmetic.teval,coeffTExact3356 A P,scEq3005 A P];rfl
include P in
theorem searchActionExact3523(ρ:A.Env)(q b r j:PATerm):
 teval E ρ (searchActionT3523 q b r j)=sAction M (teval E ρ q) (teval E ρ b) (teval E ρ r) (teval E ρ j):=by
 unfold searchActionT3523 sAction
 simp only [Arithmetic.teval,searchRowExact3523 A P,coeffTExact3356 A P];rfl

-- Environment [z,r,q,b,e,R]; under j the slots shift by one.
def searchDestD3523:DFormula:=
 dand (dle (.var 0) (.succ (.var 2)))
 (.all (.imp (dlt (.var 0) (.var 4))
   (dand (.imp (bitD (.var 5) (.add (searchRowT3523 (.var 3) (.var 4) (.var 2)) (.var 0)))
               (bitD (.var 6) (.add (.mul (.var 1) (.var 4)) (.var 0))))
         (.imp (bitD (.var 6) (.add (.mul (.var 1) (.var 4)) (.var 0)))
               (bitD (.var 5) (.add (searchRowT3523 (.var 3) (.var 4) (.var 2)) (.var 0)))))))

include P in
theorem searchDestExact3523(ρ:A.Env):
 feval E ρ searchDestD3523↔SearchDest3523 A P (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 1) (ρ 0):=by
 unfold searchDestD3523 SearchDest3523
 rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H]
 apply and_congr Iff.rfl
 change (∀j,feval E (Arithmetic.push j ρ) (dlt _ _)→feval E (Arithmetic.push j ρ) (dand _ _))↔_
 simp only [Arithmetic.dlt_eval E H,Arithmetic.dand_eval]
 apply forall_congr'
 intro j
 apply imp_congr Iff.rfl
 change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧(feval E _ (bitD _ _)→feval E _ (bitD _ _)))↔_
 simp only [bitD_internal E H Q,Arithmetic.teval,searchRowExact3523 A P]
 exact iff_iff_implies_and_implies.symm

def sourceEnv3523(q b e R:A.α):A.Env:=fun k=>match k with |0=>q|1=>b|2=>e|_=>R

-- Every row's uniquely decoded destination is collected into one
-- represented beta-coded internal table, including nonstandard row counts.
include P in
theorem actualDestTable3523(q b e R:A.α)
 (hs:Eval M (fun j=>if j=0 then q else b) (fun j=>if j=0 then e else R) (staticFormula .search)):
 ∃a c,∀r,ltP A r (A.mul q (num M 36))→
   SearchDest3523 A P q b e R r (beta E a c r)∧
   ∀z,SearchDest3523 A P q b e R r z→z=beta E a c r:=by
 have hRows:=searchCodeRows3407 A P q b e R hs.2
 have hRank:Eval M (fun j=>if j=0 then q else b) (fun _=>R) rankFormula:=by
   have hh:=hs.1;rw [renameSformula_eval] at hh;exact hh
 have hrank:RankLocal3229 A P q b R:=(rankExact3229 A P q b R).mp hRank
 let ρ:=sourceEnv3523 A q b e R
 have ht:∀r,ltP A r (A.mul q (num M 36))→∃z,feval A (Arithmetic.push z (Arithmetic.push r ρ)) searchDestD3523:=by
   intro r hr
   obtain ⟨z,hz,hb⟩:=hRows.1 r hr
   refine ⟨z,(feval_expanded A C _ _).mp ?_⟩
   exact (searchDestExact3523 A P _).mpr ⟨hz,hb⟩
 obtain ⟨a,c,hac⟩:=actual_PA_collect A P searchDestD3523 ρ _ ht
 refine ⟨a,c,?_⟩
 intro r hr
 have hd:SearchDest3523 A P q b e R r (beta E a c r):=(searchDestExact3523 A P _).mp ((feval_expanded A C _ _).mpr (hac r hr))
 refine ⟨hd,?_⟩
 intro z hz
 exact rankInject3229 A P R q b hrank z _ hz.1 hd.1 (fun j hj=>(hz.2 j hj).symm.trans (hd.2 j hj))

#print axioms searchRowExact3523
#print axioms searchActionExact3523
#print axioms searchDestExact3523
#print axioms actualDestTable3523
end ATG.PAResearch.Z3523
