import RewSyntax3434
import Token3442
namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346 ATG.PAResearch.L3386 ATG.PAResearch.L3402 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval beta)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- Boolean state labels are actual exterior finite machine states.
-- Flags read from a represented bit roster, not a semantic oracle.
def guard3450(v:Bool)(f:DFormula):DFormula:=if v then f else .neg f
theorem guardExact3450(ρ:A.Env)(v:Bool)(f:DFormula):
    feval E ρ (guard3450 v f)↔(v=true↔feval E ρ f):=by
  cases v <;> simp [guard3450,Arithmetic.feval]
def boolCases3450(f:Bool→DFormula):DFormula:=dor (f false) (f true)
theorem boolCasesExact3450(ρ:A.Env)(f:Bool→DFormula):
    feval E ρ (boolCases3450 f)↔∃v:Bool,feval E ρ (f v):=by
  unfold boolCases3450
  rw [Arithmetic.dor_eval]
  exact ⟨fun h=>h.elim (fun hf=>⟨false,hf⟩) (fun ht=>⟨true,ht⟩),fun ⟨v,h⟩=>by cases v;exact Or.inl h;exact Or.inr h⟩

-- Physical row/input boundary coordinates are actual modeled beta
-- values from paid schedules, separately constructed/validated.
-- [k,L,q,b,n,T,origin,W,rowA,rowB,ipA,ipB,Hf,Cf].
def boundaryEnv3450(A:Arithmetic.{0})(L q b n T origin W rowA rowB ipA ipB Hf Cf:A.α):A.Env:=
  fun j=>if j=0 then L else if j=1 then q else if j=2 then b else if j=3 then n else
    if j=4 then T else if j=5 then origin else if j=6 then W else if j=7 then rowA else if j=8 then rowB else
    if j=9 then ipA else if j=10 then ipB else if j=11 then Hf else Cf

-- After bind row and ip: [ip,row,k,L,q,b,n,T,origin,W,rowA,rowB,ipA,ipB,Hf,Cf].
-- After additional bounded p: [p,ip,row,k,L,q,b,n,T,origin,W,...]
def clauseOldT3450:PATerm:=candCellT3402 (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 0)
def clauseNewT3450:PATerm:=candCellT3402 (.var 5) (.var 6) (.var 7) (.var 8) (.var 2) (.var 0)
def clauseEqD3450:DFormula:=dand
  (iffD3402 (bitD (.var 10) clauseOldT3450) (bitD (.var 10) clauseNewT3450))
  (iffD3402 (bitD (.var 10) (.add clauseOldT3450 (nTerm3101 1))) (bitD (.var 10) (.add clauseNewT3450 (nTerm3101 1))))
def clauseTapeD3450:DFormula:=.all (.imp (dle (.var 0) (.var 8)) clauseEqD3450)
def clauseFrameD3450(state:Nat):DFormula:=dand
    (bitD (.var 9) (stateT3346 (.var 4) (.var 5) (.var 6) (.var 7) (.var 1) (nTerm3101 state)))
    (dand (bitD (.var 9) (inputT3386 (.var 4) (.var 5) (.var 6) (.var 7) (.var 1) (.var 0)))
      (dand (bitD (.var 9) (candHeadT3402 (.var 4) (.var 5) (.var 6) (.var 7) (.var 1) .zero))
        clauseTapeD3450))
def clauseFlagsD3450(inside:Bool→Bool→Nat)(hit cap:Bool):DFormula:=dand
  (guard3450 hit (bitD (.var 14) (.var 2)))
  (dand (guard3450 cap (bitD (.var 15) (.var 2))) (clauseFrameD3450 (inside hit cap)))
def clauseStateD3450(inside:Bool→Bool→Nat):DFormula:=
  boolCases3450 (fun hit=>boolCases3450 (fun cap=>clauseFlagsD3450 inside hit cap))
def clauseBoundaryD3450(inside:Bool→Bool→Nat):DFormula:=.imp (dle (.var 0) (.var 1))
  (.ex (dand (dbeta (.var 9) (.var 10) (.var 1) (.var 0))
    (.ex (dand (dbeta (.var 12) (.var 13) (.var 2) (.var 0)) (clauseStateD3450 inside)))))

def ClauseBoundary3450(inside:Bool→Bool→Nat)(k q b n T origin W rowA rowB ipA ipB Hf Cf:A.α):Prop:=
  ∃hit cap:Bool,(hit=true↔(M).bit k Hf)∧(cap=true↔(M).bit k Cf)∧
    EchoFrame3426 A P q b n T origin (beta E rowA rowB k) W (num M (inside hit cap)) (beta E ipA ipB k) A.zero

theorem clauseFrameExact3450(state:Nat)(ip row k L q b n T origin W rowA rowB ipA ipB Hf Cf:A.α):
    feval E (Arithmetic.push ip (Arithmetic.push row (Arithmetic.push k (boundaryEnv3450 A L q b n T origin W rowA rowB ipA ipB Hf Cf))))
      (clauseFrameD3450 state)↔EchoFrame3426 A P q b n T origin row W (num M state) ip A.zero:=by
  unfold clauseFrameD3450 EchoFrame3426
  rw [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,nTermEval3101 A P]
  apply and_congr Iff.rfl
  rw [Arithmetic.dand_eval,bitD_internal E H Q,inputTExact3386 A P]
  apply and_congr Iff.rfl
  rw [Arithmetic.dand_eval,bitD_internal E H Q,candHeadTExact3402 A P]
  apply and_congr Iff.rfl
  unfold clauseTapeD3450
  change (∀p,feval E (Arithmetic.push p (Arithmetic.push ip (Arithmetic.push row (Arithmetic.push k (boundaryEnv3450 A L q b n T origin W rowA rowB ipA ipB Hf Cf))))) (dle _ _)→feval E _ clauseEqD3450)↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
  unfold clauseEqD3450
  rw [Arithmetic.dand_eval,iffDExact3402 A P,iffDExact3402 A P]
  simp only [bitD_internal E H Q,clauseOldT3450,clauseNewT3450,candCellTExact3402 A P,Arithmetic.teval,nTermEval3101 A P,sc]
  rw [show num M 1=(M).one from zero_add A C _];rfl

theorem clauseStateExact3450(inside:Bool→Bool→Nat)(ip row k L q b n T origin W rowA rowB ipA ipB Hf Cf:A.α):
    feval E (Arithmetic.push ip (Arithmetic.push row (Arithmetic.push k (boundaryEnv3450 A L q b n T origin W rowA rowB ipA ipB Hf Cf))))
      (clauseStateD3450 inside)↔
      ∃hit cap:Bool,(hit=true↔(M).bit k Hf)∧(cap=true↔(M).bit k Cf)∧
        EchoFrame3426 A P q b n T origin row W (num M (inside hit cap)) ip A.zero:=by
  unfold clauseStateD3450
  rw [boolCasesExact3450 A P];apply exists_congr;intro hit
  rw [boolCasesExact3450 A P];apply exists_congr;intro cap
  unfold clauseFlagsD3450
  rw [Arithmetic.dand_eval,guardExact3450 A P,bitD_internal E H Q,
    Arithmetic.dand_eval,guardExact3450 A P,bitD_internal E H Q,clauseFrameExact3450 A P]
  rfl

theorem clauseBoundaryExact3450(inside:Bool→Bool→Nat)(k L q b n T origin W rowA rowB ipA ipB Hf Cf:A.α):
    feval E (Arithmetic.push k (boundaryEnv3450 A L q b n T origin W rowA rowB ipA ipB Hf Cf)) (clauseBoundaryD3450 inside)↔
      (leP A k L→ClauseBoundary3450 A P inside k q b n T origin W rowA rowB ipA ipB Hf Cf):=by
  unfold clauseBoundaryD3450
  change (feval E _ (dle _ _)→∃row,feval E (Arithmetic.push row (Arithmetic.push k (boundaryEnv3450 A L q b n T origin W rowA rowB ipA ipB Hf Cf))) (dand _ _))↔_
  rw [Arithmetic.dle_eval E H];apply imp_congr Iff.rfl
  unfold ClauseBoundary3450
  constructor
  · rintro ⟨row,hrow⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H] at hrow
    change row=beta E rowA rowB k ∧ (∃ip, feval E (Arithmetic.push ip (Arithmetic.push row (Arithmetic.push k (boundaryEnv3450 A L q b n T origin W rowA rowB ipA ipB Hf Cf)))) (dand _ _)) at hrow
    obtain ⟨he,ip,hip⟩:=hrow
    subst row
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H] at hip
    change ip=beta E ipA ipB k ∧ _ at hip
    obtain ⟨he',hp⟩:=hip
    subst ip
    exact (clauseStateExact3450 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hp
  · intro h
    refine ⟨beta E rowA rowB k,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
    refine ⟨rfl,beta E ipA ipB k,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
    exact ⟨rfl,(clauseStateExact3450 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr h⟩
#print axioms guardExact3450
#print axioms boolCasesExact3450
#print axioms clauseFrameExact3450
#print axioms clauseStateExact3450
#print axioms clauseBoundaryExact3450
end ATG.PAResearch.L3450
