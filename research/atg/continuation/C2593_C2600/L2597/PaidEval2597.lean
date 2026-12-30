import PaidGraph2597
namespace ATG.PAResearch.L2597
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 1200000
local notation "S" => StandardNat
local notation "PS" => StandardNat_PA
local notation "C0" => core_of_literal_PA S PS
local notation "E" => expanded S C0
local notation "H" => expanded_base S C0

theorem std_le (x y:Nat):leP S x y↔x≤y := by
  change (∃d:Nat,x+d=y)↔_
  constructor
  · rintro ⟨d,rfl⟩;omega
  · intro h;exact ⟨y-x,by omega⟩

theorem failure_any (ρ:Nat→Nat):
    feval S ρ failureD↔NumericBad S PS (ρ 1) (ρ 2) (ρ 0) := by
  rw [←feval_expanded S C0]
  unfold failureD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ failureMap=badEnv S (oneA S) (ρ 1) (ρ 2) (ρ 0):=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [he,badD_eval S PS]
  constructor
  · intro h;exact (boolRel_one S PS _ _ h).mp rfl
  · intro h;exact Or.inl ⟨h,rfl⟩

theorem paid_standard_eval (oracle:Nat→Nat→Nat→Bool)
    (spec:∀e d z,oracle e d z=true↔NumericBad S PS e d z)
    {f:DFormula} (p:Paid f) (ρ:Nat→Nat):
    evalPaid oracle p ρ=true↔feval S ρ f := by
  have hp (x:Nat) (η:Nat→Nat):push (A:=S) x η=pushE x η := by
    funext i;cases i <;> rfl
  induction p generalizing ρ with
  | eq s t =>
    change (decide (s.evalE ρ=t.evalE ρ)=true)↔teval S ρ s=teval S ρ t
    rw [standard_term_eval,standard_term_eval,decide_eq_true_eq]
  | lt s t =>
    change (decide (s.evalE ρ<t.evalE ρ)=true)↔_
    rw [decide_eq_true_eq,dlt_eval_pure S,std_lt,standard_term_eval,standard_term_eval]
  | le s t =>
    change (decide (s.evalE ρ≤t.evalE ρ)=true)↔_
    rw [decide_eq_true_eq,dle_eval_pure S,std_le,standard_term_eval,standard_term_eval]
  | bad =>
    change (oracle (ρ 1) (ρ 2) (ρ 0)=true)↔_
    rw [spec,failure_any]
  | neg p ih =>
    change ((! (evalPaid oracle p ρ))=true)↔_
    have hb:((!(evalPaid oracle p ρ))=true)↔¬(evalPaid oracle p ρ=true):=by
      cases evalPaid oracle p ρ <;> simp
    exact hb.trans (not_congr (ih ρ))
  | imp p q ih jh =>
    change ((! (evalPaid oracle p ρ)||evalPaid oracle q ρ)=true)↔_
    rw [Bool.or_eq_true]
    have hb:((!(evalPaid oracle p ρ))=true)↔¬(evalPaid oracle p ρ=true):=by
      cases evalPaid oracle p ρ <;> simp
    exact (or_congr (hb.trans (not_congr (ih ρ))) (jh ρ)).trans (by
      classical
      change (¬feval S ρ _∨feval S ρ _)↔(feval S ρ _→feval S ρ _)
      tauto)
  | and p q ih jh =>
    change ((evalPaid oracle p ρ&&evalPaid oracle q ρ)=true)↔_
    rw [Bool.and_eq_true,Arithmetic.dand_eval]
    exact and_congr (ih ρ) (jh ρ)
  | or p q ih jh =>
    change ((evalPaid oracle p ρ||evalPaid oracle q ρ)=true)↔_
    rw [Bool.or_eq_true,Arithmetic.dor_eval]
    exact or_congr (ih ρ) (jh ρ)
  | subst s p ih =>
    change (evalPaid oracle p (fun i=>(s i).evalE ρ)=true)↔_
    rw [Arithmetic.substF_eval]
    have he : Arithmetic.envT S ρ s=(fun i=>(s i).evalE ρ):=by
      funext i; exact standard_term_eval (s i) ρ
    rw [he]
    exact ih _
  | all t p ih =>
    change (List.all (List.range (t.evalE ρ)) (fun i=>evalPaid oracle p (pushE i ρ))=true)↔_
    rw [←feval_expanded S C0,Arithmetic.dallBelow_eval E H,List.all_eq_true]
    have ht:teval E ρ t=t.evalE ρ:=(teval_expanded S C0 ρ t).trans (standard_term_eval t ρ)
    rw [ht]
    constructor
    · intro hall x hx
      have hx':(show Nat from x)<t.evalE ρ:=(std_lt _ _).mp hx
      have h:=hall x (List.mem_range.mpr hx')
      apply (feval_expanded S C0 _ _).mpr
      exact (ih _).mp h
    · intro hall x hx
      have hx':ltP S x (t.evalE ρ):=(std_lt _ _).mpr (List.mem_range.mp hx)
      have h:feval E (push x ρ) _:=hall x hx'
      apply (ih _).mpr
      exact (feval_expanded S C0 _ _).mp h
  | ex t p ih =>
    change (List.any (List.range (t.evalE ρ)) (fun i=>evalPaid oracle p (pushE i ρ))=true)↔_
    rw [←feval_expanded S C0,Arithmetic.dexBelow_eval E H,List.any_eq_true]
    have ht:teval E ρ t=t.evalE ρ:=(teval_expanded S C0 ρ t).trans (standard_term_eval t ρ)
    rw [ht]
    constructor
    · rintro ⟨x,hx,h⟩
      refine ⟨x,(std_lt _ _).mpr (List.mem_range.mp hx),?_⟩
      apply (feval_expanded S C0 _ _).mpr
      exact (ih _).mp h
    · rintro ⟨x,hx,h⟩
      refine ⟨x,List.mem_range.mpr ((std_lt _ _).mp hx),?_⟩
      apply (ih _).mpr
      exact (feval_expanded S C0 _ _).mp h

#print axioms std_le
#print axioms failure_any
#print axioms paid_standard_eval
end ATG.PAResearch.L2597
