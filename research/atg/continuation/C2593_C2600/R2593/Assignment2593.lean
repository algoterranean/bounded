import Raw2593
import FiniteChoice2533
namespace ATG.PAResearch.R2593
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.R2577 ATG.PAResearch.R2585
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P

-- Original raw name n is zero-based, EF variable code succ n.
-- Free x0,j1,w2. Bound predecessor i.
def oldBitD : DFormula :=
  ATG.PAResearch.R2577.bitD (.var 0)
    (.ex (dand (.eq (.var 2) (.succ (.var 0)))
      (ATG.PAResearch.L2517.bitD (.var 3) (.var 0))))

def oldBitEnv (w:A.α):A.Env:=fun _=>w

theorem oldBitD_eval (w j x:A.α):
    feval E (push x (push j (oldBitEnv A w))) oldBitD ↔
      bitRel A x (∃i,j=A.succ i∧(M).bit i w):=by
  unfold oldBitD
  rw [ATG.PAResearch.R2577.bitD_eval A P]
  have h:feval E (push x (push j (oldBitEnv A w)))
    (.ex (dand (.eq (.var 2) (.succ (.var 0)))
      (ATG.PAResearch.L2517.bitD (.var 3) (.var 0)))) ↔
      ∃i,j=A.succ i∧(M).bit i w:=by
    change (∃i,feval E (push i (push x (push j (oldBitEnv A w)))) (dand _ _))↔_
    simp only [Arithmetic.dand_eval,ATG.PAResearch.L2517.bitD_internal E H Q]
    rfl
  rw [propext h]
  rfl

def OldAssignment (w base a c:A.α):Prop :=
  (∀j,leP A j base→beta E a c j=A.zero∨beta E a c j=oneA A) ∧
   ∀i,leP A (A.succ i) base→(beta E a c (A.succ i)=oneA A↔(M).bit i w)

theorem actual_old_assignment (w base:A.α):∃a c,OldAssignment A P w base a c:=by
  have ht:∀j,ltP A j (A.succ base)→∃x,feval A (push x (push j (oldBitEnv A w))) oldBitD:=by
    intro j _
    obtain ⟨x,hx⟩:=bitRel_exists A (∃i,j=A.succ i∧(M).bit i w)
    exact ⟨x,(feval_expanded A C0 _ _).mp ((oldBitD_eval A P _ _ _).mpr hx)⟩
  obtain ⟨a,c,hac⟩:=actual_PA_collect A P oldBitD (oldBitEnv A w) (A.succ base) ht
  have h(j:A.α)(hj:leP A j base):bitRel A (beta E a c j) (∃i,j=A.succ i∧(M).bit i w):=
    (oldBitD_eval A P w j _).mp
      ((feval_expanded A C0 _ _).mpr (hac j ((lt_succ_le A C0 _ _).mpr hj)))
  refine ⟨a,c,?_,?_⟩
  · intro j hj
    exact (h j hj).elim (fun h=>Or.inr h.2) (fun h=>Or.inl h.2)
  · intro i hi
    rw [bitRel_one A P _ _ (h (A.succ i) hi)]
    constructor
    · rintro ⟨k,hk,hb⟩
      rwa [←(C0).inj _ _ hk] at hb
    · intro hb;exact ⟨i,rfl,hb⟩

theorem extended_raw_literal_truth (G:ArenaTables A)(T:GateTables A)
    (w base oldA oldC count va vc K a c i n s:A.α)
    (old:OldAssignment A P w base oldA oldC)
    (ht:GateHist A P T base oldA oldC count va vc)
    (hh:ArenaHist A P G va vc K a c)
    (hn:leP A (A.succ n) base)
    (hsg:s=A.zero∨s=oneA A)
    (hl:SignedMatch A P G K i (A.succ n) s):
    nodeBool A P a c i=true ↔ ((M).bit n w↔s=oneA A) := by
  have hpres:=ht.1 (A.succ n) hn
  have hbool:beta E va vc (A.succ n)=A.zero∨beta E va vc (A.succ n)=oneA A:=by
    rw [hpres];exact old.1 _ hn
  rw [signed_match_truth A P G va vc K a c i _ _ hh hl hbool]
  have hbit := old.2 n hn
  rw [←hpres] at hbit
  rcases hsg with rfl|rfl
  · have h0:A.zero≠oneA A:=Ne.symm ((C0).noZero A.zero)
    simp only [h0,iff_false]
    constructor
    · intro h hb
      exact h0 (h.symm.trans (hbit.mpr hb))
    · intro h
      rcases hbool with h'|h'
      · exact h'
      · exact False.elim (h (hbit.mp h'))
  · simpa using hbit

#print axioms oldBitD_eval
#print axioms actual_old_assignment
#print axioms extended_raw_literal_truth
end ATG.PAResearch.R2593
