import AllGuards2613
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open Arithmetic (feval push)
set_option maxHeartbeats 1700000
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def assign (ρ:A.Env):List A.α→A.Env
  | []=>ρ
  | x::xs=>assign (push x ρ) xs

theorem assign_tail (ρ:A.Env) (l:List A.α) (j:Nat):
    assign A ρ l (l.length+j)=ρ j := by
  induction l generalizing ρ j with
  | nil=>simp [assign]
  | cons x l ih=>
    change assign A (push x ρ) l (l.length+1+j)=ρ j
    rw [show l.length+1+j=l.length+(j+1) by omega,ih]
    rfl

theorem assign_inner (ρ η:A.Env) (l:List A.α) (i:Nat) (hi:i<l.length):
    assign A ρ l i=assign A η l i := by
  induction l generalizing ρ η i with
  | nil=>simp at hi
  | cons x l ih=>
    by_cases h:i<l.length
    · exact ih _ _ _ h
    · have he:i=l.length:=by simp at hi;omega
      subst i
      change assign A (push x ρ) l l.length=assign A (push x η) l l.length
      have h1:=assign_tail A (push x ρ) l 0
      have h2:=assign_tail A (push x η) l 0
      exact h1.trans h2.symm

def allK : Nat→DFormula→DFormula
  | 0,f=>f
  | k+1,f=>.all (allK k f)

theorem allK_eval (k:Nat) (f:DFormula) (ρ:A.Env):
    feval A ρ (allK k f)↔∀l:List A.α,l.length=k→feval A (assign A ρ l) f:=by
  induction k generalizing ρ with
  | zero=>
    constructor
    · intro h l hl
      have h0:l=[]:=List.length_eq_zero_iff.mp hl
      subst l;exact h
    · intro h;exact h [] rfl
  | succ k ih=>
    change (∀x:A.α,feval A (push x ρ) (allK k f))↔_
    constructor
    · intro h l hl
      cases l with
      | nil=>simp at hl
      | cons x l=>exact (ih (push x ρ)).mp (h x) l (by simpa using hl)
    · intro h x
      apply (ih _).mpr
      intro l hl
      exact h (x::l) (by simp [hl])

def capEx (j:Nat):Nat→DFormula→DFormula
  | 0,f=>f
  | k+1,f=>dexBelow (.succ (.var j)) (capEx (j+1) k f)

theorem capEx_eval (j k:Nat) (f:DFormula) (ρ:A.Env):
    feval E ρ (capEx j k f)↔∃l:List A.α,l.length=k∧
      (∀x∈l,leP A x (ρ j))∧feval E (assign A ρ l) f:=by
  induction k generalizing j ρ with
  | zero=>
    constructor
    · intro h;exact ⟨[],rfl,fun x hx=>False.elim (by simpa using hx),h⟩
    · rintro ⟨l,hl,_,h⟩
      have h0:l=[]:=List.length_eq_zero_iff.mp hl
      subst l;exact h
  | succ k ih=>
    unfold capEx
    rw [Arithmetic.dexBelow_eval E H]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨l,hl,hb,he⟩:=(ih (j+1) (push x ρ)).mp h
      refine ⟨x::l,by simp [hl],?_,he⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (lt_succ_le A C0 _ _).mp hx
      · exact hb y hy
    · rintro ⟨l,hl,hb,he⟩
      cases l with
      | nil=>simp at hl
      | cons x l=>
        refine ⟨x,(lt_succ_le A C0 _ _).mpr (hb x (by simp)),?_⟩
        apply (ih (j+1) (push x ρ)).mpr
        exact ⟨l,by simpa using hl,fun y hy=>hb y (List.mem_cons_of_mem _ hy),he⟩

def zeroTailMap (k:Nat):TS := fun i=>if i<k then .var i else .zero
def counterGuard (k:Nat) (f:DFormula):DFormula :=
  capEx 0 k (.neg (substF (zeroTailMap k) f))

def paidCap {f:DFormula} (p:Paid f) (j k:Nat):Paid (capEx j k f) :=
  match k with
  | 0=>p
  | k+1=>.ex _ (paidCap p (j+1) k)

def paidCounter {f:DFormula} (p:Paid f) (k:Nat):Paid (counterGuard k f) :=
  paidCap (.neg (.subst _ p)) 0 k

theorem tail_env (l:List A.α) (K:A.α):
    Arithmetic.envT E (assign A (push K (fun _=>A.zero)) l) (zeroTailMap l.length)=
      assign A (fun _=>A.zero) l := by
  funext i
  by_cases hi:i<l.length
  · have he:=assign_inner A (push K (fun _=>A.zero)) (fun _=>A.zero) l i hi
    simp only [Arithmetic.envT,zeroTailMap,if_pos hi,Arithmetic.teval]
    exact he
  · simp only [Arithmetic.envT,zeroTailMap,if_neg hi,Arithmetic.teval]
    have ht:=assign_tail A (fun _=>A.zero) l (i-l.length)
    rw [show l.length+(i-l.length)=i by omega] at ht
    exact ht.symm

include P in
theorem counter_eval (k:Nat) (f:DFormula) (K:A.α):
    Violates A (counterGuard k f) K↔∃l:List A.α,l.length=k∧(∀x∈l,leP A x K)∧
      ¬feval A (assign A (fun _=>A.zero) l) f:=by
  unfold Violates counterGuard
  rw [←feval_expanded A C0,capEx_eval A P]
  have h (l:List A.α) (hl:l.length=k):
      feval E (assign A (push K (fun _=>A.zero)) l) (.neg (substF (zeroTailMap k) f))↔
      ¬feval A (assign A (fun _=>A.zero) l) f := by
    change (¬feval E _ (substF (zeroTailMap k) f))↔_
    rw [Arithmetic.substF_eval,←hl,tail_env A P,feval_expanded A C0]
  constructor
  · rintro ⟨l,hl,hb,hn⟩;exact ⟨l,hl,hb,(h l hl).mp hn⟩
  · rintro ⟨l,hl,hb,hn⟩;exact ⟨l,hl,hb,(h l hl).mpr hn⟩

include P in
theorem finite_bound (l:List A.α):∃K:A.α,∀x∈l,leP A x K := by
  induction l with
  | nil=>exact ⟨A.zero,fun x hx=>False.elim (by simpa using hx)⟩
  | cons x l ih=>
    obtain ⟨K,hK⟩:=ih
    refine ⟨A.add x K,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact add_ge_left A _ _
    · exact ATG.PAResearch.L2525.le_trans A C0 _ _ _ (hK y hy) (add_ge_right A C0 _ _)

include P in
theorem universal_iff_noCounter (k:Nat) (f:DFormula):
    feval A (fun _=>A.zero) (allK k f)↔NoViolation A (counterGuard k f) := by
  rw [allK_eval]
  constructor
  · intro h K hbad
    obtain ⟨l,hl,_,hn⟩:=(counter_eval A P k f K).mp hbad
    exact hn (h l hl)
  · intro h l hl
    classical
    by_contra hn
    obtain ⟨K,hK⟩:=finite_bound A P l
    exact h K ((counter_eval A P k f K).mpr ⟨l,hl,hK,hn⟩)

-- A single positive PA model satisfies every standard true universal closure
-- of every literal paid matrix, in particular every ordinary pure bounded
-- (Delta0) PA matrix with any finite number of universal quantifiers.
theorem all_paid_universals_positive (h:PaidEscape):
    ∃M:Arithmetic.{0},ModelsPA M∧(∀k f,Nonempty (Paid f)→
      feval StandardNat (fun _=>(0:Nat)) (allK k f)→
      feval M (fun _=>M.zero) (allK k f))∧∃ρ:M.Env,feval M ρ PA_TDec := by
  obtain ⟨M,PM,hg,ρ,hp⟩:=all_guards_positive h
  refine ⟨M,PM,?_,ρ,hp⟩
  rintro k f ⟨pf⟩ hs
  have hstd:NoViolation StandardNat (counterGuard k f):=
    (universal_iff_noCounter StandardNat StandardNat_PA k f).mp hs
  exact (universal_iff_noCounter M PM k f).mpr (hg ⟨counterGuard k f,⟨⟨paidCounter pf k⟩,hstd⟩⟩)

#print axioms assign_tail
#print axioms assign_inner
#print axioms allK_eval
#print axioms capEx_eval
#print axioms counter_eval
#print axioms universal_iff_noCounter
#print axioms all_paid_universals_positive
end ATG.PAResearch.L2613
