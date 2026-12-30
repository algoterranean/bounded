import BoolScan2573
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0

def scanShift : TS
  | 0=>.var 0
  | 1=>.var 1
  | j+2=>.var (j+3)

def scanGraphD (f:DFormula):DFormula :=
  .ex (.ex (dand (substF scanShift (scanBody f))
    (dbeta (.var 1) (.var 0) (.var 3) (.var 2))))

def ScanGraph (f:DFormula) (ρ:A.Env) (k y:A.α):Prop :=
  ∃a c,ScanHist A P f ρ k a c ∧ y=beta E a c k

theorem scanGraphD_eval (f:DFormula) (ρ:A.Env) (k y:A.α) :
    feval E (push y (push k ρ)) (scanGraphD f) ↔ ScanGraph A P f ρ k y := by
  unfold scanGraphD ScanGraph
  change (∃a c,feval E (push c (push a (push y (push k ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.dbeta_eval E H]
  have h (a c:A.α): Arithmetic.envT E (push c (push a (push y (push k ρ)))) scanShift=push c (push a (push k ρ)):=by
    funext j;rcases j with _|_|j <;> rfl
  simp only [h]
  constructor
  · rintro ⟨a,c,hh,he⟩
    exact ⟨a,c,(scanBody_eval A P f ρ k a c).mp hh,he⟩
  · rintro ⟨a,c,hh,he⟩
    exact ⟨a,c,(scanBody_eval A P f ρ k a c).mpr hh,he⟩

theorem scan_graph_total_unique (f:DFormula) (ρ:A.Env)
    (total:∀i:A.α,∃v,feval E (push v (push i ρ)) f)
    (funct:∀ i v w,feval E (push v (push i ρ)) f→feval E (push w (push i ρ)) f→v=w)
    (k:A.α) :
    ∃y,ScanGraph A P f ρ k y ∧ ∀z,ScanGraph A P f ρ k z→z=y := by
  obtain ⟨a,c,h⟩:=scan_exists A P f ρ total k
  refine ⟨beta E a c k,⟨a,c,h,rfl⟩,?_⟩
  rintro z ⟨r,s,hr,hz⟩
  rw [hz]
  exact scan_unique A P f ρ k r s a c funct hr h

include P in
theorem orRun_one (a b:A.α):orRun A a b=oneA A ↔ a=oneA A∨b=oneA A := by
  classical
  unfold orRun
  by_cases h:a=oneA A∨b=oneA A
  · simp [h]
  · simp [h]
    exact Ne.symm ((C0).noZero A.zero)

theorem orRun_bool (a b:A.α):BoolOutput A (orRun A a b) := by
  classical
  unfold BoolOutput orRun
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

def iffD (p q:DFormula):DFormula:=dand (.imp p q) (.imp q p)

def seenMap : TS
  | 0=>.succ .zero
  | 1=>.var 0
  | i+2=>.var (i+5)

-- free i,k,a,c,params. Literal invariant for prefix OR.
def seenD (f:DFormula):DFormula :=
  .imp (dle (.var 0) (.var 1))
    (iffD (dbeta (.var 2) (.var 3) (.var 0) (.succ .zero))
      (dexBelow (.var 0) (substF seenMap f)))

def seenEnv (k a c:A.α) (ρ:A.Env):A.Env
  | 0=>k
  | 1=>a
  | 2=>c
  | i+3=>ρ i

theorem seen_eval (f:DFormula) (ρ:A.Env) (i k a c:A.α):
    feval E (push i (seenEnv A k a c ρ)) (seenD f) ↔
      (leP A i k→(beta E a c i=oneA A↔∃j,ltP A j i∧feval E (push (oneA A) (push j ρ)) f)) := by
  unfold seenD iffD
  change (feval E _ (dle (.var 0) (.var 1))→feval E _ (dand _ _))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval]
  have hterm:feval E (push i (seenEnv A k a c ρ)) (dbeta (.var 2) (.var 3) (.var 0) (.succ .zero))↔
    beta E a c i=oneA A:= by
      rw [Arithmetic.dbeta_eval E H]
      exact eq_comm
  have hseen:feval E (push i (seenEnv A k a c ρ)) (dexBelow (.var 0) (substF seenMap f)) ↔
    ∃j,ltP A j i∧feval E (push (oneA A) (push j ρ)) f := by
    rw [Arithmetic.dexBelow_eval E H]
    have he(j:A.α):Arithmetic.envT E (push j (push i (seenEnv A k a c ρ))) seenMap=
      push (oneA A) (push j ρ):=by funext l;rcases l with _|_|l <;> rfl
    simp only [Arithmetic.substF_eval,he]
    rfl
  change (leP A i k→(_→_)∧(_→_))↔_
  rw [hterm,hseen]
  exact ⟨fun h hi=>⟨(h hi).1,(h hi).2⟩,fun h hi=>⟨(h hi).mp,(h hi).mpr⟩⟩

theorem scan_meaning (f:DFormula) (ρ:A.Env)
    (funct:∀i v w,feval E (push v (push i ρ)) f→feval E (push w (push i ρ)) f→v=w)
    (k a c:A.α) (hist:ScanHist A P f ρ k a c):
    beta E a c k=oneA A ↔ ∃j,ltP A j k∧feval E (push (oneA A) (push j ρ)) f := by
  let σ:=seenEnv A k a c ρ
  have hb:feval E (push A.zero σ) (seenD f):=by
    apply (seen_eval A P f ρ _ _ _ _).mpr
    intro _
    rw [hist.1]
    refine ⟨fun h=>False.elim ((C0).noZero A.zero h.symm),?_⟩
    rintro ⟨j,h,_⟩
    exact False.elim (not_lt_zero A C0 _ h)
  have step(i:A.α)(hi:feval E (push i σ) (seenD f)):feval E (push (A.succ i) σ) (seenD f):=by
    apply (seen_eval A P f ρ _ _ _ _).mpr
    intro hn
    have hlt:ltP A i k:=(succ_le_lt A C0 _ _).mp hn
    obtain ⟨v,hv,he⟩:=hist.2 i hlt
    rw [he,orRun_one A P]
    have hprev:beta E a c i=oneA A↔∃j,ltP A j i∧feval E (push (oneA A) (push j ρ)) f:=
      (seen_eval A P f ρ _ _ _ _).mp hi (lt_le A _ _ hlt)
    rw [hprev]
    have hcur:v=oneA A↔feval E (push (oneA A) (push i ρ)) f:=
      ⟨fun h=>h ▸ hv,fun h=>funct _ _ _ hv h⟩
    rw [hcur]
    constructor
    · rintro (⟨j,hj,hf⟩|hf)
      · exact ⟨j,(lt_succ_cases A C0 _ _).mpr (Or.inl hj),hf⟩
      · exact ⟨i,lt_self_succ A C0 _,hf⟩
    · rintro ⟨j,hj,hf⟩
      rcases (lt_succ_cases A C0 _ _).mp hj with hj|rfl
      · exact Or.inl ⟨j,hj,hf⟩
      · exact Or.inr hf
  exact (seen_eval A P f ρ _ _ _ _).mp (I (seenD f) σ hb step k) (ATG.PAResearch.L2525.le_refl A C0 _)

theorem scan_boolean (f:DFormula) (ρ:A.Env) (k a c:A.α) (h:ScanHist A P f ρ k a c) :
    BoolOutput A (beta E a c k) := by
  rcases zero_or_succ A C0 k with rfl|⟨i,rfl⟩
  · exact Or.inl h.1
  · obtain ⟨v,_,he⟩:=h.2 i (lt_self_succ A C0 _)
    rw [he];exact orRun_bool A _ _

#print axioms scanGraphD_eval
#print axioms scan_graph_total_unique
#print axioms scan_meaning
#print axioms scan_boolean
end ATG.PAResearch.L2573
