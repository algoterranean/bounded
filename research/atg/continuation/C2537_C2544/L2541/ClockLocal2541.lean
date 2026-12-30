import ClockRoster2533
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.TwoSorted
open PaperI.NativeFormula
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def clip (x τ:A.α) : A.α := by
  classical
  exact if leP A x τ then x else τ

include P in
theorem min_relation (x τ v:A.α) :
    ((leP A x τ ∧ v=x)∨(leP A τ x ∧ v=τ)) ↔ v=clip A x τ := by
  classical
  unfold clip
  by_cases h:leP A x τ
  · simp only [if_pos h]
    constructor
    · rintro (⟨_,rfl⟩|⟨h',rfl⟩)
      exacts [rfl,ATG.PAResearch.L2525.le_antisymm A C0 _ _ h' h]
    · exact fun hv=>Or.inl ⟨h,hv⟩
  · simp only [if_neg h]
    exact ⟨fun hv=>hv.resolve_left (fun hh=>h hh.1) |>.2,fun hv=>Or.inr ⟨(ATG.PAResearch.L2525.le_total A C0 _ _).resolve_left h,hv⟩⟩

-- Exact one-hot rows and transition meaning of actual paid syntax.
def ClockLocalExact (b τ d W:A.α) : Prop :=
  (M).length W=A.succ (A.mul (A.succ d) (A.succ τ)) ∧
  (M).bit (A.mul (A.succ d) (A.succ τ)) W ∧
  leP A (oneA A) τ ∧
  (M).bit (oneA A) W ∧
  (M).bit (A.add (A.mul d (A.succ τ)) τ) W ∧
  (∀ i,leP A i d→∃v,leP A v τ∧∀j,leP A j τ→
    ((M).bit (A.add (A.mul i (A.succ τ)) j) W ↔ j=v)) ∧
  (∀ i,ltP A i d→∀u,leP A u τ→∀v,leP A v τ→
    (M).bit (A.add (A.mul i (A.succ τ)) u) W →
    (M).bit (A.add (A.mul (A.succ i) (A.succ τ)) v) W →
    v=clip A (A.mul b u) τ)

def envClock (b τ d:A.α) : NEnv M := fun i=>if i=0 then b else if i=1 then τ else d

include P in
theorem lt_form (x y:A.α) : (leP A x y ∧ x≠y) ↔ ltP A x y := by
  constructor
  · rintro ⟨⟨z,hz⟩,hne⟩
    rcases zero_or_succ A C0 z with hz0|⟨w,hw⟩
    · rw [hz0,(C0).add0] at hz; exact False.elim (hne hz)
    · exact ⟨w,hw ▸ hz⟩
  · intro h
    exact ⟨lt_le A _ _ h,fun he=>by subst y; exact lt_not_le A C0 _ _ h (ATG.PAResearch.L2525.le_refl A C0 _)⟩

theorem clockFormula_actual_PA (b τ d W:A.α) :
    Eval M (envClock A P b τ d) (fun _=>W) clockFormula ↔ ClockLocalExact A P b τ d W := by
  have ha (x:A.α):A.add x (A.succ A.zero)=A.succ x:=add_one A C0 x
  simp [clockFormula,envClock,ClockLocalExact,Eval,evalTerm,push,all,existsN,rowAddr,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,
    add,mul,zero,one,succ,actual_PA_words,wordModel,expanded,ha,(C0).mul0,zero_mul A C0,(C0).add0,zero_add A C0,
    ATG.PAResearch.L2541.min_relation A P,lt_form A P,and_imp,oneA]
  intro _ _ _ _ _
  constructor
  · rintro ⟨hrows,hs⟩
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨v,hv,hj⟩:=hrows i hi
      exact ⟨v,hv,fun j hj' => ⟨(hj j hj').1,(hj j hj').2⟩⟩
    · intro i hi
      exact hs i (lt_le A _ _ hi) hi
  · rintro ⟨hrows,hs⟩
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨v,hv,hj⟩:=hrows i hi
      exact ⟨v,hv,fun j hj' => ⟨(hj j hj').mp,(hj j hj').mpr⟩⟩
    · intro i _ hi
      exact hs i hi

#print axioms clockFormula_actual_PA
end ATG.PAResearch.L2541
