import TraceClosure2717
namespace ATG.PAResearch.L2717
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589
open ATG.PAResearch.L2701 ATG.PAResearch.L2709 ATG.PAResearch.L2669 ATG.PAResearch.L2677
open Arithmetic (feval)
open ATG.PAResearch.L2693 (std_ltP)
set_option maxHeartbeats 3500000
local notation "N" => StandardNat
local notation "P" => StandardNat_PA
local notation "C" => core_of_literal_PA N P

theorem impM_std_raw (x y:Nat):impM N x y=5*PNP.Meta.PA.pair x y+1:=rfl
theorem impM_std (f g:DFormula):impM N (gnumDF f) (gnumDF g)=gnumDF (.imp f g):=rfl
theorem negM_std (f:DFormula):negM N (gnumDF f)=gnumDF (.neg f):=rfl
theorem allM_std (f:DFormula):allM N (gnumDF f)=gnumDF (.all f):=rfl

theorem imp_shape {p:DFormula}{x y:Nat} (h:gnumDF p=impM N x y):
    ∃f g,p=.imp f g∧gnumDF f=x∧gnumDF g=y:=by
  rw [impM_std_raw] at h
  cases p with
  | eq a b=>simp only [gnumDF] at h;omega
  | neg a=>simp only [gnumDF] at h;omega
  | all a=>simp only [gnumDF] at h;omega
  | ex a=>simp only [gnumDF] at h;omega
  | imp a b=>
    simp only [gnumDF] at h
    have hp:PNP.Meta.PA.pair (gnumDF a) (gnumDF b)=PNP.Meta.PA.pair x y:=by omega
    obtain ⟨ha,hb⟩:=pair_injective hp
    exact ⟨a,b,rfl,ha,hb⟩

theorem gnum_inj {f g:DFormula} (h:gnumDF f=gnumDF g):f=g:=by
  have hh:=congrArg decodeDF h
  simpa only [decodeDF_gnumDF,Option.some.injEq] using hh

theorem std_prov_leaf {f:DFormula} {l:Line} (h:checkLinePlus [] l=some f):
    ProvRel N P (gnumDF f):=by
  obtain ⟨a,b,hb⟩:=(expanded_beta N C).singleton (gnumDF f)
  have he:betaM N P a b (N).zero=gnumDF f:=hb
  refine ⟨(N).zero,a,b,?_,he⟩
  intro k hk
  have hk':k=(N).zero:=le_antisymm N C _ _ hk (zero_le N C _)
  subst k
  exact Or.inl ((leafRel_standard _).mpr ⟨l,f,h,he.symm⟩)

-- Forward proof translation: every actual corrected proof derivation
-- has a standard literal trace. No standard proof code is assumed.
theorem proof_to_trace {f:DFormula} (p:PAProofPlus f):ProvRel N P (gnumDF f):=by
  induction p with
  | classicalC f g=>exact std_prov_leaf (classicalLine_exact [] f g)
  | ident f=>exact std_prov_leaf (l:=(0,[gnumDF f])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])
  | k f g=>exact std_prov_leaf (l:=(1,[gnumDF f,gnumDF g])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])
  | s f g h=>exact std_prov_leaf (l:=(2,[gnumDF f,gnumDF g,gnumDF h])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])
  | dn f=>exact std_prov_leaf (l:=(3,[gnumDF f])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])
  | dn_intro f=>exact std_prov_leaf (l:=(4,[gnumDF f])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])
  | contra f g p ih=>
    rw [←impM_std] at ih
    simpa only [negM_std,impM_std] using provRel_Contra N P ih
  | @mp f g p q ihp ihq=>
    rw [←impM_std] at ihp
    exact provRel_MP N P ihp ihq
  | refl t=>exact std_prov_leaf (l:=(7,[gnumTerm t])) (by simp [checkLinePlus,checkLine,decodeTerm_gnumTerm])
  | eq_sub f s t=>exact std_prov_leaf (l:=(8,[gnumDF f,gnumTerm s,gnumTerm t])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF,decodeTerm_gnumTerm])
  | peano f h=>
    obtain ⟨i,hib,heq⟩:=List.mem_iff_getElem.mp h
    have hi:ATG.PAResearch.L2525.PeanoAxioms[i]?=some f:=List.getElem?_eq_some_iff.mpr ⟨hib,heq⟩
    exact std_prov_leaf (l:=(9,[i])) (by simpa [checkLinePlus,checkLine] using hi)
  | induction f=>exact std_prov_leaf (l:=(10,[gnumDF f])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])
  | @all_intro f p ih=>simpa only [allM_std] using provRel_Gen N P ih
  | all_elim f t=>exact std_prov_leaf (l:=(12,[gnumDF f,gnumTerm t])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF,decodeTerm_gnumTerm])
  | all_distrib f g=>exact std_prov_leaf (l:=(13,[gnumDF f,gnumDF g])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])
  | all_shift f g=>exact std_prov_leaf (l:=(14,[gnumDF f,gnumDF g])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])
  | ex_intro f t=>exact std_prov_leaf (l:=(15,[gnumDF f,gnumTerm t])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF,decodeTerm_gnumTerm])
  | ex_dual f=>exact std_prov_leaf (l:=(16,[gnumDF f])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])
  | ex_dual_rev f=>exact std_prov_leaf (l:=(17,[gnumDF f])) (by simp [checkLinePlus,checkLine,decodeDF_gnumDF])

theorem std_leP (x y:Nat):leP N x y↔x≤y:=by
  change (∃d:Nat,x+d=y)↔_
  constructor
  · rintro ⟨d,hd⟩;omega
  · intro h;exact ⟨y-x,by omega⟩

-- Reverse: every standard trace coordinate is a *valid actual formula*
-- and has a corrected derivation, including when proposed operand codes
-- might initially have been arbitrary naturals.
theorem trace_to_proof {n a b:Nat} (ht:TraceRel N P n a b) :
    ∀k:Nat,k≤n→∃f:DFormula,gnumDF f=betaM N P a b k∧Nonempty (PAProofPlus f):=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih=>
    intro hk
    have hh:=ht k ((std_leP _ _).mpr hk)
    rcases hh with h|h|h|h
    · obtain ⟨l,f,hl,he⟩:=(leafRel_standard _).mp h
      exact ⟨f,he,checkLinePlus_sound (prev:=[]) (by simp [checkedPlus]) l hl⟩
    · obtain ⟨i,j,x,hi,hj,he1,he2⟩:=h
      have hi':Nat.lt i k:=(std_ltP _ _).mp hi
      have hj':Nat.lt j k:=(std_ltP _ _).mp hj
      obtain ⟨u,hu,⟨pu⟩⟩:=ih i hi' (Nat.le_trans (Nat.le_of_lt hi') hk)
      obtain ⟨v,hv,⟨pv⟩⟩:=ih j hj' (Nat.le_trans (Nat.le_of_lt hj') hk)
      obtain ⟨f,g,rfl,hf,hg⟩:=imp_shape (hu.trans he1)
      have hvf:v=f:=gnum_inj (hv.trans he2 |>.trans hf.symm)
      subst v
      exact ⟨g,hg,⟨.mp pu pv⟩⟩
    · obtain ⟨i,x,hi,he,hy⟩:=h
      have hi':Nat.lt i k:=(std_ltP _ _).mp hi
      obtain ⟨f,hf,⟨p⟩⟩:=ih i hi' (Nat.le_trans (Nat.le_of_lt hi') hk)
      refine ⟨.all f,?_,⟨.all_intro p⟩⟩
      rw [←allM_std,hf,he,←hy]
    · obtain ⟨i,x,y,hi,he,hy⟩:=h
      have hi':Nat.lt i k:=(std_ltP _ _).mp hi
      obtain ⟨u,hu,⟨p⟩⟩:=ih i hi' (Nat.le_trans (Nat.le_of_lt hi') hk)
      obtain ⟨f,g,rfl,hf,hg⟩:=imp_shape (hu.trans he)
      refine ⟨.imp (.neg g) (.neg f),?_,⟨.contra f g p⟩⟩
      rw [←impM_std,←negM_std,←negM_std,hf,hg,←hy]

theorem standard_trace_iff (f:DFormula):ProvRel N P (gnumDF f)↔Nonempty (PAProofPlus f):=by
  constructor
  · rintro ⟨n,a,b,h,he⟩
    obtain ⟨g,hg,⟨p⟩⟩:=trace_to_proof h n (by omega)
    have ef:g=f:=gnum_inj (hg.trans he)
    subst g;exact ⟨p⟩
  · rintro ⟨p⟩;exact proof_to_trace p

theorem standard_trace_numeric_iff (f:DFormula):
    ProvRel N P (gnumDF f)↔∃p,numericProofPlus p (gnumDF f)=true:=by
  rw [standard_trace_iff,numericProofPlus_iff]

theorem standard_trace_hilbert_iff (f:DFormula):
    ProvRel N P (gnumDF f)↔Nonempty (HilbertPA f):=by
  rw [standard_trace_iff,plus_hilbert_iff]

#print axioms imp_shape
#print axioms proof_to_trace
#print axioms trace_to_proof
#print axioms standard_trace_numeric_iff
#print axioms standard_trace_hilbert_iff
end ATG.PAResearch.L2717
