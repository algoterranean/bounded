import CompareCore3502
namespace G3502
open G3494 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixInternal
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 4000000

def RowLE (M:Model)(t i j:M.Num)(W V:M.Str):Prop:=
  ∀u,M.le u t→∀v,M.le v t→CBit M t W i u→CBit M t V j v→M.le u v

def compareFormula (two:Bool):Formula:=
  let i:=free 0
  let t:=free 1
  let j:=if two then PaperI.NativeFormula.add i i else i
  (all t fun u=>all t fun v=>
    imp (PaperI.NativeFormula.and (bit (rowAddr t i u) 0) (bit (rowAddr t j v) 1))
      (le u v)) 0

def pairStr (M:Model)(W V:M.Str):SEnv M:=fun i=>if i=0 then W else V

theorem compareFormula_exact (M:Model)(two:Bool)(t i:M.Num)(W V:M.Str):
    Eval M (push i (fun _=>t)) (pairStr M W V) (compareFormula two)↔
      RowLE M t i (if two then double M i else i) W V:=by
  cases two <;> simp only [compareFormula,RowLE,Eval,evalTerm,push,all,imp,PaperI.NativeFormula.and,
    bit,rowAddr,le,free,add,mul,succ,one,pairStr,CBit,caddr,double,ATGPaperIIIV0Arith.suc,and_imp]
  all_goals rfl

theorem row_compare_same (M:Model)(HV:Satisfies M V0.Axiom)(b c t d:M.Num)(W V:M.Str)
    (hbc:M.le b c)(h:PrefixClock M b t d W)(h':PrefixClock M c t d V):
    ∀i,M.le i d→RowLE M t i i W V:=by
  let ss:=pairStr M W V
  let F:=basic_facts M HV ss
  obtain ⟨_,_,ht,hstart,hr,hstep⟩:=h
  obtain ⟨_,_,_,hstart',hr',hstep'⟩:=h'
  have init:RowLE M t M.zero M.zero W V:=by
    intro u hu v hv hbu hbv
    have he:=row_unique M t d W hr _ u M.one (F.B9 _) hu ht hbu hstart
    have he':=row_unique M t d V hr' _ v M.one (F.B9 _) hv ht hbv hstart'
    rw [he,he'];exact le_refl F _
  intro j hj
  apply (compareFormula_exact M false t j W V).mp
  apply bounded_induction F HV (compareFormula false) (fun _=>t) ss j
  · exact (compareFormula_exact M false t M.zero W V).mpr init
  · intro i hi hI
    have hid:=strict_le_trans F HV ss _ _ _ hi hj
    have hrow:= (compareFormula_exact M false t i W V).mp hI
    apply (compareFormula_exact M false t (suc M i) W V).mpr
    intro u hu v hv hbu hbv
    obtain ⟨a,ha,hA⟩:=hr i hid.1
    obtain ⟨b',hb',hB⟩:=hr' i hid.1
    have hba:=(hA a ha).mpr rfl
    have hbb:=(hB b' hb').mpr rfl
    exact recurrence_order HV ss b c t a b' u v hbc (hrow a ha b' hb' hba hbb)
      (hstep i hid.1 hid a ha u hu hba hbu)
      (hstep' i hid.1 hid b' hb' v hv hbb hbv)

-- Compare a base-c clock against a base-b clock run for twice the
-- actual internal number of rows. No nonstandard exponentiation needed.
theorem row_compare_double (M:Model)(HV:Satisfies M V0.Axiom)(b c t d:M.Num)(W V:M.Str)
    (hb:M.le M.one b)(hcb:M.le c (M.mul b b))
    (h:PrefixClock M c t d W)(h':PrefixClock M b t (double M d) V):
    ∀i,M.le i d→RowLE M t i (double M i) W V:=by
  let ss:=pairStr M W V
  let F:=basic_facts M HV ss
  obtain ⟨_,_,ht,hstart,hr,hstep⟩:=h
  obtain ⟨_,_,_,hstart',hr',hstep'⟩:=h'
  have init:RowLE M t M.zero (double M M.zero) W V:=by
    rw [double_zero HV ss]
    intro u hu v hv hbu hbv
    have he:=row_unique M t d W hr _ u M.one (F.B9 _) hu ht hbu hstart
    have he':=row_unique M t (double M d) V hr' _ v M.one (F.B9 _) hv ht hbv hstart'
    rw [he,he'];exact le_refl F _
  intro j hj
  apply (compareFormula_exact M true t j W V).mp
  apply bounded_induction F HV (compareFormula true) (fun _=>t) ss j
  · exact (compareFormula_exact M true t M.zero W V).mpr init
  · intro i hi hI
    have hid:=strict_le_trans F HV ss _ _ _ hi hj
    let k:=double M i
    have htwo:M.le (suc M (suc M k)) (double M d):=by
      have h:=double_mono HV ss (suc M i) d (suc_le_of_strict F _ _ hid)
      rw [double_suc HV ss] at h;exact h
    have hmid:strict M (suc M k) (double M d):=
      strict_le_trans F HV ss _ _ _ ((F.B11 _ _).mp (le_refl F _)) htwo
    have hfirst:strict M k (double M d):=
      strict_le_trans F HV ss _ _ _ ((F.B11 _ _).mp (le_refl F _)) hmid.1
    have hrow:=(compareFormula_exact M true t i W V).mp hI
    apply (compareFormula_exact M true t (suc M i) W V).mpr
    intro u hu v hv hbu hbv
    have hbv':CBit M t V (suc M (suc M k)) v:=by rw [←double_suc HV ss i];exact hbv
    obtain ⟨a,ha,hA⟩:=hr i hid.1
    obtain ⟨z,hz,hZ⟩:=hr' k hfirst.1
    obtain ⟨y,hy,hY⟩:=hr' (suc M k) hmid.1
    have hba:=(hA a ha).mpr rfl
    have hbz:=(hZ z hz).mpr rfl
    have hby:=(hY y hy).mpr rfl
    have h1:=hstep' k hfirst.1 hfirst z hz y hy hbz hby
    have h2:=hstep' (suc M k) hmid.1 hmid y hy v hv hby hbv'
    exact recurrence_order HV ss c (M.mul b b) t a z u v hcb (hrow a ha z hz hba hbz)
      (hstep i hid.1 hid a ha u hu hba hbu) (recurrence_square HV ss b t z y v hb h1 h2)

#print axioms compareFormula_exact
#print axioms row_compare_same
#print axioms row_compare_double
end G3502
