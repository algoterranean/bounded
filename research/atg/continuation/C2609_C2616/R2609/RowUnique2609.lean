import ArenaHist2609
namespace ATG.PAResearch.R2609
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585 ATG.PAResearch.R2601
open Arithmetic (feval beta push)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P

include P in
theorem num_tag_eq (m n:Nat):numA A m=numA A n↔m=n:=
  ⟨numA_injective A P m n,fun h=>congrArg (numA A) h⟩

theorem arena_row_unique
    (w b i u r o l rr v s o' l' rr' v':A.α)
    (h:ArenaRow A P w b i u r o l rr v)
    (h':ArenaRow A P w b i u s o' l' rr' v'):
    r=s∧o=o'∧l=l'∧rr=rr'∧v=v':=by
  obtain ⟨p,hp,hrow⟩:=h
  obtain ⟨q,hq,hrow'⟩:=h'
  obtain ⟨hop,hpq⟩:=nat_field_unique A P w b u o o' p q hp hq
  subst o';subst q
  rcases hrow with ⟨hoc,hl,hr,hv,he⟩|⟨hoc,hF,hv,hl,hr⟩|⟨hoc,j,hF,hj,hl,hr,hv⟩|⟨hoc,q,j,k,hF,hG,hj,hk,hl,hr,hv⟩ <;>
    rcases hrow' with ⟨hoc',hl',hr',hv',he'⟩|⟨hoc',hF',hv',hl',hr'⟩|⟨hoc',j',hF',hj',hl',hr',hv'⟩|⟨hoc',q',j',k',hF',hG',hj',hk',hl',hr',hv'⟩
  all_goals try
    first
    | rcases hoc with h|h <;> rcases hoc' with h'|h'|h'|h' <;>
      have hh:=(num_tag_eq A P _ _).mp (h.symm.trans h') <;> omega
    | rcases hoc with h|h|h|h <;>
      have hh:=(num_tag_eq A P _ _).mp (h.symm.trans hoc') <;> omega
    | rcases hoc' with h|h|h|h <;>
      have hh:=(num_tag_eq A P _ _).mp (hoc.symm.trans h) <;> omega
    | rcases hoc with h|h <;> have hh:=(num_tag_eq A P _ _).mp (h.symm.trans hoc') <;> omega
    | rcases hoc' with h|h <;> have hh:=(num_tag_eq A P _ _).mp (hoc.symm.trans h) <;> omega
    | have hh:=(num_tag_eq A P _ _).mp (hoc.symm.trans hoc') ; omega
  all_goals try exact ⟨he.trans he'.symm,rfl,hl.trans hl'.symm,hr.trans hr'.symm,hv.trans hv'.symm⟩
  all_goals try
    obtain ⟨hvEq,he⟩:=nat_field_unique A P w b p v v' r s hF hF'
    exact ⟨he,rfl,hl.trans hl'.symm,hr.trans hr'.symm,hvEq⟩
  all_goals try
    obtain ⟨hjEq,he⟩:=nat_field_unique A P w b p j j' r s hF hF'
    subst j'
    exact ⟨he,rfl,hl.trans hl'.symm,hr.trans hr'.symm,hv.trans hv'.symm⟩
  all_goals try
    obtain ⟨hjEq,hqEq⟩:=nat_field_unique A P w b p j j' q q' hF hF'
    subst j';subst q'
    obtain ⟨hkEq,he⟩:=nat_field_unique A P w b q k k' r s hG hG'
    subst k'
    exact ⟨he,rfl,hl.trans hl'.symm,hr.trans hr'.symm,hv.trans hv'.symm⟩
  all_goals
    rcases hoc with h|h|h|h <;> rcases hoc' with h'|h' <;>
      have hh:=(num_tag_eq A P _ _).mp (h.symm.trans h') <;> omega

theorem row_step_unique (w b i u r o l rr v s o' l' rr' v':A.α)
    (h:RowStep A P w b i u r o l rr v)
    (h':RowStep A P w b i u s o' l' rr' v'):
    r=s∧o=o'∧l=l'∧rr=rr'∧v=v':=by
  rcases h with h|⟨h,hr,ho,hl,hR,hv⟩ <;> rcases h' with h'|⟨h',hs,ho',hl',hR',hv'⟩
  · exact arena_row_unique A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h'
  · exact False.elim (h' ⟨r,o,l,rr,v,h⟩)
  · exact False.elim (h ⟨s,o',l',rr',v',h'⟩)
  · exact ⟨hr.trans hs.symm,ho.trans ho'.symm,hl.trans hl'.symm,hR.trans hR'.symm,hv.trans hv'.symm⟩

local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0

theorem history_unique (T U:RowHistory A)(w b u K:A.α)
    (hT:HistOK A P T w b u K)(hU:HistOK A P U w b u K):
    ∀i,leP A i K→curs A P T i=curs A P U i∧ops A P T i=ops A P U i∧
      lhs A P T i=lhs A P U i∧rhs A P T i=rhs A P U i∧vars A P T i=vars A P U i:=by
  let ρ:=compareEnv E K T.ca T.cc U.ca U.cc
  have hb:feval E (push A.zero ρ) equalPrefixD:=
    (equalPrefixD_internal E H _).mpr (fun _=>hT.1.trans hU.1.symm)
  have hs(i:A.α)(hi:feval E (push i ρ) equalPrefixD):
    feval E (push (A.succ i) ρ) equalPrefixD:=by
    apply (equalPrefixD_internal E H _).mpr
    intro hle
    have hlt:ltP A i K:=(succ_le_lt A C0 _ _).mp hle
    have he:curs A P T i=curs A P U i:=
      (equalPrefixD_internal E H _).mp hi (lt_le A _ _ hlt)
    have hh:=hT.2.2.2.2.2 i hlt
    rw [he] at hh
    exact (row_step_unique A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh (hU.2.2.2.2.2 i hlt)).1
  have hc(i:A.α)(hi:leP A i K):curs A P T i=curs A P U i:=
    (equalPrefixD_internal E H _).mp (I equalPrefixD ρ hb hs i) hi
  intro i hi
  rcases zero_or_succ A C0 i with rfl|⟨j,rfl⟩
  · exact ⟨hc _ hi,hT.2.1.trans hU.2.1.symm,hT.2.2.1.trans hU.2.2.1.symm,
      hT.2.2.2.1.trans hU.2.2.2.1.symm,hT.2.2.2.2.1.trans hU.2.2.2.2.1.symm⟩
  · have hj:ltP A j K:=(succ_le_lt A C0 _ _).mp hi
    have hh:=hT.2.2.2.2.2 j hj
    rw [hc j (lt_le A _ _ hj)] at hh
    exact row_step_unique A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh (hU.2.2.2.2.2 j hj)

#print axioms arena_row_unique
#print axioms row_step_unique
#print axioms history_unique
end ATG.PAResearch.R2609
