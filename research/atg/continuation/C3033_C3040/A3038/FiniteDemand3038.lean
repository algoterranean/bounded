import Reflection3030
namespace A3038
open A3006 A3022 A3030
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinarySourceTerms1071 ATG.PaperII.BinarySourceInduction1071
open ATG.PaperII.FullBoundedTransfer2446
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
noncomputable section
local notation "Bits" => PaperI.Native.Bits
set_option maxHeartbeats 1500000

/-- Fixed ordinary unary packed argument and output; n-ary tasks are
    represented by ordinary FP tuple coding. Actual relation is formed. -/
structure Spec where
  bound:Term 1
  test:OpenFormula 2
  total:∀ x:Nat,∃ y:Nat,y≤evalTerm bound (fun _=>x) ∧ standardEval (push y (fun _=>x)) test

def valid (s:Spec)(x y:Nat):Prop:=
  y≤evalTerm s.bound (fun _=>x) ∧ standardEval (push y (fun _=>x)) s.test

abbrev Family := Spec→Nat→Nat
def ValidFamily (S:Family):Prop:=∀ s x,valid s x (S s x)

abbrev HFamily (U:Large Bits)(g:Nat→Routine):=Spec→BCar U g→BCar U g
def HValid (U:Large Bits)(g:Nat→Routine)(H:HFamily U g):Prop:=
  ∀ s x,U.mem (fun a=>valid s (bchoose x a) (bchoose (H s x) a))

theorem reflected_valid_output (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C)
    (s:Spec)(x:BCar U g):∃ y:BCar U g,U.mem (fun a=>valid s (bchoose x a) (bchoose y a)):=by
  let r:Fin 1→Bits→Nat:=fun _=>bchoose x
  have hr:∀ j,BRep U g (r j):=fun _=>bchoose_rep x
  have ht:=strict_tfnp U g C hs s.bound s.test
  have hp:∀ a:Args 1,∃ w:Nat,w≤evalTerm s.bound a ∧ standardEval (push w a) s.test:=by
    intro a
    have he:a=(fun _=>a 0):=by funext j;fin_cases j;rfl
    rw [he]
    exact s.total (a 0)
  obtain ⟨Y,hY,hT⟩:=(some_sem (model U g C) _ _ _).mp (ht hp (benv U g C r hr))
  refine ⟨Y,?_⟩
  rw [←bchoose_eq Y] at hY hT
  rw [←rpush_env] at hT
  have hB:=(full_bound_coord U g C s.bound r hr (bchoose Y) (bchoose_rep Y)).mp hY
  have hP:=(open_coord_std U g C s.test _ _).mp hT
  apply U.mono _ (U.inter hB hP)
  intro a ha
  exact ⟨ha.1,(standard_open s.test _).mp (by simpa only [rpush_at] using ha.2)⟩

theorem actual_selector_exists (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C):
    ∃ H:HFamily U g,HValid U g H:=by
  let H:HFamily U g:=fun s x=>Classical.choose (reflected_valid_output U g C hs s x)
  exact ⟨H,fun s x=>Classical.choose_spec (reflected_valid_output U g C hs s x)⟩

abbrev Key (U:Large Bits)(g:Nat→Routine):=Spec×BCar U g

def demandsAt (U:Large Bits)(g:Nat→Routine)(H:HFamily U g)(a:Bits)(ds:List (Key U g))(S:Family):Prop:=
  ∀ k∈ds,S k.1 (bchoose k.2 a)=bchoose (H k.1 k.2) a

theorem pair_coherent (U:Large Bits)(g:Nat→Routine)(H:HFamily U g)(k l:Key U g):
    U.mem (fun a=>k.1=l.1→bchoose k.2 a=bchoose l.2 a→
      bchoose (H k.1 k.2) a=bchoose (H l.1 l.2) a):=by
  classical
  obtain ⟨s,x⟩:=k
  obtain ⟨t,y⟩:=l
  by_cases h:s=t
  · subst t
    by_cases hh:x=y
    · subst y
      exact U.mono (fun a _ _ _=>rfl) U.whole
    · have hN:¬EqU U (bchoose x) (bchoose y):=by
        intro he
        apply hh
        rw [←bchoose_eq x,←bchoose_eq y]
        exact (bqrep_eq _ _ _ _).mpr he
      exact U.mono (fun a ha _ he=>False.elim (ha he)) (large_not hN)
  · exact U.mono (fun a _ he _=>False.elim (h he)) U.whole

theorem finite_demands_realizable (U:Large Bits)(g:Nat→Routine)(H:HFamily U g)(hH:HValid U g H)
    (ds:List (Key U g)):
    U.mem (fun a=>∃ S:Family,ValidFamily S ∧ demandsAt U g H a ds S):=by
  have hv:=U.all_list ds (fun k a=>valid k.1 (bchoose k.2 a) (bchoose (H k.1 k.2) a))
    (fun k _=>hH k.1 k.2)
  have hc:=U.all_list ds (fun k a=>∀ l∈ds,k.1=l.1→bchoose k.2 a=bchoose l.2 a→
    bchoose (H k.1 k.2) a=bchoose (H l.1 l.2) a)
    (fun k _=>U.all_list ds _ (fun l _=>pair_coherent U g H k l))
  apply U.mono _ (U.inter hv hc)
  intro a ha
  classical
  have he:∀ s x,∃ y:Nat,valid s x y ∧
    ∀ k∈ds,k.1=s→bchoose k.2 a=x→y=bchoose (H k.1 k.2) a:=by
    intro s x
    by_cases ex:∃ k∈ds,k.1=s ∧ bchoose k.2 a=x
    · obtain ⟨k,hk,hks,hkx⟩:=ex
      refine ⟨bchoose (H k.1 k.2) a,?_,?_⟩
      · rw [←hks,←hkx]
        exact ha.1 k hk
      · intro l hl hls hlx
        exact ha.2 k hk l hl (hks.trans hls.symm) (hkx.trans hlx.symm)
    · obtain ⟨y,hy⟩:=s.total x
      exact ⟨y,hy,fun k hk hks hkx=>False.elim (ex ⟨k,hk,hks,hkx⟩)⟩
  let S:Family:=fun s x=>Classical.choose (he s x)
  exact ⟨S,fun s x=>(Classical.choose_spec (he s x)).1,
    fun k hk=>(Classical.choose_spec (he k.1 (bchoose k.2 a))).2 k hk rfl rfl⟩

#print axioms reflected_valid_output
#print axioms actual_selector_exists
#print axioms pair_coherent
#print axioms finite_demands_realizable
end
end A3038
