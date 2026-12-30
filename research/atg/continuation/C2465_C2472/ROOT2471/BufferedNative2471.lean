import SearchShadowValue2463
import PaperIConventionalSimulation
import PaperIIPCMSearchDecode

/-! Actual fixed WRep search routine has a legal decision shadow with
an accepting first terminal record. Its third work tape contains the
literal marked word output, even after reducing the capacity horizon
to that first terminal time. -/
namespace ATG.PaperII.SearchShadow2463
open PaperI.Native Loader
open FairProducer (iterate iterate_chain pad_iterate pad)
open PCMClocked PCMEnum PCMKernelClosure
open StandardNativeDecision (lastState verdict_from_first)
open CanonicalRecords (records)
open ReverseClock1069 (native_first_of_reached actual_lastState)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem iterate_add2471 (f:Config→Config)(c:Config)(i j:Nat):
    iterate f c (i+j)=iterate f (iterate f c i) j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>simp [iterate,ih]

theorem iterate_fixed2471 (f:Config→Config)(c:Config)(h:f c=c)(t:Nat):
    iterate f c t=c:=by
  induction t with
  | zero=>rfl
  | succ t ih=>simp [iterate,ih,h]

theorem wrep_parse2471 {f:Word→Word}(r:Routine)(h:∀ x,searchValue r (mark x)=mark (f x)):
    ∃ C:Code,parseMarked .search r.code=some C ∧ Legal .search C:=by
  cases he:parseMarked .search r.code with
  | none=>
    have hh:=h []
    simp [searchValue,actualLast,he,mark] at hh
  | some C=>exact ⟨C,rfl,PCMSearchDecode.parsed_legal he⟩

theorem wrep_search_final2471 {f:Word→Word}(r:Routine)
    (hw:∀ x,searchValue r (mark x)=mark (f x))(C:Code)
    (hp:parseMarked .search r.code=some C)(F:Word):
    let T:=(F.length+2)^r.degree
    let c:=iterate (step .search (some C) F) (initial .search (some C) T) T
    c.state=C.q ∧ c.output=mark (f F) :=by
  dsimp only
  let T:=(F.length+2)^r.degree
  let c:=iterate (step .search (some C) F) (initial .search (some C) T) T
  have hLast:actualLast .search r.code (mark F) r.degree=some (C,c):=by
    unfold actualLast
    rw [hp,unmark_mark]
    simp only [Bind.bind,Option.bind]
    unfold c T
    rw [iterate_chain]
  have he:=hw F
  rw [searchValue,hLast] at he
  by_cases ha:c.state=C.q
  · simp only [ha,beq_self_eq_true,if_true] at he
    exact ⟨ha,he⟩
  · have hb:(c.state==C.q)=false:=by simpa using ha
    simp [hb,mark] at he

/-- The actual fixed search routine's first accepting decision-shadow
record, with its output carried in the third tape. Time t is paid by its
original fixed exterior degree. -/
theorem wrep_shadow_first2471 {f:Word→Word}(r:Routine)
    (hw:∀ x,searchValue r (mark x)=mark (f x))(C:Code)
    (hp:parseMarked .search r.code=some C)(hC:Legal .search C)(F:Word):
    ∃ (t:Nat) (c:Config),t≤(F.length+2)^r.degree ∧
      firstTerminalRows .decision (shadowCode C) F t (records (shadowCode C) F t) ∧
      (records (shadowCode C) F t).getD t (initial .decision (some (shadowCode C)) t)=shadowConfig t c ∧
      c.state=C.q ∧ c.output=mark (f F) :=by
  let D:=shadowCode C
  let T:=(F.length+2)^r.degree
  let a:=iterate (step .search (some C) F) (initial .search (some C) T) T
  have ⟨ha,ho⟩:=wrep_search_final2471 r hw C hp F
  have hD:Legal .decision D:=shadowCode_legal C hC
  have hShadow: (iterate (step .decision (some D) F) (initial .decision (some D) T) T).state=D.q:=by
    rw [shadow_run C F T T hC le_rfl]
    exact ha
  obtain ⟨t,b,hfirst,hstate,hv⟩:=native_first_of_reached D F r.degree T hD (by rfl) .accept hShadow
  have hb:b=true:=hv.mpr rfl
  subst b
  have hd:0<r.degree:=by unfold Routine.degree; omega
  obtain ⟨W,hTerm⟩:=(verdict_from_first D r.degree F t true hD hd hfirst hstate).1
  have ht:t≤T:=((term_clock_exact _ _ _ _ _).mp ⟨W,hTerm⟩).2.2
  let c:=iterate (step .search (some C) F) (initial .search (some C) t) t
  have hz:(records D F t).getD t (initial .decision (some D) t)=shadowConfig t c:=by
    unfold records
    rw [←iterate_chain,shadow_run C F t t hC le_rfl]
  have hcs:c.state=C.q:=by
    have hh:lastState D F t=(shadowConfig t c).state:=congrArg Config.state hz
    rw [hstate] at hh
    exact hh.symm
  have hpad:=pad_iterate .search C F t (T-t) t (serialize_exact _ _ hC) le_rfl
  rw [show t+(T-t)=T by omega] at hpad
  change iterate (step .search (some C) F) (initial .search (some C) T) t=pad c (T-t) at hpad
  have hfreeze:step .search (some C) F (pad c (T-t))=pad c (T-t):=
    terminal_frozen (by change C.q≤c.state; omega)
  have hEq:a=pad c (T-t):=by
    unfold a
    conv_lhs => arg 3; rw [show T=t+(T-t) by omega]
    rw [iterate_add2471,hpad,iterate_fixed2471 _ _ hfreeze]
  have hout:c.output=mark (f F):=by
    change a.output=mark (f F) at ho
    rw [hEq] at ho
    exact ho
  exact ⟨t,c,ht,hTerm.2.1,hz,hcs,hout⟩

#print axioms wrep_parse2471
#print axioms wrep_search_final2471
#print axioms wrep_shadow_first2471
end
end ATG.PaperII.SearchShadow2463
