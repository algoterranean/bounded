import PaperIIPCMRawFrameRegenerate
set_option maxHeartbeats 650000
namespace ATG.PaperII.PCMRawFrameHorizon
open PaperI.Native Loader Comparator FiniteList SourceModel
open FairProducer (iterate iterate_chain pad pad_iterate rep_cat)
open DynamicStages SourceStageAdequacy
open PCMRawFrameCleanupPath (blank blank_initial)
open PCMClockSplice (zeroTape)

def rowAt (C:Code)(F:Word)(T t:Nat):Config:=
  iterate (step .decision (some C) F) (initial .decision (some C) T) t

theorem map_pad_inj (a b:List (List Nat))(e:Nat)
    (h:a.map (fun w=>w++List.replicate e 0)=b.map (fun w=>w++List.replicate e 0)):a=b:=by
  induction a generalizing b with
  | nil=>cases b<;>simp_all
  | cons w ws ih=>
    cases b with
    | nil=>simp at h
    | cons v vs=>
      simp only [List.map_cons,List.cons.injEq] at h
      exact congrArg₂ List.cons (List.append_cancel_right h.1) (ih _ h.2)

theorem pad_inj (a b:Config)(e:Nat)(h:pad a e=pad b e):a=b:=by
  cases a;cases b
  simp only [pad,Config.mk.injEq] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2.1,map_pad_inj _ _ e h.2.2.2.1,h.2.2.2.2⟩

theorem pad_blank (T s e:Nat):
    pad (blank T s) e=blank (T+e) s:=by
  simp [pad,blank,PCMDecisionFull.cfg,zeroTape,rep_cat,show T+1+e=T+e+1 by omega]

theorem horizon_pad (C:Code)(F:Word)(T S t:Nat)(hc:Legal .decision C)
    (hT:t≤T)(hS:t≤S):
    pad (rowAt C F T t) (max T S-T)=pad (rowAt C F S t) (max T S-S):=by
  have h1:=pad_iterate .decision C F T (max T S-T) t (serialize_exact _ _ hc) hT
  have h2:=pad_iterate .decision C F S (max T S-S) t (serialize_exact _ _ hc) hS
  rw [show T+(max T S-T)=max T S by omega] at h1
  rw [show S+(max T S-S)=max T S by omega] at h2
  exact h1.symm.trans h2

theorem horizon_state (C:Code)(F:Word)(T S t:Nat)(hc:Legal .decision C)
    (hT:t≤T)(hS:t≤S):
    (rowAt C F T t).state=(rowAt C F S t).state:=by
  have h:=congrArg Config.state (horizon_pad C F T S t hc hT hS)
  exact h

theorem horizon_blank (C:Code)(F:Word)(T S t s:Nat)(hc:Legal .decision C)
    (hT:t≤T)(hS:t≤S)(hb:rowAt C F S t=blank S s):
    rowAt C F T t=blank T s:=by
  have h:=horizon_pad C F T S t hc hT hS
  rw [hb,pad_blank,show S+(max T S-S)=max T S by omega] at h
  have hB:pad (blank T s) (max T S-T)=blank (max T S) s:=by rw [pad_blank,show T+(max T S-T)=max T S by omega]
  exact pad_inj _ _ _ (h.trans hB.symm)

theorem horizon_runs (C:Code)(F:Word)(T S t:Nat)(hc:Legal .decision C)
    (hT:t≤T)(hS:t≤S)(hr:Runs C F (initial .decision (some C) S) t (rowAt C F S t)):
    Runs C F (initial .decision (some C) T) t (rowAt C F T t):=by
  refine ⟨?_,?_⟩
  · exact (iterate_chain _ _ _).symm
  · intro j hj
    unfold tr
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain]
    change (rowAt C F T j).state<C.q
    rw [horizon_state C F T S j hc (by omega) (by omega)]
    have h:=hr.2 j hj
    unfold tr at h
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain] at h
    exact h

theorem runs_row (C:Code)(F:Word)(T t:Nat)(z:Config)
    (hr:Runs C F (initial .decision (some C) T) t z):
    rowAt C F T t=z:=by
  unfold rowAt
  rw [iterate_chain];exact hr.1

theorem terminal_index (C:Code)(F:Word)(T M t:Nat)(z:Config)
    (ht:t≤M)(hz:C.q≤z.state)(hr:Runs C F (initial .decision (some C) T) t z):
    firstTerminal (step .decision (some C) F) C.q (initial .decision (some C) T) M=some t:=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨ht,?_,?_⟩
  · change C.q≤(rowAt C F T t).state
    rwa [runs_row _ _ _ _ _ hr]
  · intro j hj
    have h:=hr.2 j hj
    unfold tr at h
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain] at h
    exact h

#print axioms horizon_runs
#print axioms horizon_blank
#print axioms terminal_index
end ATG.PaperII.PCMRawFrameHorizon
