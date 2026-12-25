import PaperIISourcePackedWhole
/-! Concrete normalization of every actual bounded native search
Routine, with ordinary polynomial coefficient increase and exact
genuine raw output. The pre-flush configuration has both physically
detectable origin markers and finite contiguous allocation. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourcePackedTotal
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.Loader ATG.PaperII.SourceModel
open ATG.PaperII.SourceOutputRoutine ATG.PaperII.SourceSearchTwin
open ATG.PaperII.SourcePackedMachine ATG.PaperII.SourcePackedWhole
abbrev Bits := PaperI.Native.Bits

def source (P:Routine) : Spec := decode P.code P.legal

theorem source_code (P:Routine) : code (source P)=P.code := code_decode _ _

def roomBudget (P:Routine) (x:Bits) := (4*P.coeff+2)*(x.length+2)^P.degree
theorem room_bound (P:Routine) (x:Bits) : 4*firstTime P x+2≤roomBudget P x := by
  have h:= (firstTime_spec P x).1
  have he:1≤(x.length+2)^P.degree:=Nat.one_le_pow _ _ (by omega)
  unfold budget at h
  unfold roomBudget
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem source_actual (P:Routine) (x:Bits) (H t:Nat) (ht:t≤H) :
    src H (run (source P) x t)=sourceAt P x H t := by
  rw [src_run _ _ _ _ ht,source_code]
  rfl

theorem run_live (P:Routine) (x:Bits) (j:Nat) (hj:j<firstTime P x) :
    (run (source P) x j).s<(source P).q := by
  have h:=actual_live P x (budget P x) (firstTime_spec P x).1 j hj
  rw [←source_actual P x (budget P x) j (by have:=(firstTime_spec P x).1;omega)] at h
  exact h

theorem run_terminal (P:Routine) (x:Bits) :
    (source P).q≤(run (source P) x (firstTime P x)).s ∧
      (run (source P) x (firstTime P x)).o=value P x := by
  have h:=actual_stop P x (budget P x) (firstTime_spec P x).1
  have he:=source_actual P x (budget P x) (firstTime P x) (firstTime_spec P x).1
  rw [←he] at h
  exact ⟨h,congrArg Config.output he⟩

theorem preflush (P:Routine) (x:Bits) (T:Nat) (ht:2*firstTime P x+2≤T) :
    iterate (step .search (some (code (spec (source P)))) x)
      (initial .search (some (code (spec (source P)))) T) (1+4*firstTime P x)=
      phys (source P) T (run (source P) x (firstTime P x)) :=
  phys_run _ _ _ _ ht (fun j hj=>run_live P x j hj)

theorem final_at (P:Routine) (x:Bits) (T:Nat) (ht:2*firstTime P x+2≤T) :
    let c:=iterate (step .search (some (code (spec (source P)))) x)
      (initial .search (some (code (spec (source P)))) T) (4*firstTime P x+2)
    c.state=(code (spec (source P))).q ∧ c.output=value P x := by
  dsimp only
  rw [show 4*firstTime P x+2=(1+4*firstTime P x)+1 by omega,iterate,preflush P x T ht]
  let v:=run (source P) x (firstTime P x)
  have hv : Valid (source P) x (firstTime P x) v:=run_valid (source P) x (firstTime P x)
  -- flush only uses the all-index trit bounds, not a tighter horizon
  have hbig:Valid (source P) x T v:=
    ⟨hv.state,hv.input,by have:=hv.htime;omega,by have:=hv.ktime;omega,
      by have:=hv.mtime;omega,by have:=hv.ntime;omega,hv.hfront,hv.kfront,
      hv.fgood,hv.ggood,hv.fsupport,hv.gsupport,by have:=hv.out;omega⟩
  have he:=run_terminal P x
  have hh:=flush (source P) x T v hbig he.1
  exact ⟨hh.1,hh.2.trans he.2⟩

def normal (P:Routine) : Routine where
  code:=code (spec (source P))
  legal:=code_legal (spec (source P))
  coeff:=4*P.coeff+2
  degree:=P.degree
  stops:=by
    intro x
    let T:=roomBudget P x
    have hroom:4*firstTime P x+2≤T:=room_bound P x
    have h:=final_at P x T (by omega)
    have he:=frozen_iter (code (spec (source P))) x
      (initial .search (some (code (spec (source P)))) T) (4*firstTime P x+2)
      (T-(4*firstTime P x+2)) (Nat.le_of_eq h.1.symm)
    rw [show 4*firstTime P x+2+(T-(4*firstTime P x+2))=T by omega] at he
    change (code (spec (source P))).q≤(iterate (step .search (some (code (spec (source P)))) x)
      (initial .search (some (code (spec (source P)))) T) T).state
    rw [he,h.1]

theorem normal_value (P:Routine) (x:Bits) : value (normal P) x=value P x := by
  let T:=roomBudget P x
  have hroom:4*firstTime P x+2≤T:=room_bound P x
  have h:=final_at P x T (by omega)
  have ht:firstTime (normal P) x≤4*firstTime P x+2:=by
    by_contra hn
    have hh:=actual_live (normal P) x T (firstTime_spec (normal P) x).1 _ (by omega : 4*firstTime P x+2<firstTime (normal P) x)
    exact Nat.not_lt_of_ge (Nat.le_of_eq h.1.symm) hh
  have he:=frozen_iter (normal P).code x (initial .search (some (normal P).code) T)
    (firstTime (normal P) x) (4*firstTime P x+2-firstTime (normal P) x)
    (actual_stop (normal P) x T (firstTime_spec (normal P) x).1)
  rw [show firstTime (normal P) x+(4*firstTime P x+2-firstTime (normal P) x)=4*firstTime P x+2 by omega] at he
  exact (congrArg Config.output he).symm.trans h.2

#print axioms source_code
#print axioms room_bound
#print axioms source_actual
#print axioms run_live
#print axioms run_terminal
#print axioms preflush
#print axioms final_at
#print axioms normal_value
end ATG.PaperII.SourcePackedTotal
