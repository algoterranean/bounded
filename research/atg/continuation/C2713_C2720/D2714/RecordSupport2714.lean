import Std
namespace D2714
structure State where
  rank : Nat
  last : Nat

def selected (ok:Nat→Bool)(base ratio:Nat→Nat)(s:State)(t:Nat):Bool :=
  ok t && decide (s.last<base t) && decide (s.rank+1≤ratio t)

def step (ok:Nat→Bool)(base ratio:Nat→Nat)(s:State)(t:Nat):State :=
  if selected ok base ratio s t then ⟨s.rank+1,base t⟩ else s

def run (ok:Nat→Bool)(base ratio:Nat→Nat):Nat→State
  | 0=>⟨0,0⟩
  | n+1=>step ok base ratio (run ok base ratio n) n

theorem selected_constraints {ok base ratio s t}
    (h:selected ok base ratio s t=true):
    ok t=true ∧ s.last<base t ∧ s.rank+1≤ratio t:=by
  have hh:(ok t=true ∧ s.last<base t) ∧ s.rank+1≤ratio t:=by simpa [selected,Bool.and_eq_true] using h
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem selected_progress {ok base ratio s t}
    (h:selected ok base ratio s t=true):
    (step ok base ratio s t).rank=s.rank+1 ∧
    s.last<(step ok base ratio s t).last ∧
    (step ok base ratio s t).rank≤ratio t:=by
  obtain ⟨_,ha,hb⟩:=selected_constraints h
  simp [step,h,ha,hb]

theorem step_mono (ok base ratio s t):
    s.rank≤(step ok base ratio s t).rank ∧ s.last≤(step ok base ratio s t).last:=by
  cases he:selected ok base ratio s t with
  | false=>simp [step,he]
  | true=>have h:=selected_progress he;omega

theorem run_mono (ok base ratio l j)(h:l≤j):
    (run ok base ratio l).rank≤(run ok base ratio j).rank ∧
    (run ok base ratio l).last≤(run ok base ratio j).last:=by
  induction j with
  | zero=>
    have hl:l=0:=by omega
    rw [hl]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ j ih=>
    by_cases he:l=j+1
    · subst l;simp
    · have h0:=ih (by omega)
      have h1:=step_mono ok base ratio (run ok base ratio j) j
      change _≤(step ok base ratio (run ok base ratio j) j).rank ∧ _≤(step ok base ratio (run ok base ratio j) j).last
      omega

theorem no_hit_const (ok base ratio n k)
    (h:∀ i,i<k→selected ok base ratio (run ok base ratio (n+i)) (n+i)=false):
    run ok base ratio (n+k)=run ok base ratio n:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have hk:=h k (by omega)
    have hd:=ih (fun i hi=>h i (by omega))
    rw [show n+(k+1)=n+k+1 by omega,run,step,hk]
    simp [hd]

-- Cofinal candidate pairs defeat any proposed terminal inactive suffix.
theorem cofinal_hits (ok base ratio)
    (cofinal:∀ t R B,∃ j≥t,ok j=true ∧ R≤ratio j ∧ B<base j):
    ∀ n,∃ j≥n,selected ok base ratio (run ok base ratio j) j=true:=by
  intro n
  by_cases Hex:∃ j≥n,selected ok base ratio (run ok base ratio j) j=true
  · exact Hex
  · obtain ⟨j,hj,hok,hr,hb⟩:=cofinal n ((run ok base ratio n).rank+1) ((run ok base ratio n).last)
    have hc:=no_hit_const ok base ratio n (j-n) (fun i _=>by
      cases e:selected ok base ratio (run ok base ratio (n+i)) (n+i)
      · rfl
      · exact False.elim (Hex ⟨n+i,by omega,e⟩))
    rw [show n+(j-n)=j by omega] at hc
    have hh:selected ok base ratio (run ok base ratio j) j=true:=by rw [hc];simp [selected,hok,hr,hb]
    exact False.elim (Hex ⟨j,hj,hh⟩)

#print axioms selected_constraints
#print axioms selected_progress
#print axioms step_mono
#print axioms run_mono
#print axioms no_hit_const
#print axioms cofinal_hits
end D2714
