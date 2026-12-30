import Std
namespace CensusSupportGap2710

/-- Finite orbit barrier. A missed active point cannot have a bounded next
marked point (by saturation of one fixed scanner); if every missed point
had a next active point in the scanned window, misses would be unbounded. -/
theorem orbit_gap
    (A M:Nat→Prop)(width:Nat→Nat)(K:Nat)
    (hstart:A 0 ∧ ¬M 0)
    (eventual:∀ k≥K,A k→M k)
    (noMark:∀ k,A k→¬M k→∀ j,k<j→j≤k+width k→¬M j) :
    ∃ k, A k ∧ ¬M k ∧ ∀ j,k<j→j≤k+width k→¬A j := by
  classical
  by_cases h:∃ k,A k ∧ ¬M k ∧ ∀ j,k<j→j≤k+width k→¬A j
  · exact h
  · have step : ∀ k, A k→¬M k→∃ j,k<j∧ A j ∧ ¬M j := by
      intro k ha hm
      by_cases he:∃ j,k<j ∧ j≤k+width k ∧ A j
      · obtain ⟨j,hj,hb,haj⟩:=he
        exact ⟨j,hj,haj,noMark k ha hm j hj hb⟩
      · exact False.elim (h ⟨k,ha,hm,fun j hj hb haj=>he ⟨j,hj,hb,haj⟩⟩)
    have unbounded : ∀ n,∃ k,n≤k ∧ A k ∧ ¬M k := by
      intro n
      induction n with
      | zero=>exact ⟨0,Nat.le_refl _,hstart.1,hstart.2⟩
      | succ n ih=>
        obtain ⟨k,hk,ha,hm⟩:=ih
        by_cases hl:n+1≤k
        · exact ⟨k,hl,ha,hm⟩
        · obtain ⟨j,hj,haj,hmj⟩:=step k ha hm
          exact ⟨j,by omega,haj,hmj⟩
    obtain ⟨k,hk,ha,hm⟩:=unbounded K
    exact False.elim (hm (eventual k hk ha))

/-- The scanner's saturation cutoff is global in padded seed t; if
base(m) already exceeds cutoff and t grows along the orbit, every
later missed active point excludes all scan-visible marked points. -/
theorem uniform_gap
    (t:Nat→Nat→Nat)(A M:Nat→Nat→Prop)(width:Nat→Nat→Nat)
    (T m K:Nat)
    (hbase:T≤t m 0)(mono:∀ k,t m 0≤t m k)
    (start:A m 0 ∧ ¬M m 0)
    (eventual:∀ k≥K,A m k→M m k)
    (scanner:∀ m k,T≤t m k→A m k→¬M m k→
      ∀ j,k<j→j≤k+width m k→¬M m j):
    ∃ k,A m k ∧ ¬M m k ∧ ∀ j,k<j→j≤k+width m k→¬A m j :=
  orbit_gap (A m) (M m) (width m) K start eventual
    (fun k=>scanner m k (Nat.le_trans hbase (mono k)))

/-- If each fixed positive original seed has its own eventual saturation
cutoff, one cofinally active polynomial supplier is impossible on an
infinite sequence of missed base seeds. -/
theorem no_total_support_miss
    (A M:Nat→Prop)(width:Nat→Nat)(K:Nat)
    (start:A 0∧¬M 0)(eventual:∀ k≥K,A k→M k)
    (allActive:∀ k,A k)(positive:∀ k,0<width k)
    (noMark:∀ k,A k→¬M k→∀ j,k<j→j≤k+width k→¬M j) : False := by
  obtain ⟨k,_,_,h⟩:=orbit_gap A M width K start eventual noMark
  exact h (k+1) (by omega) (by have := positive k;omega) (allActive (k+1))

#print axioms orbit_gap
#print axioms uniform_gap
#print axioms no_total_support_miss
end CensusSupportGap2710
