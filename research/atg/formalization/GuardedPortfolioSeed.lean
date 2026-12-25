import GuardedPortfolioLower

namespace ATG.GuardedResourcePrograms
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.CoordinateResourcePrograms ATGPaperIIIModSyntax ATGPaperIIIModTheory
noncomputable section

def programAt (j : Nat) : GProgram := (Encodable.decode (α:=GProgram) j).getD .empty

theorem programAt_complete (t : GProgram) : programAt (Encodable.encode t)=t := by
  simp [programAt,Encodable.encodek]

/-- One actual U-large common-avoidance seed at the exponential host scale.
The coordinate parameter is t=i+1, not the giant host. This avoids assuming
that the previously chosen nonprincipal U contains a sparse subset of hosts. -/
theorem guarded_common_seed (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (C A B L : Nat) (hA : 1≤A) (hAB : A<B) (hBL : B<L) (H : Nat→Nat)
    (hH : ∀ t,1≤t→H (2^(t^L))≤2^(C*t^A)) :
    ∃ X : Nat→List Bool,
      (∀ i,(X i).length≤2^((i+1)^L)+2) ∧
      (∀ᶠ i in (U : Filter Nat),(X i).length=2^((i+1)^B)+q) ∧
      ∀ g : GProgram, ∀ᶠ i in (U : Filter Nat),
        ¬ ModLocal q (2^((i+1)^B)+q) (trim (X i))
          (getS (run p H (2^((i+1)^L)) (X i) g)) := by
  classical
  let R (j i : Nat) (X : List Bool) :=
    X.length≤2^((i+1)^L)+2 ∧ X.length=2^((i+1)^B)+q ∧
      ¬ ModLocal q (2^((i+1)^B)+q) (trim X)
        (getS (run p H (2^((i+1)^L)) X (programAt j)))
  have h' : ∀ k, ∀ᶠ i in (U : Filter Nat), ∃ X,∀ j<k,R j i X := by
    intro k
    obtain ⟨t₀,ht₀⟩ := finite_guarded_portfolio_avoidance p q hpq C A B L hA hAB hBL H hH
      (fun j : Fin k=>programAt j.val)
    exact (eventually_above (max (max t₀ 2) (q+1))).mono fun i hi=>by
      have hti : t₀ ≤ i + 1 := by omega
      obtain ⟨X,hX,hfail⟩ := ht₀ (i+1) hti
      have hlen : 2^((i+1)^B)+q≤2^((i+1)^L)+2 := by
        have h := ATG.GuardedRationalScales.target_guard (b:=1) (e:=1) (B:=B) (L:=L) (t:=i+1) (q:=q)
          (by omega) hBL (by simpa using hBL) (by omega) (by omega) (by omega)
        exact h.1.trans (by omega)
      refine ⟨X,fun j hj=>⟨hX ▸ hlen,hX,?_⟩⟩
      exact hfail ⟨j,hj⟩
  obtain ⟨X,hX⟩ := ATG.CoordinateSelector.common_avoidance R h'
  let Y (i : Nat) := if (X i).length≤2^((i+1)^L)+2 then X i else []
  refine ⟨Y,fun i=>by unfold Y; split <;> simp_all,?_,?_⟩
  · exact (hX 0).mono fun i hi=>by
      have he : Y i=X i := if_pos hi.1
      rw [he]
      exact hi.2.1
  · intro g
    exact (hX (Encodable.encode g)).mono fun i hi=>by
      have he : Y i=X i := if_pos hi.1
      rw [he,←programAt_complete g]
      exact hi.2.2

#print axioms guarded_common_seed
end
end ATG.GuardedResourcePrograms
