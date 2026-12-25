import PaperIIIHaltingArithmeticLower

namespace ATG.PaperIIIHalting
open ATG.GuardedResourcePrograms
open scoped Computability
noncomputable section

theorem joinedOracle_below_of_both (S:Set Nat) (g:Nat→.Nat)
    (hs:setOracle S ≤ᵀ g) (hh:haltingOracle ≤ᵀ g) : joinedOracle S ≤ᵀ g := by
  classical
  let O:OracleFamily:={g}
  have hsel:Rel O (fun n=>bit (n∈S)):=hs
  have hhalt:Rel O (fun n=>bit (n∈haltingSet)):=hh
  have harg:Rel O (fun n=>n.unpair.2):=rel_prim O (Primrec.snd.comp Primrec.unpair)
  have hc:Primrec (fun n:Nat=>bit (n.unpair.1=0)):=by
    apply (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 0)).of_eq
    intro n
    by_cases h:n.unpair.1=0 <;> simp [bit,h]
  have htag:=rel_prim O hc
  have hc' := rel_binary (rel_prim O (Primrec.const 1)) htag Primrec.nat_sub
  have hA := rel_binary htag (rel_comp hsel harg) Primrec.nat_mul
  have hB := rel_binary hc' (rel_comp hhalt harg) Primrec.nat_mul
  have htotal := rel_binary hA hB Primrec.nat_add
  have he : (fun n=>Part.some
      (bit (n.unpair.1=0)*bit (n.unpair.2∈S)+(1-bit (n.unpair.1=0))*bit (n.unpair.2∈haltingSet)))=
      joinedOracle S := by
    funext n
    by_cases h:n.unpair.1=0 <;> simp [joinedOracle,haltingOracle,setOracle,bit,h]
  exact he ▸ htotal

/-- Exact actual theorem-set degree of the compact isolated family:
the tagged selection/ordinary halting join, not just a sandwich. -/
theorem cantorFiber_exact_degree (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) (S:Set Nat) :
    (theoremOracle (cantorFiberTheory p q S) ≤ᵀ joinedOracle S) ∧
      (joinedOracle S ≤ᵀ theoremOracle (cantorFiberTheory p q S)) := by
  have h:=cantorFiber_degree_sandwich p q hpq S
  exact ⟨h.2,joinedOracle_below_of_both S _ h.1 (halting_D_turing_lower p q S)⟩

end
end ATG.PaperIIIHalting

#print axioms ATG.PaperIIIHalting.joinedOracle_below_of_both
#print axioms ATG.PaperIIIHalting.cantorFiber_exact_degree
