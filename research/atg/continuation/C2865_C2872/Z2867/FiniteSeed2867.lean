import RejectDAG2867
namespace Z2867
open ATG.PaperII PaperI.PrefixCNF

theorem seed_agree (n:Nat)(u v:Nat→Bool)(gs:List Gate)(hg:WellDAG n gs)
    (h:∀j<n,u j=v j):
    ∀j<n+gs.length,evalDAG n u gs j=evalDAG n v gs j:=by
  induction gs generalizing n u v with
  | nil=>simpa [evalDAG] using h
  | cons g gs ih=>
    change (∀i∈g.inputs,i<n)∧WellDAG (n+1) gs at hg
    have hv:g.value u=g.value v:=value_congr _ _ _ (fun i hi=>h i (hg.1 i hi))
    intro j hj
    rw [evalDAG,evalDAG]
    apply ih (n+1) _ _ hg.2
    · intro i hi
      by_cases he:i=n
      · subst i;simp [update,hv]
      · simp [update,he,h i (by omega)]
    · simp at hj;omega

def seedVal {n:Nat}(s:Fin n→Bool)(j:Nat):Bool:=
  if h:j<n then s ⟨j,h⟩ else false

theorem rejecting_seed_raw (n:Nat)(gs:List Gate)(out:Nat)(h:WellDAG n gs)
    (ho:out<n+gs.length):
    (∃ w:Word,RawParser.verify (encodeCNF (rejectCNF n gs out)) (PaperI.Native.mark w)=true) ↔
      ∃s:Fin n→Bool,evalDAG n (seedVal s) gs out=false:=by
  rw [reject_raw_exact _ _ _ h]
  constructor
  · rintro ⟨u,hu⟩
    let s:Fin n→Bool:=fun j=>u j
    refine ⟨s,?_⟩
    have he:=seed_agree n u (seedVal s) gs h (fun j hj=>by simp [seedVal,s,hj]) out ho
    rw [←he];exact hu
  · rintro ⟨s,hs⟩
    exact ⟨seedVal s,hs⟩

-- If the actual raw rejection CNF has no verifying marked word,
-- every finite seed is accepted. Converse exact, not a gap assumption.
theorem perfect_accept_raw (n:Nat)(gs:List Gate)(out:Nat)(h:WellDAG n gs)
    (ho:out<n+gs.length):
    (∀ w:Word,RawParser.verify (encodeCNF (rejectCNF n gs out)) (PaperI.Native.mark w)=false) ↔
      ∀s:Fin n→Bool,evalDAG n (seedVal s) gs out=true:=by
  have hx:=rejecting_seed_raw n gs out h ho
  constructor
  · intro hn s
    cases he:evalDAG n (seedVal s) gs out
    · obtain ⟨w,hw⟩:=hx.mpr ⟨s,he⟩
      rw [hn w] at hw;contradiction
    · rfl
  · intro ha w
    cases hw:RawParser.verify (encodeCNF (rejectCNF n gs out)) (PaperI.Native.mark w)
    · rfl
    · obtain ⟨s,hs⟩:=hx.mp ⟨w,hw⟩
      rw [ha s] at hs;contradiction

#print axioms seed_agree
#print axioms rejecting_seed_raw
#print axioms perfect_accept_raw
end Z2867
