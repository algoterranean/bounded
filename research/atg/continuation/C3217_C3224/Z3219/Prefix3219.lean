import Std
namespace ATG.Prefix3219

/-- A maximally estimated child has true mass at least parent minus
  two error allowances, assuming both estimates within error. All
  masses are integer counts in a common fixed denominator. -/
theorem choose_prefix (p p0 p1 s0 s1 ε : Nat)
    (hm : 2*p≤p0+p1)
    (h0 : p0≤s0+ε ∧ s0≤p0+ε)
    (h1 : p1≤s1+ε ∧ s1≤p1+ε) :
    p≤(if s0≥s1 then p0 else p1)+2*ε := by
  by_cases h:s0≥s1 <;> simp [h] <;> omega

/-- Finite loss accumulation along an adaptive prefix path. -/
theorem prefix_budget (mass:Nat→Nat) (δ L:Nat)
    (hs:∀i,i<L→mass i≤mass (i+1)+δ):mass 0≤mass L+L*δ := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h:=ih (fun i hi=>hs i (by omega))
    have h' := hs L (by omega)
    rw [Nat.succ_mul]
    omega

theorem nonzero_endpoint (mass:Nat→Nat) (δ L total:Nat)
    (hs:∀i,i<L→mass i≤mass (i+1)+δ)
    (h0:δ*L<mass 0)(hfinal:mass L=0∨mass L=total) : mass L=total := by
  have he:=prefix_budget mass δ L hs
  rw [Nat.mul_comm L δ] at he
  exact hfinal.resolve_left (fun h=>by rw [h] at he;omega)

-- Exact object-predicate equivalence furnished by a deterministic
-- checker and genuine FP counterexample on each negative result.
theorem counterexample_bridge {A B:Type} (ok:A→Bool)(test:A→B→Bool)(bad:A→B)
    (sound:∀ a,ok a=true→∀ b,test a b=true)
    (counter:∀ a,ok a=false→test a (bad a)=false) (a:A) :
    ok a=true ↔ ∀ b,test a b=true := by
  constructor
  · exact sound a
  · intro h
    cases e:ok a
    · have h' := counter a e
      rw [h] at h';contradiction
    · rfl

-- A proof-carrying PIT verifier (∃ short proof), not a deterministic
-- proof finder: actual pointwise soundness and bounded witness are
-- exactly the two interfaces needed to transport completeness.
theorem carrier_bridge {F Q W R:Type} (Guard:F→Prop)(negative:F→Prop)
    (Eval:F→Q→R→Prop)(Bound:F→Q→W→Prop)(Proof:F→Q→W→Prop)
    (sound:∀ f q w,Proof f q w→∀ r,Eval f q r)
    (complete:∀ f q,(∀ r,Eval f q r)→∃ w,Bound f q w∧Proof f q w) :
    (∀ f,Guard f→negative f→∃ q,∀ r,Eval f q r) ↔
    (∀ f,Guard f→negative f→∃ q w,Bound f q w∧Proof f q w) := by
  constructor
  · intro h f hg hn
    obtain ⟨q,hq⟩:=h f hg hn
    obtain ⟨w,hw⟩:=complete f q hq
    exact ⟨q,w,hw⟩
  · intro h f hg hn
    obtain ⟨q,w,_,hw⟩:=h f hg hn
    exact ⟨q,sound f q w hw⟩

#print axioms choose_prefix
#print axioms prefix_budget
#print axioms nonzero_endpoint
#print axioms counterexample_bridge
#print axioms carrier_bridge
end ATG.Prefix3219
