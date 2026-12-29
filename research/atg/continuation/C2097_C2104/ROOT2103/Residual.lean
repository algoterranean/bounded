import Std
namespace ROOT2103

theorem reachable_second_or_complete (T E H : Prop)
    (progress : T → E ∨ H) (winner : ¬H) : T → E := by
  intro t
  rcases progress t with e | h
  · exact e
  · exact False.elim (winner h)

theorem existential_truth_choice {α : Type} (pre sat : α → Prop)
    (arrive : ∃ x, pre x) (P : Prop)
    (hp : P ↔ ∃ x, pre x ∧ sat x) (b : Bool)
    (matchBit : b = true ↔ P) :
    ∃ x, pre x ∧ (sat x ↔ b = true) := by
  cases b
  · obtain ⟨x, hx⟩ := arrive
    refine ⟨x, hx, ?_⟩
    constructor
    · intro h
      exact matchBit.mpr (hp.mpr ⟨x,hx,h⟩)
    · intro h
      contradiction
  · obtain ⟨x,hx,hs⟩ := hp.mp (matchBit.mp rfl)
    exact ⟨x,hx,⟨fun _ => rfl,fun _ => hs⟩⟩

theorem true_local {W : Type} (val : W → Prop) (submitted : W) (b : Bool)
    (truth : b = true ↔ ∃ v, val v) :
    (if b then ∃ v, val v else ¬val submitted) := by
  cases b
  · simp
    intro hs
    have h := truth.mpr ⟨submitted, hs⟩
    contradiction
  · exact truth.mp rfl

theorem negative_local_failure (valid : Prop) (h : ¬¬valid) : valid :=
  Classical.byContradiction h

inductive Path {S : Type} (step : S → S → Prop) : Nat → S → S → Prop
 | nil (s) : Path step 0 s s
 | cons {n u v w} : step u v → Path step n v w → Path step (n+1) u w

theorem escape_or_complete {S : Type} (step : S → S → Prop) (bad : S → Prop)
    (next : ∀ s, ¬bad s → ∃ t, step s t) :
    ∀ n s, (∃ t, Path step n s t) ∨
       (∃ k t, k<n ∧ Path step k s t ∧ bad t) := by
  intro n
  induction n with
  | zero =>
    intro s; exact Or.inl ⟨s, Path.nil s⟩
  | succ n ih =>
    intro s
    by_cases hb : bad s
    · exact Or.inr ⟨0,s,by omega,Path.nil s,hb⟩
    · obtain ⟨t,hst⟩ := next s hb
      rcases ih t with ⟨u,hu⟩ | ⟨k,u,hk,hu,hbad⟩
      · exact Or.inl ⟨u,Path.cons hst hu⟩
      · exact Or.inr ⟨k+1,u,by omega,Path.cons hst hu,hbad⟩

theorem third_distinct {Raw : Type} (a b c : Raw) (unknown : Raw → Prop)
    (ha : unknown a) (hb : unknown b) (hc : unknown c)
    (hab : a≠b) (hca : c≠a) (hcb : c≠b) :
    ∃ p q r : Raw, unknown p ∧ unknown q ∧ unknown r ∧ p≠q ∧ r≠p ∧ r≠q :=
  ⟨a,b,c,ha,hb,hc,hab,hca,hcb⟩

-- Eligible mass T and P⊆T, integer count version of correlation formula.
theorem matching_mass (t p t1 p1 eps : Nat)
    (hp : p≤t) (hp1 : p1≤t1) (ht1 : t1≤t)
    (hsubset : t1-p1≤t-p)
    (ht : 2*t1≤t+eps) (hp' : p≤2*p1+eps) :
    t ≤ 2*(p1 + (t-p-(t1-p1)))+3*eps := by omega

theorem two_phase_mass (eligible stage1 stage2 err1 err2 : Nat)
    (h1 : eligible≤2*stage1+err1)
    (h2 : stage1≤2*stage2+err2) :
    eligible≤4*stage2+err1+2*err2 := by omega

#print axioms reachable_second_or_complete
#print axioms existential_truth_choice
#print axioms true_local
#print axioms negative_local_failure
#print axioms escape_or_complete
#print axioms third_distinct
#print axioms matching_mass
#print axioms two_phase_mass
end ROOT2103
