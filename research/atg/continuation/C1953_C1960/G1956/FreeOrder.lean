import Std
namespace G1956

theorem repeated_pinned {I : Type} (pin : I → Bool) (v : I) (a b : Bool)
    (ha : a = pin v) (hb : b = pin v) : a = b := ha.trans hb.symm

theorem prefix_min_excludes {W P : Type} (Accept : W → Prop) (Earlier : W → W → Prop)
    (Reach Rejected : P → Prop) (w : W)
    (firstDiff : ∀ z, Accept z → Earlier z w → ∃ p, Reach p ∧ Rejected p)
    (exactReject : ∀ p, Rejected p → ¬Reach p) : ∀ z, Accept z → ¬Earlier z w := by
  intro z ha hl
  obtain ⟨p,hr,hj⟩ := firstDiff z ha hl
  exact exactReject p hj hr

theorem exact_terminal {W : Type} (Val Accept Clause Auth : W → Prop)
    (all : ∀ w, Accept w ∨ Clause w ∨ Auth w)
    (clauseFalse : ∀ w, Clause w → ¬Val w)
    (w : W) (hv : Val w) (hn : ¬Accept w) : Auth w := by
  rcases all w with ha | hc | h
  · exact False.elim (hn ha)
  · exact False.elim (clauseFalse w hc hv)
  · exact h

theorem distinct_residual {Data State Sel : Type} (state : Data → State)
    (out : State → Sel → Bool) (truth : Data → Sel → Bool)
    (correct : ∀ d s, out (state d) s = truth d s)
    (d e : Data) (s : Sel) (diff : truth d s ≠ truth e s) : state d ≠ state e := by
  intro he
  exact diff ((correct d s).symm.trans ((congrArg (fun x => out x s) he).trans (correct e s)))

theorem guard_reach {W : Type} (Reach Guard : W → Prop)
    (check : ∀ w, Reach w → ¬¬Guard w) (w : W) (h : Reach w) : Guard w := by
  classical
  exact Classical.byContradiction (check w h)

#print axioms repeated_pinned
#print axioms prefix_min_excludes
#print axioms exact_terminal
#print axioms distinct_residual
#print axioms guard_reach
end G1956
