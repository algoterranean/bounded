import Std
namespace D2706

-- Witness validation is built into a partial finder (failure is none).
structure Finder {W:Type} (R:Nat→W→Prop) where
  run : Nat→Option W
  sound : ∀ n w,run n=some w→R n w

def success {W}{R:Nat→W→Prop}(f:Finder R)(n:Nat):Prop:=
  (f.run n).isSome=true

def dominates {W}{R:Nat→W→Prop}(f g:Finder R):Prop:=
  ∃ N,∀ n,N≤n→success g n→success f n

def transport {W C:Type}{R:Nat→W→Prop}{S:Nat→C→Prop}
    (l:Nat→W→C)(h:∀ n w,R n w→S n (l n w))(f:Finder R):Finder S where
  run n := (f.run n).map (l n)
  sound := by
    intro n c hc
    cases he:f.run n with
    | none=>simp [he] at hc
    | some w=>
      simp [he] at hc
      subst c
      exact h n w (f.sound n w he)

theorem transport_success {W C:Type}{R:Nat→W→Prop}{S:Nat→C→Prop}
    (l:Nat→W→C)(h:∀ n w,R n w→S n (l n w))(f:Finder R)(n:Nat):
    success (transport l h f) n ↔ success f n:=by
  change ((f.run n).map (l n)).isSome=true ↔ (f.run n).isSome=true
  cases f.run n <;>rfl

-- Admissible algorithm classes abstract only the ordinary FP
-- closure under composition with a witness lift/project.
def optimum {W}{R:Nat→W→Prop}(F:Finder R→Prop):Prop:=
  ∃ f,F f ∧ ∀ g,F g→dominates f g

theorem optimum_transport {W C:Type}{R:Nat→W→Prop}{S:Nat→C→Prop}
    (F:Finder R→Prop)(G:Finder S→Prop)
    (l:Nat→W→C)(p:Nat→C→W)
    (hl:∀ n w,R n w→S n (l n w))(hp:∀ n c,S n c→R n (p n c))
    (hF:∀ f,F f→G (transport l hl f))
    (hG:∀ g,G g→F (transport p hp g)):
    optimum F ↔ optimum G:=by
  constructor
  · rintro ⟨f,hf,hd⟩
    refine ⟨transport l hl f,hF f hf,?_⟩
    intro g hg
    obtain ⟨N,hN⟩:=hd (transport p hp g) (hG g hg)
    refine ⟨N,fun n hn hs=>?_⟩
    exact (transport_success l hl f n).2 (hN n hn ((transport_success p hp g n).2 hs))
  · rintro ⟨g,hg,hd⟩
    refine ⟨transport p hp g,hG g hg,?_⟩
    intro f hf
    obtain ⟨N,hN⟩:=hd (transport l hl f) (hF f hf)
    refine ⟨N,fun n hn hs=>?_⟩
    exact (transport_success p hp g n).2 (hN n hn ((transport_success l hl f n).2 hs))

-- Total success on every positive seed transfers too, using
-- verified witness projections; no witness identity required.
def solves {W}{R:Nat→W→Prop}(f:Finder R):Prop :=
  ∀ n,(∃ w,R n w)→success f n

theorem solves_transport {W C:Type}{R:Nat→W→Prop}{S:Nat→C→Prop}
    (l:Nat→W→C)(p:Nat→C→W)
    (hl:∀ n w,R n w→S n (l n w))(hp:∀ n c,S n c→R n (p n c))
    (f:Finder R):
    solves f ↔ solves (transport l hl f):=by
  constructor
  · intro h n ⟨c,hc⟩
    exact (transport_success l hl f n).2 (h n ⟨p n c,hp n c hc⟩)
  · intro h n ⟨w,hw⟩
    exact (transport_success l hl f n).1 (h n ⟨l n w,hl n w hw⟩)

#print axioms transport_success
#print axioms optimum_transport
#print axioms solves_transport
end D2706
