import Std
namespace R2289

-- Finite partial observation table. Once committed, extending the
-- table at a fresh address cannot change any prior read.
def put (t:Nat→Option Bool) (i:Nat) (v:Bool) : Nat→Option Bool :=
  fun j=> if j=i then some v else t j

theorem fresh_put_preserves (t:Nat→Option Bool)(i j:Nat)(v w:Bool)
    (hi:t i=none)(hj:t j=some w) :
    put t i v j=some w := by
  have h:j≠i:=by intro e; rw [e,hi] at hj; contradiction
  simp [put,h,hj]

def agrees (t u:Nat→Option Bool) : Prop :=
  ∀ i v, t i=some v→u i=some v

theorem fresh_extension (t:Nat→Option Bool)(i:Nat)(v:Bool)
    (h:t i=none) : agrees t (put t i v) := by
  intro j w hj
  exact fresh_put_preserves t i j v w h hj

theorem extension_trans (t u v:Nat→Option Bool)
    (h:agrees t u)(g:agrees u v): agrees t v := by
  intro i a ha
  exact g i a (h i a ha)

-- Terminal sign-independent observed bits remain invariant under a
-- first-owner promotion, regardless of previously chosen NO value.
theorem terminal_invariant (yb nb:Bool)(h:yb=nb) :
    (if true then yb else nb)=(if false then yb else nb) := by
  simpa using h

theorem ghost_capacity (q live ghost new : Nat)
    (h:live+ghost+new<q) : live+ghost<q := by omega

theorem read_capacity (base key reads q : Nat)
    (h:base+key+reads≤q) : base+key≤q := by omega

theorem lex_increase (pre weight old new : Nat) (h:old<weight) :
    pre+old<pre+weight+new := by omega

#print axioms fresh_put_preserves
#print axioms fresh_extension
#print axioms extension_trans
#print axioms terminal_invariant
#print axioms ghost_capacity
#print axioms read_capacity
#print axioms lex_increase
end R2289
