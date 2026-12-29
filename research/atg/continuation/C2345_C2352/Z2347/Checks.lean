import Init
namespace Z2347

theorem resetDuration (B : Nat) : B+1+B+1+B+1+B+1+B+1=5*B+5 := by omega
theorem stageStop (p T cleanup nxt : Nat) :
    p+T+cleanup+nxt ≥ p+T := by omega
theorem fixedIndexElapse (p : Nat) (s : Nat → Nat) (i j : Nat) (h : i=j) :
    p+s i=p+s j := by rw [h]

def accept (a : Bool) (b : Bool) := a || b
theorem positiveStop (a b : Bool) (h : a=true) : accept a b=true := by simp [accept,h]
theorem negativeNoConflict (pos neg : Bool) (h : neg=true → pos=false) (hn : neg=true) :
    pos=false := h hn
theorem fixedWitnessProjection {A B : Type} (r : A) (w : A→B) (x : A) (h : r=x) :
    w r=w x := by rw [h]

#print axioms resetDuration
#print axioms stageStop
#print axioms fixedIndexElapse
#print axioms positiveStop
#print axioms negativeNoConflict
#print axioms fixedWitnessProjection
end Z2347
