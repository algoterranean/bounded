import Std
theorem notDefect (I Y PX PI : Int) :
    I = (I-Y)+(Y-PX)+(PX-PI)+PI := by omega

theorem selectorDefect (I V A B : Int) :
    I = -(A-I) + (A-B) - (V-B) + V := by omega

theorem majorityConflict (D d1 d2 d3 e1 e2 : Nat)
    (h : D ≤ d1+d2+d3+e1+e2)
    (hsmall : d1+d2+d3+e1+e2 < D) : False := by omega

theorem rawError (D d : Nat) (h : d ≤ D) :
    D-d+d=D := by omega

#print axioms notDefect
#print axioms selectorDefect
