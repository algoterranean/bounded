import Std
theorem cross_width (L2 m1 m2 : Nat)
    (h : 8*(m2+1)≤L2) (hcross : L2<2*(m1+1)) :
    4*(m2+1)<m1+1 := by omega

theorem double_cross (L1 L2 L3 m1 m2 m3 : Nat)
    (h1 : 8*(m1+1)≤L1) (h2 : 8*(m2+1)≤L2)
    (h3 : 8*(m3+1)≤L3)
    (c2 : L2<2*(m1+1)) (c3 : L3<2*(m2+1)) :
    2*(m1+m3+2)<L1 := by omega

theorem rank_repair (Lold Lnew m : Nat)
    (h : 8*(m+1)≤Lold) (cross : Lnew<2*(m+1)) :
    4*Lnew<Lold := by omega

#print axioms cross_width
#print axioms double_cross
#print axioms rank_repair
