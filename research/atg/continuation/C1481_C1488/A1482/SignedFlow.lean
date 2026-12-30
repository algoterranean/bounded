import Std

theorem conserveTransfer (w v r : Int) :
    (w-(w-r))+(v+(w-r))=w+v := by omega

theorem retainedPacket (w r : Int) : w-(w-r)=r := by omega

theorem cancelPair (a b : Int) : (a-b)+(b-a)=0 := by omega

theorem progressBound (j k r : Nat) (h : j < k) (hk : k ≤ r) : r-k < r-j := by omega

#print axioms conserveTransfer
#print axioms cancelPair
