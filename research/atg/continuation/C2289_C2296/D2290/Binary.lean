import Std
namespace D2290
-- Little-endian fuel field. The actual native borrow mode turns
-- scanned zero bits to one until a one can become zero; reaching
-- upper delimiter with no one means exhaustion.
def val : List Bool → Nat
 | []=>0
 | b::bs => (if b then 1 else 0)+2*val bs

def dec : List Bool → Option (List Bool)
 | []=>none
 | true::bs=>some (false::bs)
 | false::bs=>(dec bs).map (true::·)

theorem dec_correct (x y : List Bool) (h : dec x=some y) :
    val x=val y+1 := by
  induction x generalizing y with
  | nil => simp [dec] at h
  | cons b bs ih =>
    cases b
    · cases he : dec bs with
      | none => simp [dec,he] at h
      | some ys =>
        have hv:=ih ys he
        simp [dec,he] at h
        subst y
        simp [val]
        omega
    · simp [dec] at h
      subst y
      simp [val]
      omega

theorem dec_length (x y : List Bool) (h:dec x=some y) :
    x.length=y.length := by
  induction x generalizing y with
  | nil => simp [dec] at h
  | cons b bs ih =>
    cases b
    · cases he : dec bs with
      | none => simp [dec,he] at h
      | some ys =>
        have hv:=ih ys he
        simp [dec,he] at h
        subst y
        simp [hv]
    · simp [dec] at h
      subst y
      rfl

theorem exhausted (x : List Bool) (h:dec x=none) : val x=0 := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · cases he : dec bs with
      | none => simp [val,ih he]
      | some ys => simp [dec,he] at h
    · simp [dec] at h

theorem counted_step (B t : Nat) (x y : List Bool)
    (h:dec x=some y) (inv:val x+t=B) :
    val y+(t+1)=B := by
  have e:=dec_correct x y h
  omega

theorem exact_limit (B t : Nat) (x : List Bool)
    (h:dec x=none) (inv:val x+t=B) : t=B := by
  have e:=exhausted x h
  omega

-- Wrapper YES uses actual validator result, not sign of source alone.
theorem validated_yes {W : Type} (Val : W→Prop) (w : W)
    (physicalVerifierAccepted : Prop)
    (sound : physicalVerifierAccepted→Val w)
    (h:physicalVerifierAccepted) : ∃ v,Val v := ⟨w,sound h⟩

theorem inclusive_source_terminal (B t : Nat)
    (h:t≤B) (sourceHalt:Bool) (valid:Bool)
    (hv:sourceHalt=true∧valid=true) :
    t≤B ∧ sourceHalt=true ∧ valid=true := ⟨h,hv⟩

#print axioms dec_correct
#print axioms dec_length
#print axioms exhausted
#print axioms counted_step
#print axioms exact_limit
#print axioms validated_yes
#print axioms inclusive_source_terminal
end D2290
