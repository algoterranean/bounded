import Std
namespace ATG.Virtual3340
/-- The two identical physical sentinel trits are interpreted by the
finite side flag, not by the absolute tape address. -/
def sym (side:Fin 3)(v:Bool):Nat :=
  if side.val==0 then 0 else if side.val==2 then 3 else if v then 2 else 1

theorem left_symbol(v:Bool):sym ⟨0,by decide⟩ v=0 := rfl
theorem right_symbol(v:Bool):sym ⟨2,by decide⟩ v=3 := rfl

theorem data_symbol(v:Bool):sym ⟨1,by decide⟩ v=if v then 2 else 1 := by cases v <;> rfl

def moveVirtual (n h a:Nat):Nat := min (n+1) (h+a-1)
def movePhysical (n off h a:Nat):Nat :=
  if a==1 || (a==0 && h==0) || (a==2 && h==n+1) then off+h
  else off+h+a-1

theorem virtual_position (n off h a:Nat)(hh:h≤n+1)(ha:a<3):
    movePhysical n off h a=off+moveVirtual n h a := by
  unfold moveVirtual movePhysical
  have alt:a=0∨a=1∨a=2:=by omega
  rcases alt with rfl|rfl|rfl
  · by_cases hz:h=0
    · simp [hz]
    · simp [hz]
      omega
  · simp
    omega
  · by_cases he:h=n+1
    · simp [he]
    · simp [he]
      omega

theorem stays_in_query (n off h a:Nat)(hh:h≤n+1)(ha:a<3):
    off≤movePhysical n off h a ∧ movePhysical n off h a≤off+n+1 := by
  rw [virtual_position n off h a hh ha]
  unfold moveVirtual
  omega

theorem rewind_to_offset (off h:Nat):(off+h)-h=off := by omega

/-- Historical output action 1 appends 0; action 2 appends 1. -/
def choiceAction(sourceYes:Bool):Nat:=if sourceYes then 1 else 2
theorem chosen_bit (sourceYes:Bool):
    (choiceAction sourceYes==2)=(!sourceYes) := by cases sourceYes <;> decide

#print axioms left_symbol
#print axioms right_symbol
#print axioms data_symbol
#print axioms virtual_position
#print axioms stays_in_query
#print axioms rewind_to_offset
#print axioms chosen_bit
end ATG.Virtual3340
