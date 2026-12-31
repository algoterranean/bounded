import SearchSpecialize3647

namespace ROOT3647.Loader
open PaperI.Native
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem actual_load_rule (C : Code) (p F : Bits) (c : Config) (a b : Nat)
    (hs : c.state<offset p) (ha : a<3) (hb : b<3)
    (hscan : scannedWork .search c=[a,b]) :
    actualRule .search (specialize C p) F c=loadRow p c.state a b := by
  have hi := inputSymbol_bound F c.inputHead
  unfold actualRule rowIndex
  rw [hscan]
  simp only [scanCode,List.foldl_cons,List.foldl_nil,search_scans]
  rw [show c.state*36+(3*(3*inputSymbol F c.inputHead+a)+b)=
    36*c.state+9*inputSymbol F c.inputHead+3*a+b by omega]
  exact prefix_lookup C p _ _ _ _ hs hi ha hb

theorem load_step_actual (C : Code) (p F : Bits) (c : Config) (a b : Nat)
    (hs : c.state<offset p) (ha : a<3) (hb : b<3)
    (hscan : scannedWork .search c=[a,b]) :
    step .search (some (specialize C p)) F c=
      applyRow .search F c (loadRow p c.state a b) := by
  have hl : c.state<(specialize C p).q := by simp [specialize]; omega
  simp only [step,hl,if_pos]
  rw [actual_load_rule C p F c a b hs ha hb hscan]

def shape (s h i : Nat) (A B : List Nat) (out : Bits) : Config :=
  ⟨s,i,[h,0],[A,B],out⟩

theorem shape_scan (s h i : Nat) (A B : List Nat) (out : Bits) :
    scannedWork .search (shape s h i A B out)=[A.getD h 0,B.getD 0 0] := rfl

theorem set_getD_self (A : List Nat) (i : Nat) : A.set i (A.getD i 0)=A := by
  induction A generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i <;> simp [List.set,List.getD,ih]

theorem write_step (C : Code) (p F : Bits) (s h i : Nat) (A B : List Nat) (out : Bits)
    (hs : s<p.length) (hi : i≤F.length+1)
    (ha : A.getD h 0<3) (hb : B.getD 0 0<3) :
    step .search (some (specialize C p)) F (shape s h i A B out)=
      shape (s+1) (h+1) i (A.set h (bitNat (p.getD s false)+1)) B out := by
  have hs' : s<offset p := by unfold offset; omega
  rw [load_step_actual C p F _ _ _ hs' ha hb (shape_scan _ _ _ _ _ _)]
  simp [loadRow,shape,hs,applyRow,tapes,moveInput,moveHead,appendAction,hi,
    set_getD_self,show List.range 2=[0,1] by decide] <;> simp [← List.getD_eq_getElem?_getD,set_getD_self]
theorem rewind_step (C : Code) (p F : Bits) (s h i : Nat) (A B : List Nat) (out : Bits)
    (hs : p.length≤s) (hs2 : s<2*p.length) (hi : i≤F.length+1)
    (ha : A.getD h 0<3) (hb : B.getD 0 0<3) :
    step .search (some (specialize C p)) F (shape s h i A B out)=
      shape (s+1) (h-1) i A B out := by
  have hs' : s<offset p := by unfold offset; omega
  rw [load_step_actual C p F _ _ _ hs' ha hb (shape_scan _ _ _ _ _ _)]
  simp [loadRow,shape,show ¬s<p.length by omega,hs2,applyRow,tapes,
    moveInput,moveHead,appendAction,hi,set_getD_self,show List.range 2=[0,1] by decide] <;> simp [← List.getD_eq_getElem?_getD,set_getD_self]
theorem enter_step (C : Code) (p F : Bits) (h i : Nat) (A B : List Nat) (out : Bits)
    (hi : i≤F.length+1) (ha : A.getD h 0<3) (hb : B.getD 0 0<3) :
    step .search (some (specialize C p)) F (shape (2*p.length) h i A B out)=
      shape (offset p) h i A B out := by
  have hs' : 2*p.length<offset p := by unfold offset; omega
  rw [load_step_actual C p F _ _ _ hs' ha hb (shape_scan _ _ _ _ _ _)]
  simp [loadRow,shape,show ¬2*p.length<p.length by omega,applyRow,tapes,
    moveInput,moveHead,appendAction,hi,offset,set_getD_self,show List.range 2=[0,1] by decide] <;> simp [← List.getD_eq_getElem?_getD,set_getD_self]

#print axioms actual_load_rule
#print axioms load_step_actual
#print axioms shape_scan
#print axioms set_getD_self
#print axioms write_step
#print axioms rewind_step
#print axioms enter_step
end ROOT3647.Loader
