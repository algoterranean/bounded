import PaperINativeSATCode

/-! Physical three-bit token reads in the concrete native machine.
This records the input-head displacement, actual work-cell preservation,
and the exact branch/write/move at the third symbol. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PaperI.NativeSATToken
open PaperI.Native PaperI.NativeSATCode ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMCutoff (iter iter_add)
open ATG.PaperII.PCMRight (set_same)

theorem action_base (m b w : Nat) (hm:m<8) (hb:b<2) :
    actionRaw (base m) (b+1) w=⟨first m b,2,w,1⟩ := by
  have hdiv : (base m-10)/7=m := by unfold base;omega
  have hmod : (base m-10)%7=0 := by unfold base;omega
  have hh : b+1=1 ∨ b+1=2 := by omega
  have he : base m≠0 ∧ base m≠1 ∧ base m≠2 ∧ base m≠3 ∧ base m≠6 ∧ base m≠7 ∧ base m≠8 ∧ ¬base m<10 := by
    unfold base;omega
  rcases hh with hh|hh <;> simp [actionRaw,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2,hdiv,hmod,hh] <;> congr 1 <;> omega

theorem action_first (m b c w : Nat) (hm:m<8) (hb:b<2) (hc:c<2) :
    actionRaw (first m b) (c+1) w=⟨second m (2*b+c),2,w,1⟩ := by
  have hdiv : (first m b-10)/7=m := by unfold first base;omega
  have hmod : (first m b-10)%7=1+b := by unfold first base;omega
  have hh : c+1=1 ∨ c+1=2 := by omega
  have he : first m b≠0 ∧ first m b≠1 ∧ first m b≠2 ∧ first m b≠3 ∧ first m b≠6 ∧ first m b≠7 ∧ first m b≠8 ∧ ¬first m b<10 := by
    unfold first base;omega
  rcases hh with hh|hh <;>
    simp [actionRaw,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2,hdiv,hmod,hh,
      show ¬1+b=0 by omega,show 1+b<3 by omega] <;> congr 1 <;> omega

theorem action_second (m b c w : Nat) (hm:m<8) (hb:b<4) (hc:c<2) :
    actionRaw (second m b) (c+1) w=tokenFinish m (2*b+c) w := by
  have hdiv : (second m b-10)/7=m := by unfold second base;omega
  have hmod : (second m b-10)%7=3+b := by unfold second base;omega
  have hh : c+1=1 ∨ c+1=2 := by omega
  have he : second m b≠0 ∧ second m b≠1 ∧ second m b≠2 ∧ second m b≠3 ∧ second m b≠6 ∧ second m b≠7 ∧ second m b≠8 ∧ ¬second m b<10 := by
    unfold second base;omega
  rcases hh with hh|hh <;>
    simp [actionRaw,he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2,hdiv,hmod,hh,
      show ¬3+b=0 by omega,show ¬3+b<3 by omega] <;> congr 1 <;> omega

theorem inputSymbol_data (pre tail : Bits) (b : Bool) :
    inputSymbol (pre++b::tail) (pre.length+1)=bitNat b+1 := by
  unfold inputSymbol
  simp only [List.length_append,List.length_cons,show ¬pre.length+1=0 by omega,if_false,
      show pre.length+1≤pre.length+(tail.length+1) by omega,if_true]
  have he : (pre++b::tail).getD pre.length false=b := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]
  simpa using he

/-- First two physical reads do not alter any work cell. The third executes
exactly the intended token action, not a host-level parser shortcut. -/
theorem read_token (F : Bits) (T m h k : Nat) (A : List Nat) (b c d : Nat)
    (hm:m<8) (hb:b<2) (hc:c<2) (hd:d<2) (hw:A.getD k 0<3)
    (h0:inputSymbol F h=b+1) (h1:inputSymbol F (h+1)=c+1)
    (h2:inputSymbol F (h+2)=d+1) (hF:h+2≤F.length) :
    iter (step .decision (some nativeCode) F) (cfg T (base m) h k A) 3 =
      let r:=tokenFinish m (4*b+2*c+d) (A.getD k 0)
      cfg T r.dest (moveInput F.length (h+2) r.inputMove) (moveHead k r.workMove) (A.set k r.write) := by
  have hs0 : base m<Q := by unfold base Q;omega
  have hs1 : first m b<Q := by unfold first base Q;omega
  have hs2 : second m (2*b+c)<Q := by unfold second base Q;omega
  have he0 := tick_raw F T (base m) h k A hs0 hw
  rw [h0,action_base m b _ hm hb] at he0
  simp only [set_same,moveInput,moveHead] at he0
  have he0' : step .decision (some nativeCode) F (cfg T (base m) h k A) =
      cfg T (first m b) (h+1) k A := by
    simpa [Nat.min_eq_right (show h+1≤F.length+1 by omega)] using he0
  have he1 := tick_raw F T (first m b) (h+1) k A hs1 hw
  rw [h1,action_first m b c _ hm hb hc] at he1
  simp only [set_same,moveInput,moveHead] at he1
  have he1' : step .decision (some nativeCode) F (cfg T (first m b) (h+1) k A) =
      cfg T (second m (2*b+c)) (h+2) k A := by
    simpa [Nat.min_eq_right (show h+2≤F.length+1 by omega),Nat.add_assoc] using he1
  have he2 := tick_raw F T (second m (2*b+c)) (h+2) k A hs2 hw
  rw [h2,action_second m (2*b+c) d _ hm (by omega) hd] at he2
  rw [show 2*(2*b+c)+d=4*b+2*c+d by omega] at he2
  simp only [iter]
  rw [he0',he1',he2]

theorem read_token_word (pre rest : Bits) (T m k : Nat) (A : List Nat) (b c d : Bool)
    (hm:m<8) (hw:A.getD k 0<3) :
    let F:=pre++b::c::d::rest
    iter (step .decision (some nativeCode) F) (cfg T (base m) (pre.length+1) k A) 3 =
      let r:=tokenFinish m (4*bitNat b+2*bitNat c+bitNat d) (A.getD k 0)
      cfg T r.dest (moveInput F.length (pre.length+3) r.inputMove) (moveHead k r.workMove) (A.set k r.write) := by
  dsimp only
  apply read_token _ _ _ _ _ _ _ _ _ hm
    (by cases b <;> decide) (by cases c <;> decide) (by cases d <;> decide) hw
  · exact inputSymbol_data pre (c::d::rest) b
  · have h:=inputSymbol_data (pre++[b]) (d::rest) c
    simpa [List.append_assoc,Nat.add_assoc] using h
  · have h:=inputSymbol_data (pre++[b,c]) rest d
    simpa [List.append_assoc,Nat.add_assoc] using h
  · simp;omega

#print axioms action_base
#print axioms action_first
#print axioms action_second
#print axioms inputSymbol_data
#print axioms read_token
#print axioms read_token_word
end PaperI.NativeSATToken
