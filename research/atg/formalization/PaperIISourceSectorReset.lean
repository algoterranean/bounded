import PaperIISourceVirtualReady

/-! Genuine one-work native reset traversal. It follows physical alternating
flag/data cells and the actual next boundary. No encoded length or random
access is used by the transition controller. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.SourceSectorReset
open PaperI.Native PCMDecisionCounter PCMVirtualSector
open PCMClockSplice (Good read_good set_good)
open PCMCutoff (iter iter_add)
def action (clearData:Bool) (s _a w:Nat) : Action :=
  if s=0 then ⟨1,1,w,2⟩
  else if s=1 then ⟨2,1,w,2⟩
  else if s=2 then ⟨3,1,1,2⟩
  else if s=3 ∨ s=5 then ⟨4,1,if clearData then 0 else w,2⟩
  else if w=2 then ⟨6,1,w,1⟩
  else ⟨5,1,0,2⟩
def spec (clearData:Bool) : Spec where
  q:=6
  action:=action clearData
  pos:=by decide
  legal:=by
    intro s a w hs ha hw
    by_cases h0:s=0 <;> by_cases h1:s=1 <;> by_cases h2:s=2 <;>
      by_cases h35:s=3∨s=5 <;> by_cases hc:w=2 <;> cases clearData <;>
      simp [action,h0,h1,h2,h35,hc,hw]
def pass (clearData:Bool) (A:List Nat) (b:Nat) : Nat→List Nat
  | 0=>A
  | n+1=>
    let B:=pass clearData A b n
    let C:=B.set (flag b n) (if n=0 then 1 else 0)
    C.set (cell b n) (if clearData then 0 else B.getD (cell b n) 0)

theorem pass_length (c:Bool) (A:List Nat) (b n:Nat) :
    (pass c A b n).length=A.length := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [pass,ih]

theorem pass_good (c:Bool) (A:List Nat) (b n:Nat) (hA:Good A) :
    Good (pass c A b n) := by
  induction n with
  | zero=>exact hA
  | succ n ih=>
    unfold pass
    dsimp
    apply set_good
    · apply set_good _ _ _ ih
      split <;> decide
    · cases c
      · exact read_good _ _ ih
      · simp

theorem pass_untouched (c:Bool) (A:List Nat) (b n k:Nat)
    (hk:∀ j<n,k≠flag b j ∧ k≠cell b j) :
    (pass c A b n).getD k 0=A.getD k 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    obtain ⟨hf,hc⟩:=hk n (by omega)
    rw [pass,setD_ne _ _ _ _ hc.symm,setD_ne _ _ _ _ hf.symm]
    exact ih (fun j hj=>hk j (by omega))

theorem pass_flags (c:Bool) (A:List Nat) (b L n j:Nat)
    (room:stop b L<A.length) (hn:n≤L+1) (hj:j<n) :
    (pass c A b n).getD (flag b j) 0=(if j=0 then 1 else 0) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [pass,setD_ne _ _ _ _ (distinct_cell_flag _ _ _)]
    by_cases he:j=n
    · subst j
      rw [setD_same _ _ _ (by rw [pass_length];unfold stop flag at *;omega)]
    · rw [setD_ne _ _ _ _ (distinct_flags _ _ _ (Ne.symm he))]
      exact ih (by omega) (by omega)

theorem pass_cells (c:Bool) (A:List Nat) (b L n j:Nat)
    (room:stop b L<A.length) (hn:n≤L+1) (hj:j<n) :
    (pass c A b n).getD (cell b j) 0=(if c then 0 else A.getD (cell b j) 0) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [pass]
    by_cases he:j=n
    · subst j
      rw [setD_same _ _ _ (by simp only [List.length_set,pass_length];unfold stop flag cell at *;omega)]
      have hh : ∀ k<n,cell b n≠flag b k ∧ cell b n≠cell b k := by
        intro k hk
        exact ⟨distinct_cell_flag _ _ _,distinct_cells _ _ _ (by omega)⟩
      rw [pass_untouched _ _ _ _ _ hh]
    · rw [setD_ne _ _ _ _ (distinct_cells _ _ _ (Ne.symm he)),
        setD_ne _ _ _ _ (Ne.symm (distinct_cell_flag _ _ _))]
      exact ih (by omega) (by omega)

theorem pass_sector (c:Bool) (A:List Nat) (b L h:Nat) (D:Nat→Nat)
    (H:Sector A b L h D) :
    Sector (pass c A b (L+1)) b L 0 (fun j=>if c then 0 else D j) := by
  refine ⟨Nat.zero_le _,by simpa [pass_length] using H.room,?_,?_,?_,?_,pass_good _ _ _ _ H.good⟩
  · rw [pass_untouched _ _ _ _ _ (by intro j hj;unfold flag cell; omega),H.left]
  · rw [pass_untouched _ _ _ _ _ (by intro j hj;unfold stop flag cell;omega),H.right]
  · intro j hj;exact pass_flags _ _ _ _ _ _ H.room (by omega) (by omega)
  · intro j hj;rw [pass_cells _ _ _ _ _ _ H.room (by omega) (by omega),H.cells j hj]

theorem pass_preserve_sector (c:Bool) (A:List Nat) (b L b' L' h:Nat) (D:Nat→Nat)
    (H:Sector A b' L' h D) (disj:stop b L≤b' ∨ stop b' L'≤b) :
    Sector (pass c A b (L+1)) b' L' h D := by
  have out (k:Nat) (hk:b'≤k) (hk':k≤stop b' L') :
      (pass c A b (L+1)).getD k 0=A.getD k 0 := by
    apply pass_untouched
    intro j hj
    unfold stop flag cell at *
    omega
  refine ⟨H.head,by simpa [pass_length] using H.room,?_,?_,?_,?_,pass_good _ _ _ _ H.good⟩
  · rw [out _ (by omega) (by unfold stop flag;omega),H.left]
  · rw [out _ (by unfold stop flag;omega) (by omega),H.right]
  · intro j hj;rw [out _ (by unfold flag;omega) (by unfold stop flag;omega),H.flags j hj]
  · intro j hj;rw [out _ (by unfold cell;omega) (by unfold stop flag cell;omega),H.cells j hj]

#print axioms pass_length
#print axioms pass_good
#print axioms pass_untouched
#print axioms pass_flags
#print axioms pass_cells
#print axioms pass_sector
#print axioms pass_preserve_sector
end ATG.PaperII.SourceSectorReset
