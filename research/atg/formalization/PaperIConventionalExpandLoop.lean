import PaperIConventionalReplace
import PaperIConventionalTrackRead
import PNP.TM.Subroutine

/-! Consume a finite raw suffix of bits and marks, producing one exact
native grid column per consumed symbol. This machine's transitions
choose the branch from the real scanned source symbol; accepting branch
returns to the same source loop, not to any unbounded control state. -/
namespace PaperI.ConventionalInit
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape
open PaperI.ConventionalTrack
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def originColumn : Column := fun _=>⟨true,0⟩
def tokenBranch : Symbol → Fin 3
  | .zero=>0
  | .one=>1
  | .mark=>2
  | .blank=>0
def branchColumn (i:Fin 3) : Column :=
  fun j=>⟨false,if j=0 then ⟨i.val+1,by have:=i.isLt;omega⟩ else 0⟩
def sourceColumn (s:Symbol) : Column := branchColumn (tokenBranch s)
def replaceCell (B:Column) : TM replaceSize := replaceWord (columnSymbols B) (column_length B)
def branch (i:Fin 3) : TM replaceSize := replaceCell (branchColumn i)

def loopSize : Nat := 1+3*replaceSize
def loopStart : Fin loopSize := ⟨0,by unfold loopSize;omega⟩
def embed (i:Fin 3) (q:Fin replaceSize) : Fin loopSize :=
  ⟨1+replaceSize*i.val+q.val,by
    have hi:=i.isLt
    have hq:=q.isLt
    unfold loopSize
    have hh:=Nat.mul_le_mul_left replaceSize (show i.val+1≤3 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega⟩
def resume : HaltState → MachineState loopSize
  | .accept=>.running loopStart
  | .reject=>.halted .reject

def expandLoop : TM loopSize where
  start:=loopStart
  transition q s:=
    if h:q.val=0 then
      if s=.blank then ⟨.halted .accept,.mark,.stay⟩
      else ⟨.running (embed (tokenBranch s) (branch (tokenBranch s)).start),s,.stay⟩
    else
      let i:Fin 3:=⟨(q.val-1)/replaceSize,by
        have hsz:0<replaceSize:=by decide
        apply (Nat.div_lt_iff_lt_mul hsz).mpr
        have hq:=q.isLt;unfold loopSize at hq;omega⟩
      let j:Fin replaceSize:=⟨(q.val-1)%replaceSize,Nat.mod_lt _ (by decide)⟩
      let tr:=(branch i).transition j s
      ⟨Subroutine.mapState (embed i) resume tr.nextState,tr.write,tr.move⟩

theorem branch_transition (i:Fin 3) (q:Fin replaceSize) (s:Symbol) :
    expandLoop.transition (embed i q) s=
      ⟨Subroutine.mapState (embed i) resume ((branch i).transition q s).nextState,
        ((branch i).transition q s).write,((branch i).transition q s).move⟩ := by
  have h0:1+replaceSize*i.val+q.val≠0:=by omega
  have hd:(1+replaceSize*i.val+q.val-1)/replaceSize=i.val:=by
    rw [show 1+replaceSize*i.val+q.val-1=q.val+i.val*replaceSize by rw [Nat.mul_comm];omega,
      Nat.add_mul_div_right _ _ (by decide : 0<replaceSize),Nat.div_eq_of_lt q.isLt,Nat.zero_add]
  have hm:(1+replaceSize*i.val+q.val-1)%replaceSize=q.val:=by
    rw [show 1+replaceSize*i.val+q.val-1=q.val+i.val*replaceSize by rw [Nat.mul_comm];omega,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt q.isLt]
  simp only [expandLoop,embed,dif_neg h0]
  have hi : ∀ h, (⟨(1+replaceSize*i.val+q.val-1)/replaceSize,h⟩ : Fin 3)=i := fun _=>Fin.ext hd
  have hj:(⟨(1+replaceSize*i.val+q.val-1)%replaceSize,Nat.mod_lt _ (by decide)⟩:Fin replaceSize)=q:=Fin.ext hm
  simp only [hi,hj]

theorem loop_dispatch (s:Symbol) (hs:s≠.blank) (left rest:List Symbol) :
    steps expandLoop ⟨.running loopStart,fromRight left (s::rest)⟩ 1 =
      ⟨.running (embed (tokenBranch s) (branch (tokenBranch s)).start),fromRight left (s::rest)⟩ := by
  simp [steps,PNP.TM.step,expandLoop,loopStart,fromRight,Tape.read,Tape.write,applyMove,hs]

theorem expand_one (s:Symbol) (hs:s≠.blank) (rest left:List Symbol) (h:nonblank rest) :
    ∃ k,k≤replaceTime rest.length+1 ∧ ∃ actual,
      steps expandLoop ⟨.running loopStart,fromRight left (s::(rest++[.blank]))⟩ k=
      ⟨.running loopStart,actual⟩ ∧
      TapeEquiv actual (fromRight ((columnSymbols (sourceColumn s)).reverse++left) (rest++[.blank])) := by
  let i:=tokenBranch s
  obtain ⟨a,ha,actual,hr,he⟩:=replace_run (columnSymbols (branchColumn i)) (column_length _) s rest left h
  obtain ⟨b,hb,ht⟩:=Subroutine.bounded_run (branch i) expandLoop (embed i) resume
    (branch_transition i) _ actual a .accept hr
  refine ⟨1+b,by omega,actual,?_,he⟩
  have hd:=loop_dispatch s hs left (rest++[Symbol.blank])
  rw [steps_add,hd]
  exact ht

theorem expand_complete (source left:List Symbol) (h:nonblank source) :
    ∃ k,k≤source.length*(replaceTime source.length+1)+1 ∧ ∃ actual,
      steps expandLoop ⟨.running loopStart,fromRight left (source++[.blank])⟩ k=
        ⟨.halted .accept,actual⟩ ∧
      TapeEquiv actual (fromRight ((gridSymbols (source.map sourceColumn)).reverse++left) [.mark]) := by
  induction source generalizing left with
  | nil=>
    refine ⟨1,by simp,fromRight left [.mark],?_,TapeEquiv.refl _⟩
    rfl
  | cons s rest ih=>
    have hs:=h s (by simp)
    have hr:nonblank rest:=fun a ha=>h a (by simp [ha])
    obtain ⟨a,ha,middle,ht,hte⟩:=expand_one s hs rest left hr
    obtain ⟨b,hb,last,hu,hue⟩:=ih ((columnSymbols (sourceColumn s)).reverse++left) hr
    have hv:=steps_TapeEquiv expandLoop (.running loopStart) hte b
    rw [hu] at hv
    let actual:=(steps expandLoop ⟨.running loopStart,middle⟩ b).tape
    have hactual:steps expandLoop ⟨.running loopStart,middle⟩ b=⟨.halted .accept,actual⟩:=by
      cases hx:steps expandLoop ⟨.running loopStart,middle⟩ b
      simp_all [actual]
    refine ⟨a+b,?_,actual,?_,?_⟩
    · simp only [replaceTime,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
      omega
    · simp only [List.cons_append]
      rw [steps_add,ht]
      exact hactual
    · have he: TapeEquiv actual last:=hv.2
      simpa [gridSymbols,List.reverse_append,List.append_assoc] using he.trans hue

#print axioms branch_transition
#print axioms loop_dispatch
#print axioms expand_one
#print axioms expand_complete
end
end PaperI.ConventionalInit
