import PaperIConventionalInsert

/-! Replace one source symbol by a fixed twelve-symbol physical column,
preserving all remaining raw/mark symbols and both exterior frames. The
additional eleven cells are actually inserted before writing the column. -/
namespace PaperI.ConventionalInit
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape
noncomputable section
set_option maxHeartbeats 900000

def eraseHead : TM 1 where
  start:=0
  transition _ _:=⟨.halted .accept,.blank,.stay⟩
def putSymbol (v:Symbol) : TM 1 where
  start:=0
  transition _ _:=⟨.halted .accept,v,.right⟩

def writeSize : List Symbol → Nat
  | []=>1
  | _::rest=>1+writeSize rest
def writer : (word:List Symbol)→TM (writeSize word)
  | []=>Repeat.done
  | s::rest=>seq (putSymbol s) (writer rest)

theorem writeSize_length (word:List Symbol) : writeSize word=word.length+1 := by
  induction word with
  | nil=>rfl
  | cons s rest ih=>simp [writeSize,ih];omega

theorem writer_run (word scratch left rest:List Symbol) (h:scratch.length=word.length) :
    ∃ k,k≤word.length+1 ∧
      steps (writer word) ⟨.running (writer word).start,fromRight left (scratch++rest)⟩ k=
        ⟨.halted .accept,fromRight (word.reverse++left) rest⟩ := by
  induction word generalizing scratch left with
  | nil=>
    have hs:scratch=[]:=List.length_eq_zero_iff.mp h
    subst scratch
    exact ⟨1,Nat.le_refl 1,by cases rest <;> rfl⟩
  | cons s word ih=>
    cases scratch with
    | nil=>simp at h
    | cons a scratch=>
      have hl:scratch.length=word.length:=by simpa using h
      have ha:=step_right (putSymbol s) 0 a s (.halted .accept) left (scratch++rest) rfl
      obtain ⟨b,hb,hu⟩:=ih scratch (s::left) hl
      obtain ⟨k,hk,ht⟩:=seq_bounded_runs (putSymbol s) (writer word)
        _ _ _ 1 b .accept ha hu
      exact ⟨k,by simp;omega,by simpa [writer,List.reverse_cons,List.append_assoc] using ht⟩

def writer12 (word:List Symbol) (h:word.length=12) : TM 13 :=
  cast (congrArg TM (by rw [writeSize_length,h] : writeSize word=13)) (writer word)

theorem writer12_run (word:List Symbol) (h:word.length=12) (left rest:List Symbol) :
    ∃ k,k≤13 ∧ steps (writer12 word h)
      ⟨.running (writer12 word h).start,fromRight left ((.blank::List.replicate 11 .one)++rest)⟩ k=
      ⟨.halted .accept,fromRight (word.reverse++left) rest⟩ := by
  obtain ⟨k,hk,ht⟩:=writer_run word (.blank::List.replicate 11 .one) left rest
    (by rw [h];decide)
  have hh:writeSize word=13:=by rw [writeSize_length,h]
  refine ⟨k,by rw [h] at hk;exact hk,?_⟩
  have hcast {n m:Nat} (he:n=m) (M:TM n) (a b:Tape) (k:Nat)
      (h:steps M ⟨.running M.start,a⟩ k=⟨.halted .accept,b⟩) :
      steps (cast (congrArg TM he) M) ⟨.running (cast (congrArg TM he) M).start,a⟩ k=⟨.halted .accept,b⟩:=by
    cases he;exact h
  exact hcast hh _ _ _ _ ht

def replaceSize : Nat := 1+Repeat.size 6 11+13
def replacePrelude := seq eraseHead insertion
def replaceWord (word:List Symbol) (h:word.length=12) : TM replaceSize := seq replacePrelude (writer12 word h)

def replaceTime (n:Nat) : Nat := 11*(2*(n+11)+5)+15

theorem replace_run (word:List Symbol) (hw:word.length=12) (s:Symbol) (rest left:List Symbol) (h:nonblank rest) :
    ∃ k,k≤replaceTime rest.length ∧ ∃ actual,
      steps (replaceWord word hw) ⟨.running (replaceWord word hw).start,fromRight left (s::(rest++[.blank]))⟩ k=
      ⟨.halted .accept,actual⟩ ∧
      TapeEquiv actual (fromRight (word.reverse++left) (rest++[.blank])) := by
  have he:steps eraseHead ⟨.running eraseHead.start,fromRight left (s::(rest++[.blank]))⟩ 1 =
      ⟨.halted .accept,cursor left rest⟩:=by cases s <;> rfl
  obtain ⟨a,ha,middle,hm,hme⟩:=insertion_run rest left h
  obtain ⟨k,hk,hpre⟩:=seq_bounded_runs eraseHead insertion _ _ _ 1 a .accept he hm
  obtain ⟨b,hb,hwrite⟩:=writer12_run word hw left (rest++[.blank])
  have hm':TapeEquiv middle (fromRight left ((.blank::List.replicate 11 .one)++(rest++[.blank]))) := by
    simpa [cursor,List.append_assoc] using hme
  obtain ⟨actual,hactual,hphys⟩:=run_of_tapeEquiv (writer12 word hw) hm' hwrite
  obtain ⟨t,ht,hout⟩:=seq_bounded_runs replacePrelude (writer12 word hw) _ _ _ k b .accept hpre hactual
  refine ⟨t,?_ ,actual,hout,hphys⟩
  simp [replaceTime] at *
  omega

#print axioms writeSize_length
#print axioms writer_run
#print axioms writer12_run
#print axioms replace_run
end
end PaperI.ConventionalInit
