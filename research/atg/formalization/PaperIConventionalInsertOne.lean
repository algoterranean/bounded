import PNP.TM.Repeat
import PNP.TM.CleanTransducer
import PNP.TM.SegmentScan

/-! A genuine one-tape insertion primitive for a suffix consisting of
arbitrary nonblank PNP symbols (including mark). One blank cursor is
retained on the left and the first blank beyond the suffix is the
terminator. Inserted cells are temporary ones. -/
namespace PaperI.ConventionalInit
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape
noncomputable section
set_option maxHeartbeats 900000

theorem insert_chain {M:TM n} {a b c:Config n} {i j:Nat}
    (h:steps M a i=b) (g:steps M b j=c) : steps M a (i+j)=c:=by rw [steps_add,h,g]

def nonblank (w : List Symbol) : Prop := ∀ s∈w,s≠.blank

def carryState : Symbol → Fin 6
  | .zero=>1
  | .one=>2
  | .mark=>3
  | .blank=>1

def carryAction (c s:Symbol) : Transition 6 :=
  if s=.blank then ⟨.running 4,c,.right⟩
  else ⟨.running (carryState s),c,.right⟩

def insertOne : TM 6 where
  start:=0
  transition q s:=match q.val with
  | 0=>if s=.blank then ⟨.running 2,s,.right⟩ else ⟨.halted .reject,s,.stay⟩
  | 1=>carryAction .zero s
  | 2=>carryAction .one s
  | 3=>carryAction .mark s
  | 4=>⟨.running 5,s,.left⟩
  | _=>if s=.blank then ⟨.halted .accept,s,.stay⟩ else ⟨.running 5,s,.left⟩

def cursor (left rest:List Symbol) : Tape := fromRight left (.blank::(rest++[.blank]))

theorem carry_transition (c s:Symbol) (h:c≠.blank) :
    insertOne.transition (carryState c) s=carryAction c s := by
  cases c <;> simp_all [insertOne,carryState]

theorem ripple (c:Symbol) (rest left:List Symbol) (hc:c≠.blank) (h:nonblank rest) :
    steps insertOne ⟨.running (carryState c),fromRight left (rest++[.blank])⟩ (rest.length+1)=
      ⟨.running 4,fromRight (rest.reverse++c::left) []⟩ := by
  induction rest generalizing c left with
  | nil=>
    change PNP.TM.step _ _=_
    exact step_right insertOne (carryState c) .blank c (.running 4) left []
      (by rw [carry_transition _ _ hc];simp [carryAction])
  | cons a rest ih=>
    have ha:=h a (by simp)
    have h0:=step_right insertOne (carryState c) a c (.running (carryState a)) left (rest++[.blank])
      (by rw [carry_transition _ _ hc];simp [carryAction,ha])
    have ht:=insert_chain (i:=1) h0 (ih a (c::left) ha (fun s hs=>h s (by simp [hs])))
    simpa only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_comm,Nat.add_assoc] using ht

theorem insert_one_run (rest left:List Symbol) (h:nonblank rest) :
    steps insertOne ⟨.running insertOne.start,cursor left rest⟩ (2*rest.length+5)=
      ⟨.halted .accept,cursor left (.one::rest)⟩ := by
  have h0:=step_right insertOne 0 .blank .blank (.running 2) left (rest++[.blank]) rfl
  have h1:=ripple .one rest (.blank::left) (by decide) h
  have h3:=scan_left insertOne 5 id (rest.reverse++[Symbol.one]) (.blank::left) [.blank] (by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · simp [insertOne,h s (List.mem_reverse.mp hs)]
    · obtain rfl:=List.mem_singleton.mp hs; rfl)
  simp only [List.map_id] at h3
  have h4 : PNP.TM.step insertOne
      ⟨.running 5,fromLeft (.blank::left) ((rest.reverse++[Symbol.one]).reverse++[.blank])⟩ =
      ⟨.halted .accept,cursor left (.one::rest)⟩ := by
    simp [PNP.TM.step,insertOne,fromLeft,fromRight,cursor,Tape.read,Tape.write,applyMove,List.reverse_append]
  have h2': PNP.TM.step insertOne ⟨.running 4,fromRight (rest.reverse++.one::.blank::left) []⟩=
    ⟨.running 5,fromLeft (rest.reverse++[Symbol.one]++(.blank::left)) [.blank]⟩:=by
    simp only [List.append_assoc,List.singleton_append]
    generalize hh:rest.reverse++Symbol.one::Symbol.blank::left=L
    cases L <;> rfl
  have ht:=insert_chain (insert_chain (insert_chain (insert_chain (i:=1) h0 h1) (j:=1) h2') h3) (j:=1) h4
  have hn:1+(rest.length+1)+1+(rest.reverse++[Symbol.one]).length+1=2*rest.length+5:=by simp;omega
  rw [hn] at ht
  exact ht

#print axioms insert_chain
#print axioms carry_transition
#print axioms ripple
#print axioms insert_one_run
end
end PaperI.ConventionalInit
