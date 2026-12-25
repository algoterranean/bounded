import PaperIConventionalInsertOne
namespace PaperI.ConventionalInit
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape
noncomputable section
set_option maxHeartbeats 500000
def insertion : TM (Repeat.size 6 11) := Repeat.machine insertOne 11

theorem insertionN_run (n:Nat) (rest left:List Symbol) (h:nonblank rest) :
    ∃ k,k≤n*(2*(rest.length+n)+5)+1 ∧
      steps (Repeat.machine insertOne n)
        ⟨.running (Repeat.machine insertOne n).start,cursor left rest⟩ k=
      ⟨.halted .accept,cursor left (List.replicate n .one++rest)⟩ := by
  induction n generalizing rest with
  | zero=>exact ⟨1,by simp,by rfl⟩
  | succ n ih=>
    have hb:nonblank (Symbol.one::rest):=fun s hs=>by
      rcases List.mem_cons.mp hs with rfl|hs
      · decide
      · exact h s hs
    obtain ⟨k,hk,ht⟩:=ih (.one::rest) hb
    obtain ⟨z,hz,hu⟩:=seq_bounded_runs insertOne (Repeat.machine insertOne n)
      _ _ _ (2*rest.length+5) k .accept (insert_one_run rest left h) ht
    refine ⟨z,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.add_assoc] at hk ⊢
      omega
    · have he:List.replicate n Symbol.one++Symbol.one::rest=List.replicate (n+1) .one++rest:=by
        rw [←List.singleton_append,←List.append_assoc,←List.replicate_succ']
      simpa only [Repeat.machine,he] using hu

theorem insertion_run (rest left:List Symbol) (h:nonblank rest) :
    ∃ k, k≤11*(2*(rest.length+11)+5)+1 ∧ ∃ actual,
      steps insertion ⟨.running insertion.start,cursor left rest⟩ k=⟨.halted .accept,actual⟩ ∧
      TapeEquiv actual (cursor left (List.replicate 11 .one++rest)) := by
  obtain ⟨k,hk,he⟩:=insertionN_run 11 rest left h
  exact ⟨k,hk,_,he,TapeEquiv.refl _⟩

#print axioms insertionN_run
#print axioms insertion_run
end
end PaperI.ConventionalInit
