import PaperIConventionalInsert
import PNP.Complexity.VerifierToNP

/-! From the existing repository polynomial budget layout, acquire the
left origin and lay the two actual exterior grid marks. All input bits
and the polynomial-length run of marks are preserved. -/
namespace PaperI.ConventionalInit
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape PNP.Strings PNP.Complexity
noncomputable section
set_option maxHeartbeats 1000000

def prelude : TM 5 where
  start:=0
  transition q s:=match q.val,s with
  | 0,.mark=>⟨.running 1,.mark,.left⟩
  | 1,.zero | 1,.one=>⟨.running 1,s,.left⟩
  | 1,.mark=>⟨.running 2,.mark,.left⟩
  | 2,.blank=>⟨.running 3,.mark,.left⟩
  | 3,.blank=>⟨.running 4,.mark,.right⟩
  | 4,.mark=>⟨.halted .accept,.mark,.right⟩
  | _,_=>⟨.halted .reject,s,.stay⟩

def rawTail (F:BitString) (b:Nat) : List Symbol :=
  F.map bitToSymbol++List.replicate b .mark

theorem rawTail_length (F:BitString) (b:Nat) : (rawTail F b).length=F.length+b := by
  simp [rawTail]

theorem rawTail_nonblank (F:BitString) (b:Nat) : nonblank (rawTail F b) := by
  intro s hs
  rcases List.mem_append.mp hs with hs|hs
  · obtain ⟨a,_,rfl⟩:=List.mem_map.mp hs
    cases a <;> decide
  · obtain rfl:=List.eq_of_mem_replicate hs;decide

theorem prelude_run (F:BitString) (n:Nat) :
    steps prelude
      ⟨.running prelude.start,fromRight ((F.map bitToSymbol).reverse++[.mark]) (.mark::(List.replicate n .mark++[.blank]))⟩
        (F.length+5)=
      ⟨.halted .accept,fromRight [.mark,.mark] (.mark::(rawTail F (n+1)++[.blank]))⟩ := by
  let right:=.mark::(List.replicate n Symbol.mark++[.blank])
  have h0:=step_left prelude 0 .mark .mark (.running 1) ((F.map bitToSymbol).reverse++[.mark]) (List.replicate n .mark++[.blank]) rfl
  have h1:=scan_left prelude 1 id (F.map bitToSymbol).reverse [.mark] right (by
    intro s hs
    obtain ⟨a,_,rfl⟩:=List.mem_map.mp (List.mem_reverse.mp hs)
    cases a <;> rfl)
  simp only [List.map_id,List.reverse_reverse,List.length_reverse,List.length_map] at h1
  have h2:steps prelude ⟨.running 1,fromLeft [.mark] (F.map bitToSymbol++right)⟩ 4 =
      ⟨.halted .accept,fromRight [.mark,.mark] (.mark::(rawTail F (n+1)++[.blank]))⟩ := by
    simp only [rawTail,List.replicate_succ,List.append_assoc,List.cons_append,right]
    cases F <;> rfl
  have hh:=insert_chain (insert_chain (i:=1) h0 h1) h2
  simpa only [Nat.add_assoc,Nat.add_comm 1 F.length,show 1+4=5 by decide] using hh

theorem budgetTape_tail_equiv (F:BitString) (n:Nat) :
    TapeEquiv (budgetTapeFor (n+1) F)
      (fromRight ((F.map bitToSymbol).reverse++[.mark]) (.mark::(List.replicate n .mark++[.blank]))) := by
  refine ⟨rfl,ListEquiv.refl _,?_⟩
  exact (ListEquiv.append_blank _).symm

#print axioms rawTail_length
#print axioms rawTail_nonblank
#print axioms prelude_run
#print axioms budgetTape_tail_equiv
end
end PaperI.ConventionalInit
