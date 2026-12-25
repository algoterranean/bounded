import PaperIVPhysicalChain1090
namespace ATG.PaperIVPack1091
open PNP.TM ATG.PaperIVPhysical1090

def atRight {n : Nat} (q : Fin n) (L R : List Symbol) : Config n :=
  ⟨.running q,tapeAt L R⟩

def atLeft {n : Nat} (q : Fin n) (L R : List Symbol) : Config n :=
  ⟨.running q,backTape L R⟩

theorem step_right {n : Nat} (M : TM n) (q p : Fin n) (L R : List Symbol)
    (s t : Symbol) (h : M.transition q s=⟨.running p,t,.right⟩) :
    step M (atRight q L (s::R))=atRight p (t::L) R := by
  cases R <;> simp [atRight,tapeAt,step,Tape.read,h,applyMove,Tape.write,Tape.moveRight]

theorem step_left {n : Nat} (M : TM n) (q p : Fin n) (L R : List Symbol)
    (s t : Symbol) (h : M.transition q s=⟨.running p,t,.left⟩) :
    step M (atLeft q (s::L) R)=atLeft p L (t::R) := by
  cases L <;> simp [atLeft,backTape,step,Tape.read,h,applyMove,Tape.write,Tape.moveLeft]

theorem right_to_left {n : Nat} (M : TM n) (q p : Fin n) (L R : List Symbol)
    (s t : Symbol) (h : M.transition q s=⟨.running p,t,.left⟩) :
    step M (atRight q L (s::R))=atLeft p L (t::R) := by
  cases L <;> simp [atRight,tapeAt,atLeft,backTape,step,Tape.read,h,applyMove,Tape.write,Tape.moveLeft]

theorem left_to_right {n : Nat} (M : TM n) (q p : Fin n) (L R : List Symbol)
    (s t : Symbol) (h : M.transition q s=⟨.running p,t,.right⟩) :
    step M (atLeft q (s::L) R)=atRight p (t::L) R := by
  cases R <;> simp [atLeft,backTape,atRight,tapeAt,step,Tape.read,h,applyMove,Tape.write,Tape.moveRight]

theorem stay {n : Nat} (M : TM n) (q p : Fin n) (L R : List Symbol)
    (s t : Symbol) (h : M.transition q s=⟨.running p,t,.stay⟩) :
    step M (atRight q L (s::R))=atRight p L (t::R) := by
  simp [atRight,tapeAt,step,Tape.read,h,applyMove,Tape.write]

theorem sweep_right {n : Nat} (M : TM n) (q : Fin n) (xs L R : List Symbol)
    (h : ∀ s∈xs, M.transition q s=⟨.running q,s,.right⟩) :
    steps M (atRight q L (xs++R)) xs.length =
      atRight q (xs.reverse++L) R := by
  induction xs generalizing L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons,List.cons_append,List.reverse_cons]
    rw [show xs.length+1=1+xs.length by omega,steps_add]
    simp only [steps_succ,steps_zero]
    rw [step_right M q q L (xs++R) a a (h a (by simp))]
    rw [ih (a::L) (fun s hs => h s (by simp [hs]))]
    simp [List.append_assoc]

theorem sweep_left {n : Nat} (M : TM n) (q : Fin n) (xs L R : List Symbol)
    (h : ∀ s∈xs, M.transition q s=⟨.running q,s,.left⟩) :
    steps M (atLeft q (xs++L) R) xs.length =
      atLeft q L (xs.reverse++R) := by
  induction xs generalizing R with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons,List.cons_append,List.reverse_cons]
    rw [show xs.length+1=1+xs.length by omega,steps_add]
    simp only [steps_succ,steps_zero]
    rw [step_left M q q (xs++L) R a a (h a (by simp))]
    rw [ih (a::R) (fun s hs => h s (by simp [hs]))]
    simp [List.append_assoc]

#print axioms step_right
#print axioms step_left
#print axioms right_to_left
#print axioms left_to_right
#print axioms stay
#print axioms sweep_right
#print axioms sweep_left
end ATG.PaperIVPack1091
