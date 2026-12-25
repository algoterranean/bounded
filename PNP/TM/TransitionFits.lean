import PNP.TM.FramedSourceLoop
import PNP.Complexity.TableauStep

/-! Read the move residue of a unary transition code and test the corresponding
window boundary. The code and two room counters are preserved. Accept/reject
is a Boolean result, with the identical tape and outer anchor in either case. -/
namespace PNP.TM.TransitionFits

open PNP.Strings SegmentScan FramedOutput RemoteUnaryAppend Encoding

def suffix (leftRoom rightRoom : Nat) (rest : List Symbol) : List Symbol :=
  List.replicate leftRoom .one ++ .mark :: (List.replicate rightRoom .one ++ .mark :: rest)
def inputTape (code leftRoom rightRoom : Nat) (rest left : List Symbol) : Tape :=
  FramedSourceLoop.inputTape code (suffix leftRoom rightRoom rest) left
def allowed (code leftRoom rightRoom : Nat) : Bool :=
  if code%3 = 0 then decide (0 < leftRoom) else if code%3 = 1 then decide (0 < rightRoom) else true
def outcome (b : Bool) : HaltState := if b then .accept else .reject
def scanState (r : Fin 3) : Fin 15 := ⟨1+r.val, by omega⟩
def codeState (b : Bool) : Fin 15 := if b then 13 else 14
def enterState (b : Bool) : Fin 15 := if b then 11 else 12
def leftState (b : Bool) : Fin 15 := if b then 9 else 10
def backState (b : Bool) : Fin 15 := if b then 7 else 8

def machine : TM 15 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1,.mark,.right⟩
    | 1, .one => ⟨.running 2,.one,.right⟩
    | 2, .one => ⟨.running 3,.one,.right⟩
    | 3, .one => ⟨.running 1,.one,.right⟩
    | 1, .mark => ⟨.running 4,.mark,.right⟩
    | 2, .mark => ⟨.running 5,.mark,.right⟩
    | 3, .mark => ⟨.running 13,.mark,.left⟩
    | 4, .one => ⟨.running 11,.one,.left⟩
    | 4, .mark => ⟨.running 12,.mark,.left⟩
    | 5, .one => ⟨.running 5,.one,.right⟩
    | 5, .mark => ⟨.running 6,.mark,.right⟩
    | 6, .one => ⟨.running 7,.one,.left⟩
    | 6, .mark => ⟨.running 8,.mark,.left⟩
    | 7, .mark => ⟨.running 9,.mark,.left⟩
    | 8, .mark => ⟨.running 10,.mark,.left⟩
    | 9, .one => ⟨.running 9,.one,.left⟩
    | 10, .one => ⟨.running 10,.one,.left⟩
    | 9, .mark | 11, .mark => ⟨.running 13,.mark,.left⟩
    | 10, .mark | 12, .mark => ⟨.running 14,.mark,.left⟩
    | 13, .one => ⟨.running 13,.one,.left⟩
    | 14, .one => ⟨.running 14,.one,.left⟩
    | 13, .mark => ⟨.halted .accept,.mark,.stay⟩
    | 14, .mark => ⟨.halted .reject,.mark,.stay⟩
    | _, _ => ⟨.halted .reject,s,.stay⟩

theorem scan_transition (r : Fin 3) : machine.transition (scanState r) .one =
    ⟨.running (scanState ⟨(r.val+1)%3, by omega⟩),.one,.right⟩ := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl <;> rfl

theorem scan_code (count : Nat) (r : Fin 3) (rest left : List Symbol) :
    steps machine ⟨.running (scanState r), fromRight left (List.replicate count .one ++ .mark :: rest)⟩ count =
      ⟨.running (scanState ⟨(r.val+count)%3, by omega⟩), fromRight (List.replicate count .one ++ left) (.mark :: rest)⟩ := by
  induction count generalizing r left with
  | zero => simp [steps, Nat.mod_eq_of_lt r.isLt]
  | succ count ih =>
      have hs := step_right machine (scanState r) .one .one (.running (scanState ⟨(r.val+1)%3, by omega⟩)) left
        (List.replicate count .one ++ .mark :: rest) (scan_transition r)
      have ht := ih ⟨(r.val+1)%3, by omega⟩ (.one :: left)
      have he : ((r.val+1)%3+count)%3 = (r.val+(count+1))%3 := by omega
      have hr := chain (j := 1) hs ht
      have hl : List.replicate count Symbol.one ++ .one :: left = List.replicate (count+1) .one ++ left := by
        simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
      simp only [he, hl] at hr
      simpa only [List.replicate_succ, List.cons_append, Nat.add_comm 1 count] using hr

theorem return_code (b : Bool) (code : Nat) (rest left : List Symbol) :
    steps machine ⟨.running (codeState b), fromLeft (List.replicate code .one ++ .mark :: left) (.mark :: rest)⟩ (code+1) =
      ⟨.halted (outcome b), FramedSourceLoop.inputTape code rest left⟩ := by
  have hs := scan_left machine (codeState b) id (List.replicate code .one) (.mark :: left) (.mark :: rest) (by
    intro s h; obtain ⟨_, rfl⟩ := List.mem_replicate.mp h; cases b <;> rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at hs
  have hh : steps machine ⟨.running (codeState b), fromLeft (.mark :: left) (List.replicate code .one ++ .mark :: rest)⟩ 1 =
      ⟨.halted (outcome b), FramedSourceLoop.inputTape code rest left⟩ := by cases b <;> rfl
  exact chain hs hh

theorem leave_code (b : Bool) (code : Nat) (rest left : List Symbol) :
    steps machine ⟨.running (enterState b), FramedSourceLoop.marked rest (innerFrame code left)⟩ (code+2) =
      ⟨.halted (outcome b), FramedSourceLoop.inputTape code rest left⟩ := by
  have hs := step_left machine (enterState b) .mark .mark (.running (codeState b)) (innerFrame code left) rest (by cases b <;> rfl)
  simpa only [Nat.add_comm 1 (code+1), Nat.add_assoc] using chain (j := 1) hs (return_code b code rest left)

theorem leave_right (b : Bool) (code leftRoom rightRoom : Nat) (rest left : List Symbol) :
    steps machine ⟨.running (backState b),
      FramedSourceLoop.marked (List.replicate rightRoom .one ++ .mark :: rest) (innerFrame leftRoom (innerFrame code left))⟩
        (leftRoom+code+3) = ⟨.halted (outcome b), inputTape code leftRoom rightRoom rest left⟩ := by
  let tail := List.replicate rightRoom Symbol.one ++ .mark :: rest
  have h0 := step_left machine (backState b) .mark .mark (.running (leftState b))
    (innerFrame leftRoom (innerFrame code left)) tail (by cases b <;> rfl)
  have h1 := scan_left machine (leftState b) id (List.replicate leftRoom .one) (.mark :: innerFrame code left)
    (.mark :: tail) (by intro s h; obtain ⟨_, rfl⟩ := List.mem_replicate.mp h; cases b <;> rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h1
  have h2 : steps machine ⟨.running (leftState b), fromLeft (.mark :: innerFrame code left)
      (List.replicate leftRoom .one ++ .mark :: tail)⟩ 1 =
      ⟨.running (codeState b), fromLeft (innerFrame code left) (.mark :: (List.replicate leftRoom .one ++ .mark :: tail))⟩ := by
    exact step_fromLeft machine (leftState b) .mark .mark (.running (codeState b)) (innerFrame code left)
      (List.replicate leftRoom .one ++ .mark :: tail) (by cases b <;> rfl)
  have ht := chain (chain (chain (j := 1) h0 h1) (k := 1) h2) (return_code b code (suffix leftRoom rightRoom rest) left)
  simpa only [inputTape, tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ht

theorem left_test (code leftRoom rightRoom : Nat) (rest left : List Symbol) :
    steps machine ⟨.running 1, FramedSourceLoop.marked (suffix leftRoom rightRoom rest) (innerFrame code left)⟩ 2 =
      ⟨.running (enterState (decide (0 < leftRoom))),
        FramedSourceLoop.marked (suffix leftRoom rightRoom rest) (innerFrame code left)⟩ := by
  cases leftRoom <;> rfl

theorem right_test (code leftRoom rightRoom : Nat) (rest left : List Symbol) :
    steps machine ⟨.running 2, FramedSourceLoop.marked (suffix leftRoom rightRoom rest) (innerFrame code left)⟩ (leftRoom+3) =
      ⟨.running (backState (decide (0 < rightRoom))),
        FramedSourceLoop.marked (List.replicate rightRoom .one ++ .mark :: rest) (innerFrame leftRoom (innerFrame code left))⟩ := by
  let tail := List.replicate rightRoom Symbol.one ++ .mark :: rest
  have h0 := step_right machine 2 .mark .mark (.running 5) (innerFrame code left) (List.replicate leftRoom .one ++ .mark :: tail) rfl
  have h1 := scan_right machine 5 id (List.replicate leftRoom .one) (.mark :: innerFrame code left) (.mark :: tail)
    (by intro s h; obtain ⟨_, rfl⟩ := List.mem_replicate.mp h; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h1
  have h2 : steps machine ⟨.running 5, FramedSourceLoop.marked tail (innerFrame leftRoom (innerFrame code left))⟩ 2 =
      ⟨.running (backState (decide (0 < rightRoom))),
        FramedSourceLoop.marked tail (innerFrame leftRoom (innerFrame code left))⟩ := by cases rightRoom <;> rfl
  simpa only [tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using chain (chain (j := 1) h0 h1) h2

def runtime (code leftRoom : Nat) : Nat := 2*code+2*leftRoom+7

theorem run (code leftRoom rightRoom : Nat) (rest left : List Symbol) :
    ∃ k, k ≤ runtime code leftRoom ∧
      steps machine ⟨.running machine.start, inputTape code leftRoom rightRoom rest left⟩ k =
        ⟨.halted (outcome (allowed code leftRoom rightRoom)), inputTape code leftRoom rightRoom rest left⟩ := by
  have h0 := step_right machine 0 .mark .mark (.running (scanState 0)) left
    (List.replicate code .one ++ .mark :: suffix leftRoom rightRoom rest) rfl
  have h1 := scan_code code 0 (suffix leftRoom rightRoom rest) (.mark :: left)
  simp only [Fin.val_zero, Nat.zero_add] at h1
  have hr : code%3=0 ∨ code%3=1 ∨ code%3=2 := by omega
  rcases hr with hr | hr | hr
  · simp only [hr] at h1
    have ht := chain (chain (chain (j := 1) h0 h1) (left_test code leftRoom rightRoom rest left))
      (leave_code (decide (0 < leftRoom)) code (suffix leftRoom rightRoom rest) left)
    exact ⟨1+code+2+(code+2), by simp only [runtime]; omega, by simpa only [allowed, hr, ↓reduceIte] using ht⟩
  · simp only [hr] at h1
    have ht := chain (chain (chain (j := 1) h0 h1) (right_test code leftRoom rightRoom rest left))
      (leave_right (decide (0 < rightRoom)) code leftRoom rightRoom rest left)
    exact ⟨1+code+(leftRoom+3)+(leftRoom+code+3), by simp only [runtime]; omega,
      by simpa only [allowed, hr, ↓reduceIte] using ht⟩
  · simp only [hr] at h1
    have h2 := step_left machine 3 .mark .mark (.running (codeState true)) (innerFrame code left) (suffix leftRoom rightRoom rest) rfl
    have ht := chain (chain (chain (j := 1) h0 h1) (k := 1) h2) (return_code true code (suffix leftRoom rightRoom rest) left)
    exact ⟨1+code+1+(code+1), by simp only [runtime]; omega, by simpa only [allowed, hr, ↓reduceIte] using ht⟩

theorem allowed_encoded (tr : Transition n) (head width : Nat) :
    allowed (encodeTransition tr) head (width-(head+1)) = PNP.Complexity.TableauStep.fits width head tr.move := by
  have hd := encodeDir_lt tr.move
  have hm : encodeTransition tr%3 = encodeDir tr.move := by simp only [encodeTransition]; omega
  rw [allowed, hm]
  cases tr.move <;> simp [encodeDir, PNP.Complexity.TableauStep.fits]
  omega

end PNP.TM.TransitionFits
