import PNP.TM.CertificateLengthLoop
import PNP.TM.CertificateLengthSetup

/-! Erase both temporary counter fields and return to the original input
cursor. Erased exterior cells are explicit blanks, hence TapeEquiv to the
packed pair's original tape. -/
namespace PNP.TM.CertificateLengthCleanup
open PNP.Strings SegmentScan ProductCounter Tape

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

def machine : TM 6 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, s, .left⟩
    | 1, .one | 1, .zero => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, s, .left⟩
    | 2, .one | 2, .zero => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.running 3, s, .left⟩
    | 3, .one | 3, .zero => ⟨.running 3, .blank, .left⟩
    | 3, .mark => ⟨.running 4, .blank, .left⟩
    | 4, .one | 4, .zero => ⟨.running 4, .blank, .left⟩
    | 4, .mark => ⟨.running 5, .blank, .right⟩
    | 5, .blank => ⟨.running 5, s, .right⟩
    | 5, .mark => ⟨.halted .accept, s, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def outputTape (input cert : BitString) (space : Nat) (later : List Symbol) : Tape :=
  fromRight (.mark :: List.replicate space .blank)
    (input.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later))

theorem enter (input cert : BitString) (c : Digits) (later : List Symbol) :
    steps machine ⟨.running 0, CertificateLengthLoop.cursor input cert c [] (.mark :: later)⟩
      (input.length + cert.length + 3) =
      ⟨.running 3, fromLeft (frame c.outerUsed c.outerRemaining c.innerUsed c.innerRemaining [])
        (.mark :: (input.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)))⟩ := by
  let F := frame c.outerUsed c.outerRemaining c.innerUsed c.innerRemaining []
  have h0 := step_left machine 0 .mark .mark (.running 1)
    ((cert.map bitToSymbol).reverse ++ .mark :: ((input.map bitToSymbol).reverse ++ .mark :: F)) later rfl
  have h1 := scan_left machine 1 id (cert.map bitToSymbol).reverse (.mark :: ((input.map bitToSymbol).reverse ++ .mark :: F))
    (.mark :: later) (by intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h1
  have h2 := step_fromLeft machine 1 .mark .mark (.running 2) ((input.map bitToSymbol).reverse ++ .mark :: F)
    (cert.map bitToSymbol ++ .mark :: later) rfl
  have h3 := scan_left machine 2 id (input.map bitToSymbol).reverse (.mark :: F)
    (.mark :: (cert.map bitToSymbol ++ .mark :: later)) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.map_id, List.reverse_reverse, List.length_reverse, List.length_map] at h3
  have h4 := step_fromLeft machine 2 .mark .mark (.running 3) F
    (input.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later)) rfl
  simpa only [show 1 + cert.length + 1 + input.length + 1 = input.length + cert.length + 3 by omega] using
    chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) (j := 1) h4

theorem erase (inner outer : List Symbol) (later : List Symbol)
    (hi : ∀ s ∈ inner, s = .zero ∨ s = .one) (ho : ∀ s ∈ outer, s = .zero ∨ s = .one) :
    steps machine ⟨.running 3, fromLeft (inner ++ .mark :: (outer ++ [.mark])) (.mark :: later)⟩
      (2 * inner.length + 2 * outer.length + 4) =
      ⟨.halted .accept, fromRight (.mark :: List.replicate (inner.length + outer.length + 2) .blank) later⟩ := by
  have h0 := scan_left machine 3 (fun _ => .blank) inner (.mark :: (outer ++ [.mark])) (.mark :: later) (by
    intro s hs; rcases hi s hs with rfl | rfl <;> rfl)
  simp only [List.map_const', List.reverse_replicate] at h0
  have h1 := step_fromLeft machine 3 .mark .blank (.running 4) (outer ++ [.mark]) (List.replicate inner.length .blank ++ .mark :: later) rfl
  have h2 := scan_left machine 4 (fun _ => .blank) outer [.mark] (.blank :: (List.replicate inner.length .blank ++ .mark :: later)) (by
    intro s hs; rcases ho s hs with rfl | rfl <;> rfl)
  simp only [List.map_const', List.reverse_replicate] at h2
  let B := List.replicate outer.length Symbol.blank ++ .blank :: List.replicate inner.length .blank
  have hb : B = List.replicate (outer.length + (inner.length + 1)) .blank := by
    simp only [B, ← List.replicate_succ, List.replicate_append_replicate]
  have h3 := step_right machine 4 .mark .blank (.running 5) [] (B ++ .mark :: later) rfl
  have hbr : List.replicate outer.length Symbol.blank ++ .blank :: (List.replicate inner.length .blank ++ .mark :: later) =
      B ++ .mark :: later := by simp only [B, List.append_assoc, List.cons_append]
  rw [hbr, hb] at h2
  simp only [hb] at h3
  have h4 := scan_right machine 5 id B [.blank] (.mark :: later) (by
    intro s hs; rw [hb] at hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [hb, List.length_replicate, List.map_id, List.reverse_replicate] at h4
  have h5 := step_right machine 5 .mark .mark (.halted .accept)
    (List.replicate (outer.length + (inner.length + 1)) .blank ++ [.blank]) later rfl
  have ht := chain (chain (chain (chain (chain h0 (j := 1) h1) h2) (j := 1) h3) h4) (j := 1) h5
  simpa only [← List.replicate_succ', show outer.length + (inner.length + 1) + 1 = inner.length + outer.length + 2 by omega,
    show inner.length + 1 + outer.length + 1 + (outer.length + (inner.length + 1)) + 1 =
      2 * inner.length + 2 * outer.length + 4 by omega] using ht

theorem run (input cert : BitString) (c : Digits) (later : List Symbol) :
    steps machine ⟨.running 0, CertificateLengthLoop.cursor input cert c [] (.mark :: later)⟩
      (input.length + cert.length + 2 * c.width + 2 * c.height + 7) =
      ⟨.halted .accept, outputTape input cert (c.width + c.height + 2) later⟩ := by
  have hi (u r : Nat) : ∀ s ∈ List.replicate u Symbol.zero ++ List.replicate r .one, s = .zero ∨ s = .one := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact Or.inl (List.mem_replicate.mp hs).2
    · exact Or.inr (List.mem_replicate.mp hs).2
  have h := erase (List.replicate c.innerUsed .zero ++ List.replicate c.innerRemaining .one)
    (List.replicate c.outerUsed .zero ++ List.replicate c.outerRemaining .one)
    (input.map bitToSymbol ++ .mark :: (cert.map bitToSymbol ++ .mark :: later))
    (hi _ _) (hi _ _)
  have he := enter input cert c later
  simp only [frame, ProductCounter.outer, List.append_assoc] at he h
  have ht := chain he h
  simp only [List.length_append, List.length_replicate] at ht
  change steps machine _ (input.length + cert.length + 3 + (2 * c.width + 2 * c.height + 4)) = _ at ht
  simpa only [outputTape, show input.length + cert.length + 3 + (2 * c.width + 2 * c.height + 4) =
      input.length + cert.length + 2 * c.width + 2 * c.height + 7 by omega] using ht

private theorem blanks_equiv (count : Nat) : ListEquiv (List.replicate count .blank) [] := by
  intro index
  induction count generalizing index with
  | zero => rfl
  | succ count ih => cases index with
    | zero => rfl
    | succ index => exact ih index

theorem output_equiv (input cert : BitString) (space : Nat) (later : List Symbol) :
    TapeEquiv (outputTape input cert space later) (CertificateLengthSetup.inputTape input cert later) := by
  have h : ListEquiv (.mark :: List.replicate space .blank) [.mark] := by
    intro n; cases n with
    | zero => rfl
    | succ n => exact blanks_equiv space n
  cases input <;> exact ⟨rfl, h, ListEquiv.refl _⟩

end PNP.TM.CertificateLengthCleanup
