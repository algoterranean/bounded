import PaperIIPCMClockedChecker

/-! Ordinary unbounded numeric program observation, using a supplied
finite native first-terminal search trace. No claimed convergence test.
Literal time horizon is read from the supplied unary word, not a
program-specific polynomial clock. Projection of actual histories gives
uniqueness of output across all possible horizons. -/
namespace ATG.PaperII.PCMNumericTrace
open PaperI.Native PCMNativeCert PCMEnum PCMClockedChecker

def numericCode (r : Nat) : Word := (specAt r).2.2

def firstAccept (E F : Word) (c : Cert) : Option Word := do
  let (C,Z) ← checkedRows .search E F c
  let t := tau c
  let z := Z.getD t (initial .search (some C) t)
  if unary c.time && (0 < t) &&
    (List.range t).all (fun i => (Z.getD i (initial .search (some C) t)).state < C.q) &&
    (z.state == C.q) then some z.output
  else none

theorem firstAccept_sound {E F c w} (h : firstAccept E F c = some w) :
    ∃ C raw Z, parseMarked .search E = some C ∧ unmark F = some raw ∧
      firstTerminalRows .search C raw (tau c) Z ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).state = C.q ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).output = w := by
  unfold firstAccept at h
  cases hz : checkedRows .search E F c with
  | none => simp [hz] at h
  | some p =>
    obtain ⟨C,Z⟩ := p
    simp [hz,Bind.bind,Option.bind] at h
    obtain ⟨⟨⟨⟨_,ht⟩,hl⟩,ha⟩,hw⟩ := h
    obtain ⟨he,raw,hf,hs⟩ := checkedRows_sound hz
    exact ⟨C,raw,Z,he,hf,⟨hs,ht,hl,Or.inl ha⟩,ha,hw⟩

theorem project_get (k : Kind) (M : Option Code) (F : Word) (t T i : Nat)
    (Z : List Config) (ht : t≤T) (hi : i≤t)
    (hz : RowsSem k M F T Z) :
    (projectRows t Z).getD i (initial k M t) =
      restrictConfig t (Z.getD i (initial k M T)) := by
  have hlen : i < Z.length := by have := hz.1; omega
  have htake : i < t+1 := by omega
  simp [projectRows,List.getD_eq_getElem?_getD,
    htake,hlen]

theorem firstAccept_unique {E F a b u v}
    (ha : firstAccept E F a = some u) (hb : firstAccept E F b = some v) :
    u = v := by
  obtain ⟨C,raw,Z,he,hf,hz,ha',hu⟩ := firstAccept_sound ha
  obtain ⟨C',raw',Y,he',hf',hy,hb',hv⟩ := firstAccept_sound hb
  rw [he] at he'
  have heq := Option.some.inj he'
  subst C'
  rw [hf] at hf'
  have hfq := Option.some.inj hf'
  subst raw'
  have hz' : checkRows .search (some C) raw (tau a) Z = true :=
    (checkRows_exact _ _ _ _ _).mpr hz.1
  have hy' : checkRows .search (some C) raw (tau b) Y = true :=
    (checkRows_exact _ _ _ _ _).mpr hy.1
  by_cases ht : tau a ≤ tau b
  · have heq := checkRows_unique hz' (checked_trace_project he ht hy')
    have hp := project_get .search (some C) raw (tau a) (tau b) (tau a) Y ht (by omega) hy.1
    rw [heq,hp] at ha' hu
    have htime : tau a = tau b := by
      by_cases hn : tau a = tau b
      · exact hn
      · have hn' : tau a < tau b := by omega
        have h := hy.2.2.1 _ hn'
        change (Y.getD (tau a) (initial .search (some C) (tau b))).state = C.q at ha'
        omega
    rw [htime] at hu
    change (Y.getD (tau b) (initial .search (some C) (tau b))).output = u at hu
    exact hu.symm.trans hv
  · have ht' : tau b ≤ tau a := by omega
    have heq := checkRows_unique hy' (checked_trace_project he ht' hz')
    have hp := project_get .search (some C) raw (tau b) (tau a) (tau b) Z ht' (by omega) hz.1
    rw [heq,hp] at hb'
    have h := hz.2.2.1 (tau b) (by omega)
    change (Z.getD (tau b) (initial .search (some C) (tau a))).state = C.q at hb'
    omega

theorem firstAccept_of_terminal {E F c C z}
    (h : terminal .search E F c = some (C,z)) (hz : z.state=C.q) :
    firstAccept E F c = some z.output := by
  unfold terminal at h
  cases hc : checkedRows .search E F c with
  | none => simp [hc] at h
  | some p =>
    obtain ⟨C',Z⟩ := p
    simp [hc,Bind.bind,Option.bind] at h
    obtain ⟨⟨⟨⟨⟨ht,_⟩,hclock⟩,hlive⟩,_⟩,rfl,rfl⟩ := h
    have htime := ((ClockRecord.clock_check_iff _ _ _ _).mp hclock).2.1
    simp [firstAccept,hc,ht,hz,Bind.bind,Option.bind,show 0<tau c by omega]
    exact hlive

theorem firstAccept_complete {E raw : Word} {C : Code} {Z : List Config} {t : Nat}
    (he : parseMarked .search E = some C)
    (h : firstTerminalRows .search C raw t Z)
    (ha : (Z.getD t (initial .search (some C) t)).state = C.q) :
    ∃ c, firstAccept E (mark raw) c = some ((Z.getD t (initial .search (some C) t)).output) := by
  have ht : 0<t := h.2.1
  have hclock : t ≤ (raw.length+2)^t := by
    have htwo : (2:Nat)^t ≤ (raw.length+2)^t :=
      Nat.pow_le_pow_left (by omega) _
    have hbase : ∀ n : Nat, n ≤ (2:Nat)^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.pow_succ]
        have hpos : 0 < (2:Nat)^n := Nat.pow_pos (by omega)
        omega
    exact Nat.le_trans (hbase t) htwo
  obtain ⟨c,_,_,hc⟩ := make_terminal_cert he h ht hclock
  exact ⟨c,firstAccept_of_terminal hc ha⟩

def numericCert (r j : Nat) (c : Cert) : Option Nat := do
  let w ← firstAccept (numericCode r) (PCMBatch.unaryInput j) c
  let raw ← unmark w
  some (wordCode raw)

theorem numericCert_unique {r j c c' B B'}
    (h : numericCert r j c = some B) (h' : numericCert r j c' = some B') :
    B = B' := by
  unfold numericCert at h h'
  cases ha : firstAccept (numericCode r) (PCMBatch.unaryInput j) c with
  | none => simp [ha] at h
  | some u =>
    cases hb : firstAccept (numericCode r) (PCMBatch.unaryInput j) c' with
    | none => simp [hb] at h'
    | some v =>
      have he := firstAccept_unique ha hb
      subst v
      simp [ha,hb,Bind.bind,Option.bind] at h h'
      cases hr : unmark u <;> simp [hr] at h h'
      exact h.symm.trans h'

noncomputable def bound (r j : Nat) : Option Nat := by
  classical
  exact if h : ∃ B c, numericCert r j c = some B then some (Classical.choose h) else none

theorem bound_sound {r j c B} (h : numericCert r j c = some B) :
    bound r j = some B := by
  classical
  unfold bound
  split
  · rename_i he
    obtain ⟨c',hc'⟩ := Classical.choose_spec he
    exact congrArg some (numericCert_unique hc' h)
  · rename_i hn
    exact False.elim (hn ⟨B,c,h⟩)

theorem bound_complete {r j B} (h : bound r j = some B) :
    ∃ c, numericCert r j c = some B := by
  classical
  unfold bound at h
  split at h
  · rename_i he
    have hB := Option.some.inj h
    rw [←hB]
    exact Classical.choose_spec he
  · contradiction

#print axioms firstAccept_sound
#print axioms project_get
#print axioms firstAccept_unique
#print axioms firstAccept_of_terminal
#print axioms firstAccept_complete
#print axioms numericCert_unique
#print axioms bound_sound
#print axioms bound_complete
end ATG.PaperII.PCMNumericTrace
