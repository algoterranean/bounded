import FiniteDFA
import PaperII
namespace Z1493
set_option linter.unusedSimpArgs false
open PaperI.Native
open ATG.PaperII.Loader

def delta (s : Nat) (_ : Bool) : Nat := s
def accept (s : Nat) : Bool := decide (s = 1)
def scanner := ROOT1279.code 2 delta accept

def faulty (F : Bits) (j t : Nat) : Config :=
  ROOT1279.cfg (if t=F.length+2 then 2 else if t<j then 0 else 1)
    (min (F.length+1) t) (F.length+2)

theorem legal_scanner : Legal .decision scanner := by
  exact ROOT1279.legal 2 delta accept (by decide) (by intro s hs b; exact hs)

theorem initial_ok (F : Bits) (j : Nat) (hj : 0<j) :
    faulty F j 0 = initial .decision (some scanner) (F.length+2) := by
  unfold scanner
  rw [ROOT1279.origin 2 delta accept (by decide)]
  simp [faulty,show ¬ 0=F.length+2 by omega,hj]

theorem live_before (F : Bits) (j t : Nat) (ht : t<F.length+2) :
    (faulty F j t).state<2 := by
  simp only [faulty,ROOT1279.cfg,show ¬t=F.length+2 by omega,if_false]
  split <;> decide

theorem terminal_yes (F : Bits) (j : Nat) : (faulty F j (F.length+2)).state=2 := by
  simp [faulty,ROOT1279.cfg]

theorem actual_no (F : Bits) :
    (ROOT1279.run (step .decision (some scanner) F)
      (initial .decision (some scanner) (F.length+2)) (F.length+2)).state=3 := by
  unfold scanner
  rw [ROOT1279.terminal 2 delta accept (by decide) (by intro s hs b; exact hs)]
  have hfold : F.foldl delta 0=0 := by
    induction F with
    | nil => rfl
    | cons b F ih => exact ih
  simp [hfold,accept,ROOT1279.cfg]

theorem step_except_one (F : Bits) (j t : Nat) (hj : 0<j) (hjl : j≤F.length+1)
    (ht : t<F.length+2) :
    step .decision (some scanner) F (faulty F j t) = faulty F j (t+1) ↔ t+1≠j := by
  have ht0 : t≠F.length+2 := by omega
  simp only [faulty,ht0,if_false]
  unfold scanner
  rw [ROOT1279.step_exact 2 delta accept F _ _ _ (by split <;> decide)]
  have hmin : min (F.length+1) t=t := by omega
  rw [hmin]
  by_cases hzero : t=0
  · subst t
    simp [ROOT1279.dest,inputSymbol,ROOT1279.cfg,hj,show ¬1=F.length+2 by omega]
    omega
  · by_cases hend : t=F.length+1
    · subst t
      simp [ROOT1279.dest,inputSymbol,delta,accept,ROOT1279.cfg,
        show F.length+1≠0 by omega,show ¬F.length+1≤F.length by omega,
        show ¬ F.length+1<j by omega,show F.length+1+1≠j by omega]
    · have hi : t≤F.length := by omega
      have hnext : t+1≤F.length+1 := by omega
      have hnotend : t+1≠F.length+2 := by omega
      have hsym : inputSymbol F t=bitNat (F.getD (t-1) false)+1 := by simp [inputSymbol,hzero,hi]
      rw [hsym]
      simp only [hnotend,if_false]
      cases hb:F.getD (t-1) false <;> simp [hb,bitNat,ROOT1279.dest,delta,ROOT1279.cfg,Nat.min_eq_right hnext] <;> split <;> split <;> omega

def alteredStep (F : Bits) (j : Nat) (c : Config) : Config :=
  if c = faulty F j (j-1) then faulty F j j
  else step .decision (some scanner) F c

theorem altered_step_all (F : Bits) (j t : Nat) (hj : 0<j) (hjl : j≤F.length+1)
    (ht : t<F.length+2) : alteredStep F j (faulty F j t)=faulty F j (t+1) := by
  by_cases h : t+1=j
  · have htj : t=j-1 := by omega
    simp [alteredStep,htj,show j-1+1=j by omega]
  · have hc : faulty F j t ≠ faulty F j (j-1) := by
      intro he
      have hh := congrArg Config.inputHead he
      simp [faulty,ROOT1279.cfg,Nat.min_eq_right (show t≤F.length+1 by omega),
        Nat.min_eq_right (show j-1≤F.length+1 by omega)] at hh
      omega
    simp [alteredStep,hc,(step_except_one F j t hj hjl ht).mpr h]

theorem altered_path (F : Bits) (j t : Nat) (hj : 0<j) (hjl : j≤F.length+1)
    (ht : t≤F.length+2) :
    ROOT1279.run (alteredStep F j) (initial .decision (some scanner) (F.length+2)) t = faulty F j t := by
  induction t with
  | zero => exact (initial_ok F j hj).symm
  | succ t ih =>
    rw [ROOT1279.run, ih (by omega)]
    exact altered_step_all F j t hj hjl (by omega)

def fakePacked (F : Bits) (j : Nat) : Bits :=
  let t := F.length+2
  packTrace .decision 2 F.length t (rankRows 2)
    ((List.range (t+1)).map (fun i => encodeWire .decision 2 F.length t (faulty F j i)))

def taut (m : Nat) : Bits := ATG.PaperII.encodeCNF (List.replicate m [⟨0,true⟩,⟨0,false⟩])
def tautRaw (m : Nat) : Bits := (unmark (taut m)).getD []

def fakeCheck (m j : Nat) : Bool :=
  checkPackedTrace .decision (markedCode .decision scanner) (taut m) ((tautRaw m).length+2)
    (fakePacked (tautRaw m) j)

#eval fakeCheck 1 1
#eval fakeCheck 1 2
#eval fakeCheck 2 4
#eval ATG.PaperII.RawParser.verify (taut 2) [false,true]

#print axioms altered_step_all
#print axioms altered_path
#print axioms legal_scanner
#print axioms initial_ok
#print axioms live_before
#print axioms terminal_yes
#print axioms actual_no
#print axioms step_except_one
end Z1493
