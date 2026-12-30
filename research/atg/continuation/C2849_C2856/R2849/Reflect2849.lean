import PaperITerminalFormula
import PaperIIPCMNativeCert
import PaperIILoader
namespace R2849
open PaperI.Native ATG.PaperII ATG.PaperII.Loader ATG.PaperII.PCMNativeCert

def row (q : Nat) (b : Bool) : Row :=
  ⟨q, [if b then 2 else 1,0,0,0,0,1,1,1,1,1,1]⟩
def payloadCode (w : Word) : Code :=
  let q := w.length+1
  ⟨q, (List.range (q*scans .decision)).map
    (fun i => row q ((false::w).getD (i/scans .decision) false))⟩

theorem row_legal (q : Nat) (b : Bool) : rowOK .decision q (row q b)=true := by
  cases b <;> simp [row,rowOK,fields]

theorem code_legal (w : Word) : Legal .decision (payloadCode w) := by
  refine ⟨by simp [payloadCode],by simp [payloadCode],?_⟩
  intro r hr
  simp only [payloadCode,List.mem_map] at hr
  obtain ⟨i,_,rfl⟩ := hr
  exact row_legal _ _

theorem actual_parse (w : Word) :
    parseMarked .decision (markedCode .decision (payloadCode w))=some (payloadCode w) :=
  serialize_exact _ _ (code_legal w)

theorem initial_state (w : Word) :
    (initial .decision (some (payloadCode w)) 1).state=0 := by
  have h := (code_legal w).2.1
  have hp : 0<(payloadCode w).q*scans .decision := by
    simp [payloadCode,scans,tapes]
  have hn : (payloadCode w).rows ≠ [] := by
    intro he
    rw [he] at h
    change 0 = (payloadCode w).q*scans .decision at h
    exact (Nat.ne_of_gt hp) h.symm
  simp [initial,hn]

theorem first_step (w F : Word) :
    (step .decision (some (payloadCode w)) F
       (initial .decision (some (payloadCode w)) 1)).state=(payloadCode w).q := by
  have h := initial_state w
  have hp : 0<(payloadCode w).q := (code_legal w).1
  have hl : (initial .decision (some (payloadCode w)) 1).state < (payloadCode w).q := by rwa [h]
  rw [step,if_pos hl]
  change (actualRule .decision (payloadCode w) F
       (initial .decision (some (payloadCode w)) 1)).dest=(payloadCode w).q
  unfold actualRule
  rw [h]
  have hi : rowIndex .decision 0
      (inputSymbol F (initial .decision (some (payloadCode w)) 1).inputHead)
      (scannedWork .decision (initial .decision (some (payloadCode w)) 1)) = 0 := by rfl
  rw [hi]
  have hpos : 0 < (w.length+1)*scans .decision := by
    simp [scans,tapes]
  simp [payloadCode,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hpos,row]

theorem payload_readback (w : Word) (j : Nat) (hj : j<w.length) :
    ((payloadCode w).rows.getD ((j+1)*scans .decision)
      (defaultRow (payloadCode w).q)).actions.head? =
      some (if w.getD j false then 2 else 1) := by
  have hm : (j+1)*scans .decision < (w.length+1)*scans .decision := by
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
  have hx : ((j+1)*scans .decision)/scans .decision=j+1 := by
    exact Nat.mul_div_cancel (j+1) (by decide)
  simp [payloadCode,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hm,hx,row]

def twoRows (w F : Word) : List Config :=
  let C := payloadCode w
  let z := initial .decision (some C) 1
  [z, step .decision (some C) F z]

theorem one_first (w F : Word) :
    firstTerminalRows .decision (payloadCode w) F 1 (twoRows w F) := by
  refine ⟨?_,by decide,?_,?_⟩
  · simp [twoRows,RowsSem,Chain]
  · intro i hi
    have he : i=0 := by omega
    subst i
    simpa [twoRows,initial_state] using (code_legal w).1
  · left
    simpa [twoRows] using first_step w F

theorem one_cert (w F : Word) :
    ∃ c : Cert, tau c=1 ∧ deg c=1 ∧
      decision (markedCode .decision (payloadCode w)) (mark F) c=some true := by
  obtain ⟨c,ht,hd,hc⟩ := make_terminal_cert (actual_parse w) (one_first w F)
    (by decide : 0<1) (by simp : 1≤(F.length+2)^1)
  refine ⟨c,ht,hd,?_⟩
  simp [decision,hc,Bind.bind,Option.bind,twoRows,first_step]

-- Actual positive terminal packet carries a separate marked raw
-- satisfying assignment, regardless of its independently known history.
def GoodReply (w F : Word) (c : Cert) (a : Word) : Prop :=
  tau c=1 ∧ deg c=1 ∧
  decision (markedCode .decision (payloadCode w)) (mark F) c=some true ∧
  RawParser.verify (mark F) a=true

theorem reply_iff_sat (w F : Word) :
    (∃ c a, GoodReply w F c a) ↔ ∃ a, RawParser.verify (mark F) a=true := by
  constructor
  · rintro ⟨c,a,h⟩
    exact ⟨a,h.2.2.2⟩
  · rintro ⟨a,ha⟩
    obtain ⟨c,ht,hd,hc⟩ := one_cert w F
    exact ⟨c,a,ht,hd,hc,ha⟩

-- Any genuine terminal certificate for this literal payload code
-- has the same one-step YES sign, independently of supplied time.
theorem all_accepted_yes (w F : Word) (c : Cert) (b : Bool)
    (h : decision (markedCode .decision (payloadCode w)) (mark F) c=some b) :
    tau c=1 ∧ b=true := by
  obtain ⟨C,raw,Z,he,hr,hfirst,_,_,hs⟩ := decision_sound h
  rw [actual_parse w] at he
  cases he
  rw [unmark_mark] at hr
  cases hr
  have hh := PaperI.TerminalFormula.genuine_first_unique (actual_parse w)
    hfirst (one_first w F)
  have hlast : (Z.getD (tau c) (initial .decision (some (payloadCode w)) (tau c))).state =
    (payloadCode w).q := by
      rw [hh.2]
      simpa [twoRows] using first_step w F
  refine ⟨hh.1,?_⟩
  cases b
  · change (Z.getD (tau c) (initial .decision (some (payloadCode w)) (tau c))).state = (payloadCode w).q+1 at hs
    rw [hlast] at hs
    omega
  · rfl

#print axioms all_accepted_yes
#print axioms row_legal
#print axioms code_legal
#print axioms actual_parse
#print axioms initial_state
#print axioms first_step
#print axioms payload_readback
#print axioms one_first
#print axioms one_cert
#print axioms reply_iff_sat
end R2849
