import PaperIIAnchorCofinalLCC1073
import PaperIIPCMPayload

/-! Actual finite counterexample records for global witness-preserving
admissibility. The verifier checks supplied native full-clock
histories for Q, T, and the fixed anchor, not variable-degree execution.
The fair prefix enumeration uses actual finite record words. It is an
alternative bounded-certificate discovery schedule to the elementary
dovetail described in Rev941; a uniform native compiler for the scan
is still a separate implementation obligation. -/
namespace ATG.PaperII.AnchorBadTrace1073
open PaperI.Native PCMEnum PCMClocked PCMNativeCert PCMPayload
open PCMCheckerWord ConePack
abbrev V := RawParser.verify

def routines (w : Word) : Routine × Routine :=
  match decode w with
  | some [q,t] =>
    ((decodeRoutine q).getD defaultRoutine,(decodeRoutine t).getD defaultRoutine)
  | _ => (defaultRoutine,defaultRoutine)

def descriptor (q t : Routine) : Word := encode [encodeRoutine q,encodeRoutine t]

theorem routines_exact (q t : Routine) : routines (descriptor q t)=(q,t) := by
  simp [routines,descriptor,decode_complete,decodeRoutine_complete]

def qp (x F c : Word) : Word := encode [x,F,c]
def tp (x F c w : Word) : Word := encode [x,F,c,w]
def acon (A : Routine) (x : Word) : Word := searchValue A (mark x)
def Q (r : Nat) (x F c : Word) : Bool := decisionValue (routines (wordAt r)).1 (qp x F c)
def Trans (r : Nat) (x F c w : Word) : Word := searchValue (routines (wordAt r)).2 (tp x F c w)

structure BadRecord where
  desc : Word
  x : Word
  F : Word
  c : Word
  w : Word
  qcert : Cert
  tcert : Cert
  acert : Cert

def encodeBad (b : BadRecord) : Word :=
  encode [b.desc,b.x,b.F,b.c,b.w,encodeCert b.qcert,encodeCert b.tcert,encodeCert b.acert]
def decodeBad (w : Word) : Option BadRecord := do
  match ← decode w with
  | [d,x,F,c,w,q,t,a] =>
    let q' ← decodeCert q
    let t' ← decodeCert t
    let a' ← decodeCert a
    pure ⟨d,x,F,c,w,q',t',a'⟩
  | _ => none

theorem decodeBad_exact (b : BadRecord) : decodeBad (encodeBad b)=some b := by
  cases b
  simp [decodeBad,encodeBad,decode_complete,decodeCert_complete,Bind.bind,Option.bind]

def badCheck (A : Routine) (b : BadRecord) : Bool :=
  match decisionCert (routines b.desc).1 (qp b.x b.F b.c) b.qcert,
    searchCert (routines b.desc).2 (tp b.x b.F b.c b.w) b.tcert,
    searchCert A (mark b.x) b.acert with
  | some true,some t,some a => V b.F b.w && !V a t
  | _,_,_ => false

theorem badCheck_sound (A : Routine) (b : BadRecord) (h : badCheck A b=true) :
    Q (wordCode b.desc) b.x b.F b.c=true ∧ V b.F b.w=true ∧
      V (acon A b.x) (Trans (wordCode b.desc) b.x b.F b.c b.w)=false := by
  unfold badCheck at h
  cases hq : decisionCert (routines b.desc).1 (qp b.x b.F b.c) b.qcert with
  | none => simp [hq] at h
  | some q =>
    cases q with
    | false => simp [hq] at h
    | true =>
      cases ht : searchCert (routines b.desc).2 (tp b.x b.F b.c b.w) b.tcert with
      | none => simp [hq,ht] at h
      | some t =>
        cases ha : searchCert A (mark b.x) b.acert with
        | none => simp [hq,ht,ha] at h
        | some a =>
          have hq' := decisionCert_sound hq
          have ht' := searchCert_sound ht
          have ha' := searchCert_sound ha
          simp [hq,ht,ha] at h
          simpa [Q,Trans,acon,wordAt_complete,hq',ht',ha'] using h

theorem badCheck_complete (A : Routine) (r : Nat) (x F c w : Word)
    (hq : Q r x F c=true) (hw : V F w=true)
    (ht : V (acon A x) (Trans r x F c w)=false) :
    ∃ b : BadRecord,wordCode b.desc=r ∧ badCheck A b=true := by
  let d := wordAt r
  let qr := (routines d).1
  let tr := (routines d).2
  let b : BadRecord := ⟨d,x,F,c,w,decisionProduce qr (qp x F c),
    searchProduce tr (tp x F c w),searchProduce A (mark x)⟩
  refine ⟨b,wordAt_inverse r,?_⟩
  have qex := decisionProduce_exact qr (qp x F c)
  have tex := searchProduce_exact tr (tp x F c w)
  have aex := searchProduce_exact A (mark x)
  change decisionValue qr (qp x F c)=true at hq
  change V (searchValue A (mark x)) (searchValue tr (tp x F c w))=false at ht
  rw [hq] at qex
  simp only [badCheck,b]
  have qex' := qex
  have tex' := tex
  dsimp [qr,tr] at qex' tex'
  rw [qex',tex',aex]
  simp [hw]
  exact ht

def acceptedCounterexample (A : Routine) (r : Nat) (w : Word) : Bool :=
  match decodeBad w with
  | none=>false
  | some b=>(wordCode b.desc==r) && badCheck A b

theorem counterexample_sound (A : Routine) (r : Nat) (w : Word)
    (h : acceptedCounterexample A r w=true) :
    ¬GloballyAdmissible V (acon A) Q Trans r := by
  intro hv
  unfold acceptedCounterexample at h
  cases hd : decodeBad w with
  | none => simp [hd] at h
  | some b =>
    simp [hd] at h
    have ⟨hq,hw,hbad⟩:=badCheck_sound A b h.2
    rw [h.1] at hq hbad
    exact Bool.noConfusion ((hv b.x b.F b.c b.w hq hw).symm.trans hbad)

theorem counterexample_complete (A : Routine) (r : Nat)
    (h : ¬GloballyAdmissible V (acon A) Q Trans r) :
    ∃ w,acceptedCounterexample A r w=true := by
  classical
  unfold GloballyAdmissible at h
  push_neg at h
  obtain ⟨x,F,c,w,hq,hw,hn⟩:=h
  have ht : V (acon A x) (Trans r x F c w)=false := by
    cases hh : V (acon A x) (Trans r x F c w)
    · rfl
    · exact False.elim (hn hh)
  obtain ⟨b,hr,hb⟩:=badCheck_complete A r x F c w hq hw ht
  exact ⟨encodeBad b,by simp [acceptedCounterexample,decodeBad_exact,hr,hb]⟩

def flag (A : Routine) (r m : Nat) : Bool :=
  (List.range m).any (fun j=>acceptedCounterexample A r (wordAt j))

theorem flag_exact (A : Routine) (r m : Nat) :
    flag A r m=true ↔ ∃ j<m,acceptedCounterexample A r (wordAt j)=true := by
  simp [flag,List.any_eq_true]

theorem flag_monotone (A : Routine) (r m n : Nat) (h : m≤n)
    (hf : flag A r m=true) : flag A r n=true := by
  obtain ⟨j,hj,hc⟩:=(flag_exact A r m).mp hf
  exact (flag_exact A r n).mpr ⟨j,by omega,hc⟩

theorem flag_valid_never (A : Routine) (r : Nat)
    (hv : GloballyAdmissible V (acon A) Q Trans r) (m : Nat) :
    flag A r m=false := by
  cases h : flag A r m
  · rfl
  · obtain ⟨j,_,hc⟩:=(flag_exact A r m).mp h
    exact False.elim (counterexample_sound A r (wordAt j) hc hv)

theorem flag_invalid_eventual (A : Routine) (r : Nat)
    (hn : ¬GloballyAdmissible V (acon A) Q Trans r) :
    ∃ m,∀ n≥m,flag A r n=true := by
  obtain ⟨w,hw⟩:=counterexample_complete A r hn
  refine ⟨wordCode w+1,fun n hn=> (flag_exact A r n).mpr ⟨wordCode w,by omega,?_⟩⟩
  simpa [wordAt_complete] using hw

#print axioms routines_exact
#print axioms decodeBad_exact
#print axioms badCheck_sound
#print axioms badCheck_complete
#print axioms counterexample_sound
#print axioms counterexample_complete
#print axioms flag_exact
#print axioms flag_monotone
#print axioms flag_valid_never
#print axioms flag_invalid_eventual
end ATG.PaperII.AnchorBadTrace1073
