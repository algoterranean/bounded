import PaperIIAnchorBadTrace1073

/-! Actual marked negative certificate: literal Q acceptance, a
finite blacklist prefix of supplied-counterexample verification,
and all first r+1 actual search histories. It never invokes an
unbounded semantic SAT oracle. Fixed descriptor certificate synthesis
is explicit. Uniform native routine compilation remains separate. -/
namespace ATG.PaperII.AnchorNegativeTrace1073
open PaperI.Native PCMEnum PCMClocked PCMNativeCert PCMPayload
open PCMCheckerWord ConePack AnchorBadTrace1073
abbrev V := RawParser.verify

def H (j : Nat) (x : Word) : Word := searchValue (routineAt j) (mark x)

def failAux (x F : Word) : Nat→List Cert→Bool
  | _,[]=>true
  | j,c::cs=>
    match searchCert (routineAt j) (mark x) c with
    | none=>false
    | some w=>!V F w && failAux x F (j+1) cs

def failures (i n : Nat) (x : Word) : List Cert :=
  (List.range n).map fun j=>searchProduce (routineAt (i+j)) (mark x)

theorem failAux_sound (x F : Word) (i : Nat) (cs : List Cert)
    (h : failAux x F i cs=true) :
    ∀ j,j<cs.length→V F (H (i+j) x)=false := by
  induction cs generalizing i with
  | nil=>simp
  | cons c cs ih=>
    cases he : searchCert (routineAt i) (mark x) c with
    | none=>simp [failAux,he] at h
    | some w=>
      simp [failAux,he] at h
      have he' : H i x=w:=searchCert_sound he
      intro j hj
      cases j with
      | zero=>simpa [he'] using h.1
      | succ j=>simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
          (ih (i+1) h.2 j (by simpa using hj))

theorem failures_exact (i n : Nat) (x F : Word)
    (h : ∀ j,j<n→V F (H (i+j) x)=false) :
    failAux x F i (failures i n x)=true := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    have hh : searchCert (routineAt i) (mark x) (searchProduce (routineAt i) (mark x)) =
      some (H i x):=searchProduce_exact _ _
    have he : failures i (n+1) x=searchProduce (routineAt i) (mark x)::failures (i+1) n x:=by
      simp [failures,List.range_succ_eq_map,Nat.add_left_comm,Nat.add_comm]
    rw [he,failAux,hh]
    have hf : V F (H i x)=false:=by simpa using h 0 (by omega)
    have ht:=ih (i+1) (fun j hj=>by
      have h':=h (j+1) (by omega)
      simpa [Nat.add_left_comm,Nat.add_comm,Nat.add_assoc] using h')
    simp [hf,ht]

structure Payload where
  desc : Word
  base : Word
  accept : Cert
  failures : List Cert

def encodeNeg (p : Payload) : Word :=
  encode [p.desc,p.base,encodeCert p.accept,encode (p.failures.map encodeCert)]

def decodeNeg (w : Word) : Option Payload := do
  match ← decode w with
  | [d,c,q,ls] =>
    let q' ← decodeCert q
    let l ← decode ls
    let l' ← decodeCertList l
    pure ⟨d,c,q',l'⟩
  | _ => none

theorem decodeNeg_exact (p : Payload) : decodeNeg (encodeNeg p)=some p := by
  cases p
  simp [decodeNeg,encodeNeg,decode_complete,decodeCert_complete,decodeCertList_complete,Bind.bind,Option.bind]

def index (w : Word) : Nat := ((decodeNeg w).map (fun p=>wordCode p.desc)).getD 0
def baseCert (w : Word) : Word := ((decodeNeg w).map Payload.base).getD []

def check (A : Routine) (x F : Word) (p : Payload) : Bool :=
  let r:=wordCode p.desc
  (!flag A r x.length) &&
  (decisionCert (routines p.desc).1 (qp x F p.base) p.accept == some true) &&
  (p.failures.length == r+1) && failAux x F 0 p.failures

def R (A : Routine) (x F w : Word) : Bool :=
  match decodeNeg w with
  | none=>false
  | some p=>check A x F p

theorem R_sound (A : Routine) (x F w : Word)
    (h : R A x F w=true) :
    Q (index w) x F (baseCert w)=true ∧ flag A (index w) x.length=false ∧
    ∀ j ≤ index w,V F (H j x)=false := by
  unfold R at h
  cases hd : decodeNeg w with
  | none=>simp [hd] at h
  | some p=>
    simp only [hd,check,Bool.and_eq_true,Bool.not_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨hf,hq⟩,hl⟩,hfail⟩:=h
    have hq' := decisionCert_sound hq
    simp only [index,baseCert,hd,Option.map_some,Option.getD_some]
    refine ⟨by simpa [Q,wordAt_complete] using hq',by simpa using hf,?_⟩
    intro j hj
    simpa using failAux_sound x F 0 p.failures hfail j (by omega)

def makeNeg (r : Nat) (x F c : Word) : Word :=
  encodeNeg ⟨wordAt r,c,decisionProduce (routines (wordAt r)).1 (qp x F c),
    failures 0 (r+1) x⟩

theorem makeNeg_correct (A : Routine) (r : Nat) (x F c : Word)
    (hf : flag A r x.length=false) (hq : Q r x F c=true)
    (hfail : ∀ j ≤ r,V F (H j x)=false) :
    R A x F (makeNeg r x F c)=true := by
  have hq' := decisionProduce_exact (routines (wordAt r)).1 (qp x F c)
  have he : decisionValue (routines (wordAt r)).1 (qp x F c)=true:=hq
  rw [he] at hq'
  have hh:=failures_exact 0 (r+1) x F (fun j hj=>by simpa using hfail j (by omega))
  have hlen : (failures 0 (r+1) x).length=r+1 := by simp [failures]
  simp [makeNeg,R,decodeNeg_exact,check,wordAt_inverse,hf,hq',hlen,hh]
  
theorem makeNeg_index (r : Nat) (x F c : Word) :
    index (makeNeg r x F c)=r ∧ baseCert (makeNeg r x F c)=c := by
  simp [index,baseCert,makeNeg,decodeNeg_exact,wordAt_inverse]

#print axioms failAux_sound
#print axioms failures_exact
#print axioms decodeNeg_exact
#print axioms R_sound
#print axioms makeNeg_correct
#print axioms makeNeg_index
end ATG.PaperII.AnchorNegativeTrace1073
