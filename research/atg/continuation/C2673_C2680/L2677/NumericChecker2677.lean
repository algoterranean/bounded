import ProofComplete2677
import Mathlib.Computability.Primrec
namespace ATG.PAResearch.L2677
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669
open Primrec
set_option maxHeartbeats 1000000

-- Numeric checker, with no proof objects in its input/output.
def decodePrev : List Nat→Option (List DFormula)
  | []=>some []
  | x::xs=>do
    let f ← decodeDF x
    let fs ← decodePrev xs
    pure (f::fs)
def codeStep (prev:List Nat) (l:Line):Option Nat:=do
  let ps ← decodePrev prev
  let f ← checkLine ps l
  pure (gnumDF f)

theorem decodePrev_exact (xs:List DFormula):decodePrev (xs.map gnumDF)=some xs:=by
  induction xs with
  | nil=>rfl
  | cons f fs ih=>simp [decodePrev,decodeDF_gnumDF,ih]

theorem codeStep_exact (xs:List DFormula) (l:Line):
    codeStep (xs.map gnumDF) l=(checkLine xs l).map gnumDF:=by
  simp [codeStep,decodePrev_exact]
  cases checkLine xs l <;> rfl

def numericAdvance (state:Option (List Nat)) (l:Line):Option (List Nat):=do
  let prev ← state
  (codeStep prev l).map (fun r=>r::prev)

def runNumeric (initial:Option (List Nat)) (ls:List Line):Option (List Nat):=
  ls.foldl numericAdvance initial

theorem runNumeric_exact (prev:List DFormula) (ls:List Line):
    runNumeric (some (prev.map gnumDF)) ls=(runLines prev ls).map (List.map gnumDF):=by
  induction ls generalizing prev with
  | nil=>rfl
  | cons l ls ih=>
    simp only [runNumeric,List.foldl_cons]
    unfold numericAdvance
    change List.foldl numericAdvance ((codeStep (prev.map gnumDF) l).map (fun r=>r::prev.map gnumDF)) ls = _
    rw [codeStep_exact]
    cases he:checkLine prev l with
    | none=>
      simp [runLines,he]
      have hn (l:List Line):List.foldl numericAdvance none l=none:=by
        induction l with
        | nil=>rfl
        | cons a as ih=>simpa [numericAdvance] using ih
      exact hn ls
    | some f=>
      simp only [Option.map_some,runLines,he]
      exact ih (f::prev)

def finalCheck (c:Nat) (state:Option (List Nat)):Bool:=
    match state with
    | some (x::_)=>decide (x=c)
    | _=>false

def checkNumeric (ls:List Line) (c:Nat):Bool:=finalCheck c (runNumeric (some []) ls)

theorem checkNumeric_exact (ls:List Line) (c:Nat):checkNumeric ls c=checkProof ls c:=by
  unfold checkNumeric checkProof
  rw [show (some ([]:List Nat))=some (([]:List DFormula).map gnumDF) from rfl,runNumeric_exact]
  cases h:runLines [] ls with
  | none=>rfl
  | some xs=>cases xs <;> rfl

def numericProof (p c:Nat):Bool:=
  match Encodable.decode (α:=List Line) p with
  | none=>false
  | some ls=>checkNumeric ls c

theorem numericProof_iff (f:DFormula): (∃ p:Nat,numericProof p (gnumDF f)=true)↔Nonempty (PAProof f):=by
  constructor
  · rintro ⟨p,hp⟩
    unfold numericProof at hp
    split at hp
    · contradiction
    · rename_i ls hls
      rw [checkNumeric_exact] at hp
      exact checkProof_sound hp
  · rintro ⟨p⟩
    obtain ⟨ls,hl⟩:=(checkProof_iff f).mpr ⟨p⟩
    exact ⟨Encodable.encode ls,by simp [numericProof,Encodable.encodek,checkNumeric_exact,hl]⟩

-- Exact aggregation PR. The local step, including historical capture-
-- avoiding code substitution, is a separate exact obligation.
theorem numericAdvance_PR
    (H:Primrec₂ codeStep):Primrec₂ numericAdvance:=by
  apply Primrec₂.mk
  simpa [numericAdvance] using
    (option_bind fst (to₂ (option_map
      (H.comp snd (snd.comp fst))
      (to₂ (list_cons.comp snd (snd.comp fst))))))

theorem runNumeric_PR (H:Primrec₂ codeStep):Primrec₂ runNumeric:=by
  apply Primrec₂.mk
  simpa [runNumeric] using
    (list_foldl (α:=Option (List Nat) × List Line) snd fst
        ((numericAdvance_PR H).comp (fst.comp snd) (snd.comp snd)).to₂)

theorem finalCheck_PR:Primrec₂ finalCheck:=by
  apply Primrec₂.mk
  have h:Primrec (fun p:Nat×Option (List Nat)=>
      (p.2.bind List.head?).isSome && decide ((p.2.bind List.head?).getD 0=p.1)):=by
    let head:Nat×Option (List Nat)→Option Nat:=fun p=>p.2.bind List.head?
    have hh:Primrec head:=option_bind snd (list_head?.comp snd).to₂
    exact Primrec.and.comp (option_isSome.comp hh)
      ((Primrec.eq.comp (option_getD.comp hh (const 0)) fst).decide)
  exact h.of_eq (fun ⟨c,s⟩=>by
    cases s with
    | none=>rfl
    | some xs=>cases xs <;> rfl)

theorem checkNumeric_PR (H:Primrec₂ codeStep):Primrec₂ checkNumeric:=
  (finalCheck_PR.comp snd ((runNumeric_PR H).comp (const (some [])) fst)).to₂

#print axioms finalCheck_PR
#print axioms checkNumeric_PR
#print axioms codeStep_exact
#print axioms runNumeric_exact
#print axioms numericProof_iff
#print axioms numericAdvance_PR
#print axioms runNumeric_PR
end ATG.PAResearch.L2677
