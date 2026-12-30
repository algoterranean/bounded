import ClassicalLine2701
import TotalPR2701
import ActualProofFormula2693
namespace ATG.PAResearch.L2701
open PNP.Meta.PA Primrec ATG.PAResearch.L2677 ATG.PAResearch.L2685 ATG.PAResearch.L2693

def codeStepPlus (prev:List Nat) (l:Line):Option Nat:=do
  let ps ← decodePrev prev
  let f ← checkLinePlus ps l
  pure (gnumDF f)
theorem codeStepPlus_PR:Primrec₂ codeStepPlus:=by
  apply Primrec₂.mk
  exact (option_bind (decodePrev_PR.comp fst)
    (to₂ ((option_map₁ form_encode_PR).comp (checkLinePlus_PR.comp snd (snd.comp fst))))).of_eq (by
      intro p;unfold codeStepPlus
      cases decodePrev p.1 with
      | none=>rfl
      | some xs=>simp only [Option.bind_some,Prod.fst,Prod.snd];cases h:checkLinePlus xs p.2 <;> simp [h])

def numericAdvancePlus (state:Option (List Nat)) (l:Line):Option (List Nat):=do
  let prev ← state
  (codeStepPlus prev l).map (fun r=>r::prev)
theorem numericAdvancePlus_PR:Primrec₂ numericAdvancePlus:=by
  apply Primrec₂.mk
  exact option_bind fst (to₂ (option_map (codeStepPlus_PR.comp snd (snd.comp fst))
    (to₂ (list_cons.comp snd (snd.comp fst)))))

def runNumericPlus (initial:Option (List Nat)) (ls:List Line):Option (List Nat):=
  ls.foldl numericAdvancePlus initial
theorem runNumericPlus_PR:Primrec₂ runNumericPlus:=by
  apply Primrec₂.mk
  exact list_foldl (α:=Option (List Nat) × List Line) snd fst
    ((numericAdvancePlus_PR).comp (fst.comp snd) (snd.comp snd)).to₂

def checkNumericPlus (ls:List Line) (c:Nat):Bool:=finalCheck c (runNumericPlus (some []) ls)
theorem checkNumericPlus_PR:Primrec₂ checkNumericPlus:=
  (finalCheck_PR.comp snd (runNumericPlus_PR.comp (const (some [])) fst)).to₂

def numericProofPlus (p c:Nat):Bool:=
  match Encodable.decode (α:=List Line) p with
  | none=>false
  | some ls=>checkNumericPlus ls c
theorem numericProofPlus_PR:Primrec₂ numericProofPlus:=by
  apply Primrec₂.mk
  exact (checkNumericPlus_PR.comp ((Primrec.ofNat (List Line)).comp fst) snd).of_eq (by intro p;simp [numericProofPlus])

def checkerNatPlus (n:Nat):Nat:=if numericProofPlus n.unpair.1 n.unpair.2 then 1 else 0
theorem checkerNatPlus_PR:Nat.Primrec checkerNatPlus:=by
  apply (Primrec₂.unpaired'.mpr ((Primrec.cond (Primrec₂.uncurry.mpr numericProofPlus_PR)
    (const 1) (const 0)).to₂)).of_eq
  intro n;unfold checkerNatPlus Nat.unpaired;simp only [Function.uncurry]
  cases numericProofPlus n.unpair.1 n.unpair.2 <;> rfl

theorem checkerPlus_total_graph:∃G:StandardGraph checkerNatPlus,ModelTotal G:=
  actual_PR_total_graph checkerNatPlus checkerNatPlus_PR

#print axioms codeStepPlus_PR
#print axioms numericProofPlus_PR
#print axioms checkerNatPlus_PR
#print axioms checkerPlus_total_graph
end ATG.PAResearch.L2701
