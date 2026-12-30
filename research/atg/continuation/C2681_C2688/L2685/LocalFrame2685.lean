import ConstructorsPR2685
namespace ATG.PAResearch.L2685
open PNP.Meta.PA Primrec
open ATG.PAResearch.L2677
def decodeCons (x:Nat) (tail:Option (List DFormula)):Option (List DFormula):=
  (decodeDF x).bind (fun f=>tail.map (fun fs=>f::fs))
theorem decodeCons_PR:Primrec₂ decodeCons:=by
  apply Primrec₂.mk
  exact option_bind (form_decode_PR.comp fst)
    (to₂ (option_map (snd.comp fst) (to₂ (list_cons.comp (snd.comp fst) snd))))
theorem decodePrev_PR:Primrec decodePrev:=by
  have hf:Primrec (fun xs:List Nat=>xs.foldr decodeCons (some [])):=
    list_foldr Primrec.id (const (some [])) (decodeCons_PR.comp (fst.comp snd) (snd.comp snd)).to₂
  apply hf.of_eq
  intro xs
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.foldr_cons,ih]
    change (decodeDF x).bind (fun f=>(decodePrev xs).map (fun fs=>f::fs))=(decodeDF x).bind (fun f=>(decodePrev xs).bind (fun fs=>some (f::fs)))
    cases decodeDF x <;> cases decodePrev xs <;> rfl

theorem codeStep_PR_of_line (H:Primrec₂ checkLine):Primrec₂ codeStep:=by
  apply Primrec₂.mk
  exact (option_bind (decodePrev_PR.comp fst)
    (to₂ ((option_map₁ form_encode_PR).comp (H.comp snd (snd.comp fst))))).of_eq (by
      intro p;unfold codeStep
      cases decodePrev p.1 with
      | none=>rfl
      | some xs=>simp only [Option.bind_some,Prod.fst,Prod.snd];cases h:checkLine xs p.2 <;> simp [h])
#print axioms decodeCons_PR
#print axioms decodePrev_PR
#print axioms codeStep_PR_of_line
end ATG.PAResearch.L2685
