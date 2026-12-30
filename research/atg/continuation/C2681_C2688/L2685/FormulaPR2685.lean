import CanonicalPR2685
namespace ATG.PAResearch.L2685
open PNP.Meta.PA Primrec
open ATG.PAResearch.L2677 (pair_PR unpair_PR)
set_option maxHeartbeats 3000000
theorem eqStep_PR:Primrec eqStep:=by
  exact option_bind unpair_PR ((map2_PR 0).comp (canonTerm_PR.comp (fst.comp snd))
    (canonTerm_PR.comp (snd.comp snd))).to₂


theorem formStep_PR:Primrec₂ formStep:=by
  apply Primrec₂.mk
  let q:Nat×List (Option Nat)→Nat:=fun p=>p.1/5
  let t:Nat×List (Option Nat)→Nat:=fun p=>p.1%5
  have hq:Primrec q:=nat_div.comp fst (const 5)
  have ht:Primrec t:=nat_mod.comp fst (const 5)
  have hk (k:Nat):PrimrecPred (fun p=>t p=k):=Primrec.eq.comp ht (const k)
  have hm (k:Nat):Primrec (fun p=>(lookup p.2 (q p)).map (tagU k)):=
    (option_map₁ (tagU_PR k)).comp (lookup_PR.comp snd hq)
  exact Primrec.ite (hk 0) (eqStep_PR.comp hq)
    (Primrec.ite (hk 1) ((branch2_PR 1).comp snd hq)
    (Primrec.ite (hk 2) (hm 2)
    (Primrec.ite (hk 3) (hm 3)
    (Primrec.ite (hk 4) (hm 4) (const none)))))


theorem canonForm_PR:Primrec canonForm:=by
  have h:Primrec₂ (fun (_:Nat) n=>canonForm n):=by
    apply nat_strong_rec (g:=fun (_:Nat) r=>some (formStep r.length r))
    · exact (option_some.comp (formStep_PR.comp (list_length.comp snd) snd)).to₂
    · intro a n
      simp [formStep_exact]
  exact h.comp (const 0) Primrec.id

-- Give the actual arithmetic syntax a Primcodable instance using its
-- historical Gödel numbers and verified canonicalizer.
instance termPrimcodable : Primcodable PATerm where
  encode:=gnumTerm
  decode:=decodeTerm
  encodek:=decodeTerm_gnumTerm
  prim:=Primrec.nat_iff.mp ((Primrec.encode.comp canonTerm_PR).of_eq (by
    intro n
    cases h:decodeTerm n <;> simp [canonTerm,h] <;> rfl))

instance formulaPrimcodable : Primcodable DFormula where
  encode:=gnumDF
  decode:=decodeDF
  encodek:=decodeDF_gnumDF
  prim:=Primrec.nat_iff.mp ((Primrec.encode.comp canonForm_PR).of_eq (by
    intro n
    cases h:decodeDF n <;> simp [canonForm,h] <;> rfl))


#print axioms eqStep_PR
#print axioms formStep_PR
#print axioms canonForm_PR
#print axioms termPrimcodable
#print axioms formulaPrimcodable
end ATG.PAResearch.L2685
