import UnderPR2685
namespace ATG.PAResearch.L2685
open PNP.Meta.PA Primrec ATG.PAResearch.L2669
theorem dand_PR:Primrec₂ dand:=
  (neg_PR.comp (imp_PR.comp fst (neg_PR.comp snd))).to₂

theorem inductionSentence_PR:Primrec inductionSentence:=
  imp_PR.comp
    (dand_PR.comp (instAny_PR.comp Primrec.id (const PATerm.zero))
      (all_PR.comp (imp_PR.comp Primrec.id nextSub_PR)))
    (all_PR.comp Primrec.id)

theorem equalitySub_PR:Primrec (fun p:DFormula×PATerm×PATerm=>
    DFormula.imp (.eq p.2.1 p.2.2) (.imp (instAny p.1 p.2.1) (instAny p.1 p.2.2))):=
  imp_PR.comp (eq_PR.comp (fst.comp snd) (snd.comp snd))
    (imp_PR.comp (instAny_PR.comp fst (fst.comp snd)) (instAny_PR.comp fst (snd.comp snd)))

theorem allShift_PR:Primrec₂ (fun f g=>DFormula.imp (.all (.imp (liftFormula f) g)) (.imp f (.all g))):=
  (imp_PR.comp (all_PR.comp (imp_PR.comp (liftFormula_PR.comp fst) snd))
    (imp_PR.comp fst (all_PR.comp snd))).to₂

theorem allElim_PR:Primrec₂ (fun f t=>DFormula.imp (.all f) (instAny f t)):=
  (imp_PR.comp (all_PR.comp fst) (instAny_PR.comp fst snd)).to₂

theorem exIntro_PR:Primrec₂ (fun f t=>DFormula.imp (instAny f t) (.ex f)):=
  (imp_PR.comp (instAny_PR.comp fst snd) (ex_PR.comp fst)).to₂

#print axioms inductionSentence_PR
#print axioms equalitySub_PR
#print axioms allShift_PR
#print axioms allElim_PR
#print axioms exIntro_PR
end ATG.PAResearch.L2685
