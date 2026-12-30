import PlusNumeric2701
namespace ATG.PAResearch.L2709
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669 ATG.PAResearch.L2701
open Arithmetic (feval teval push)
set_option maxHeartbeats 2000000

-- Corrected actual classical proof calculus. Separate from original
-- candidate: tag18 realizes the genuinely classical Hilbert C schema.
inductive PAProofPlus : DFormula→Type where
  | classicalC (f g:DFormula):PAProofPlus (literalClassicalC f g)
  | ident (f:DFormula):PAProofPlus (.imp f f)
  | k (f g:DFormula):PAProofPlus (.imp f (.imp g f))
  | s (f g h:DFormula):PAProofPlus (.imp (.imp f (.imp g h)) (.imp (.imp f g) (.imp f h)))
  | dn (f:DFormula):PAProofPlus (.imp (.neg (.neg f)) f)
  | dn_intro (f:DFormula):PAProofPlus (.imp f (.neg (.neg f)))
  | contra (f g:DFormula):PAProofPlus (.imp f g)→PAProofPlus (.imp (.neg g) (.neg f))
  | mp {f g:DFormula}:PAProofPlus (.imp f g)→PAProofPlus f→PAProofPlus g
  | refl (t:PATerm):PAProofPlus (.eq t t)
  | eq_sub (f:DFormula) (s t:PATerm):
      PAProofPlus (.imp (.eq s t) (.imp (instAny f s) (instAny f t)))
  | peano (f:DFormula):f∈PeanoAxioms→PAProofPlus f
  | induction (f:DFormula):PAProofPlus (inductionSentence f)
  | all_intro {f:DFormula}:PAProofPlus f→PAProofPlus (.all f)
  | all_elim (f:DFormula) (t:PATerm):PAProofPlus (.imp (.all f) (instAny f t))
  | all_distrib (f g:DFormula):PAProofPlus (.imp (.all (.imp f g)) (.imp (.all f) (.all g)))
  | all_shift (f g:DFormula):PAProofPlus (.imp (.all (.imp (liftFormula f) g)) (.imp f (.all g)))
  | ex_intro (f:DFormula) (t:PATerm):PAProofPlus (.imp (instAny f t) (.ex f))
  | ex_dual (f:DFormula):PAProofPlus (.imp (.neg (.all (.neg f))) (.ex f))
  | ex_dual_rev (f:DFormula):PAProofPlus (.imp (.ex f) (.neg (.all (.neg f))))

theorem paProofPlus_sound (A:Arithmetic) (P:ModelsPA A):
    ∀{f:DFormula},PAProofPlus f→∀ρ:A.Env,feval A ρ f
  | _,.classicalC f g,ρ=>literalClassicalC_valid A ρ f g
  | _,.ident _,_=>fun h=>h
  | _,.k _ _,_=>fun h _=>h
  | _,.s _ _ _,_=>fun h1 h2 h=>h1 h (h2 h)
  | _,.dn _,_=>fun h=>Classical.byContradiction h
  | _,.dn_intro _,_=>fun h hn=>hn h
  | _,.contra _ _ p,ρ=>fun hn hf=>hn (paProofPlus_sound A P p ρ hf)
  | _,.mp p q,ρ=>paProofPlus_sound A P p ρ (paProofPlus_sound A P q ρ)
  | _,.refl _,_=>rfl
  | _,.eq_sub f s t,ρ=>by
    intro he hs
    have ht:teval A ρ s=teval A ρ t:=he
    apply (instAny_eval A f t ρ).mpr
    rw [←ht]
    exact (instAny_eval A f s ρ).mp hs
  | _,.peano f h,ρ=>P.1 f h ρ
  | _,.induction f,ρ=>inductionSentence_valid A P f ρ
  | _,.all_intro p,ρ=>fun x=>paProofPlus_sound A P p (push x ρ)
  | _,.all_elim f t,ρ=>fun h=>(instAny_eval A f t ρ).mpr (h (teval A ρ t))
  | _,.all_distrib _ _,_=>fun h h₁ x=>h x (h₁ x)
  | _,.all_shift f g,ρ=>fun h hf x=>h x ((liftFormula_eval A f x ρ).mpr hf)
  | _,.ex_intro f t,ρ=>fun h=>⟨teval A ρ t,(instAny_eval A f t ρ).mp h⟩
  | _,.ex_dual f,ρ=>by
    classical
    intro h
    exact Classical.byContradiction (fun hn=>h (fun x hx=>hn ⟨x,hx⟩))
  | _,.ex_dual_rev _,_=>fun ⟨x,hx⟩ h=>h x hx


theorem oldProof_embeds {f:DFormula} (p:PAProof f):Nonempty (PAProofPlus f):=by
  induction p with
  | ident f=>exact ⟨.ident f⟩
  | k f g=>exact ⟨.k f g⟩
  | s f g h=>exact ⟨.s f g h⟩
  | dn f=>exact ⟨.dn f⟩
  | dn_intro f=>exact ⟨.dn_intro f⟩
  | contra f g p ih=>obtain ⟨p⟩:=ih;exact ⟨.contra f g p⟩
  | mp p q ihp ihq=>obtain ⟨p⟩:=ihp;obtain ⟨q⟩:=ihq;exact ⟨.mp p q⟩
  | refl t=>exact ⟨.refl t⟩
  | eq_sub f s t=>exact ⟨.eq_sub f s t⟩
  | peano f h=>exact ⟨.peano f h⟩
  | induction f=>exact ⟨.induction f⟩
  | all_intro p ih=>obtain ⟨p⟩:=ih;exact ⟨.all_intro p⟩
  | all_elim f t=>exact ⟨.all_elim f t⟩
  | all_distrib f g=>exact ⟨.all_distrib f g⟩
  | all_shift f g=>exact ⟨.all_shift f g⟩
  | ex_intro f t=>exact ⟨.ex_intro f t⟩
  | ex_dual f=>exact ⟨.ex_dual f⟩
  | ex_dual_rev f=>exact ⟨.ex_dual_rev f⟩

#print axioms paProofPlus_sound
#print axioms oldProof_embeds
end ATG.PAResearch.L2709
