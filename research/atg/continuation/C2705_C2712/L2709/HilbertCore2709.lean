import PlusKernel2709
namespace ATG.PAResearch.L2709
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669 ATG.PAResearch.L2701
set_option maxHeartbeats 2000000

-- Explicit classical Hilbert presentation of first-order PA in the
-- existing de Bruijn pure arithmetic language. K,S,C classical basis;
-- quantifier instantiation, distribution/shift, theorem generalization;
-- equality substitution, ∃ duality, literal Peano axioms and full induction.
-- We prove an exact syntactic equivalence to PAProofPlus below. The
-- external identification with a textbook presentation uses the usual
-- classical first-order Hilbert completeness theorem, not claimed a
-- machine-checked completeness theorem in this module.
inductive HilbertPA : DFormula→Type where
  | k (f g:DFormula):HilbertPA (.imp f (.imp g f))
  | s (f g h:DFormula):HilbertPA (.imp (.imp f (.imp g h)) (.imp (.imp f g) (.imp f h)))
  | c (f g:DFormula):HilbertPA (literalClassicalC f g)
  | mp {f g:DFormula}:HilbertPA (.imp f g)→HilbertPA f→HilbertPA g
  | refl (t:PATerm):HilbertPA (.eq t t)
  | eq_sub (f:DFormula) (s t:PATerm):HilbertPA (.imp (.eq s t) (.imp (instAny f s) (instAny f t)))
  | peano (f:DFormula):f∈PeanoAxioms→HilbertPA f
  | induction (f:DFormula):HilbertPA (inductionSentence f)
  | all_intro {f:DFormula}:HilbertPA f→HilbertPA (.all f)
  | all_elim (f:DFormula) (t:PATerm):HilbertPA (.imp (.all f) (instAny f t))
  | all_distrib (f g:DFormula):HilbertPA (.imp (.all (.imp f g)) (.imp (.all f) (.all g)))
  | all_shift (f g:DFormula):HilbertPA (.imp (.all (.imp (liftFormula f) g)) (.imp f (.all g)))
  | ex_dual (f:DFormula):HilbertPA (.imp (.neg (.all (.neg f))) (.ex f))
  | ex_dual_rev (f:DFormula):HilbertPA (.imp (.ex f) (.neg (.all (.neg f))))

def hilbert_ident (f:DFormula):HilbertPA (.imp f f):=
  .mp (.mp (.s f (.imp f f) f) (.k f (.imp f f))) (.k f f)

-- Local propositional deduction theorem, no generalization under open
-- assumptions and no appeal to a propositional completeness oracle.
inductive HLocal (Γ:List DFormula):DFormula→Type where
  | closed {f:DFormula}:HilbertPA f→HLocal Γ f
  | hyp {f:DFormula}:f∈Γ→HLocal Γ f
  | mp {f g:DFormula}:HLocal Γ (.imp f g)→HLocal Γ f→HLocal Γ g

def local_lift {Γ:List DFormula} (a:DFormula) {f:DFormula} (p:HLocal Γ f):
    HLocal Γ (.imp a f):=
  .mp (.closed (.k f a)) p

theorem discharge {Γ:List DFormula} {a b:DFormula} (p:HLocal (a::Γ) b):
    Nonempty (HLocal Γ (.imp a b)):=by
  induction p with
  | closed p=>exact ⟨local_lift a (.closed p)⟩
  | @hyp f h=>
    rcases List.mem_cons.mp h with hf|hf
    · subst f;exact ⟨.closed (hilbert_ident _)⟩
    · exact ⟨local_lift a (.hyp hf)⟩
  | @mp f g p q ihp ihq=>
    obtain ⟨p'⟩:=ihp;obtain ⟨q'⟩:=ihq
    exact ⟨.mp (.mp (.closed (.s a f g)) p') q'⟩

theorem local_empty {f:DFormula} (p:HLocal [] f):Nonempty (HilbertPA f):=by
  induction p with
  | closed p=>exact ⟨p⟩
  | hyp h=>simp at h
  | mp p q ihp ihq=>obtain ⟨p'⟩:=ihp;obtain ⟨q'⟩:=ihq;exact ⟨.mp p' q'⟩

theorem hilbert_explosion (f g:DFormula):
    Nonempty (HilbertPA (.imp (.neg f) (.imp f g))):=by
  have p:HLocal [.neg f] (.imp f g):=
    .mp (.closed (.c f g)) (.mp (.closed (.k (.neg f) (.neg g))) (.hyp (by simp)))
  obtain ⟨q⟩:=discharge p
  exact local_empty q

theorem hilbert_dn (f:DFormula):Nonempty (HilbertPA (.imp (.neg (.neg f)) f)):=by
  obtain ⟨ex⟩:=hilbert_explosion (.neg f) (.neg (.neg (.neg f)))
  let a:=DFormula.neg (.neg f)
  have p:HLocal [a] (.imp (.neg f) (.neg (.neg (.neg f)))):=
    .mp (.closed ex) (.hyp (by simp [a]))
  have q:HLocal [a] (.imp a f):=.mp (.closed (.c a f)) p
  have r:HLocal [a] f:=.mp q (.hyp (by simp [a]))
  obtain ⟨rr⟩:=discharge r
  exact local_empty rr

theorem hilbert_dni (f:DFormula):Nonempty (HilbertPA (.imp f (.neg (.neg f)))):=by
  obtain ⟨p⟩:=hilbert_dn (.neg f)
  exact ⟨.mp (.c f (.neg (.neg f))) p⟩

theorem hilbert_comp {f g h:DFormula} (p:HilbertPA (.imp f g)) (q:HilbertPA (.imp g h)):
    Nonempty (HilbertPA (.imp f h)):=by
  have r:HLocal [f] h:=.mp (.closed q) (.mp (.closed p) (.hyp (by simp)))
  obtain ⟨rr⟩:=discharge r
  exact local_empty rr

theorem hilbert_contra {f g:DFormula} (p:HilbertPA (.imp f g)):
    Nonempty (HilbertPA (.imp (.neg g) (.neg f))):=by
  obtain ⟨df⟩:=hilbert_dn f
  obtain ⟨dg⟩:=hilbert_dni g
  obtain ⟨q⟩:=hilbert_comp df p
  obtain ⟨r⟩:=hilbert_comp q dg
  exact ⟨.mp (.c (.neg g) (.neg f)) r⟩

theorem hilbert_ex_intro (f:DFormula) (t:PATerm):
    Nonempty (HilbertPA (.imp (instAny f t) (.ex f))):=by
  have p:HilbertPA (.imp (.all (.neg f)) (.neg (instAny f t))) :=.all_elim (.neg f) t
  obtain ⟨q⟩:=hilbert_contra p
  obtain ⟨d⟩:=hilbert_dni (instAny f t)
  obtain ⟨r⟩:=hilbert_comp d q
  exact hilbert_comp r (.ex_dual f)

theorem hilbert_embeds {f:DFormula} (p:HilbertPA f):Nonempty (PAProofPlus f):=by
  induction p with
  | k f g=>exact ⟨.k f g⟩
  | s f g h=>exact ⟨.s f g h⟩
  | c f g=>exact ⟨.classicalC f g⟩
  | mp p q ihp ihq=>obtain ⟨p⟩:=ihp;obtain ⟨q⟩:=ihq;exact ⟨.mp p q⟩
  | refl t=>exact ⟨.refl t⟩
  | eq_sub f s t=>exact ⟨.eq_sub f s t⟩
  | peano f h=>exact ⟨.peano f h⟩
  | induction f=>exact ⟨.induction f⟩
  | all_intro p ih=>obtain ⟨p⟩:=ih;exact ⟨.all_intro p⟩
  | all_elim f t=>exact ⟨.all_elim f t⟩
  | all_distrib f g=>exact ⟨.all_distrib f g⟩
  | all_shift f g=>exact ⟨.all_shift f g⟩
  | ex_dual f=>exact ⟨.ex_dual f⟩
  | ex_dual_rev f=>exact ⟨.ex_dual_rev f⟩

theorem plus_to_hilbert {f:DFormula} (p:PAProofPlus f):Nonempty (HilbertPA f):=by
  induction p with
  | classicalC f g=>exact ⟨.c f g⟩
  | ident f=>exact ⟨hilbert_ident f⟩
  | k f g=>exact ⟨.k f g⟩
  | s f g h=>exact ⟨.s f g h⟩
  | dn f=>exact hilbert_dn f
  | dn_intro f=>exact hilbert_dni f
  | contra f g p ih=>obtain ⟨p⟩:=ih;exact hilbert_contra p
  | mp p q ihp ihq=>obtain ⟨p⟩:=ihp;obtain ⟨q⟩:=ihq;exact ⟨.mp p q⟩
  | refl t=>exact ⟨.refl t⟩
  | eq_sub f s t=>exact ⟨.eq_sub f s t⟩
  | peano f h=>exact ⟨.peano f h⟩
  | induction f=>exact ⟨.induction f⟩
  | all_intro p ih=>obtain ⟨p⟩:=ih;exact ⟨.all_intro p⟩
  | all_elim f t=>exact ⟨.all_elim f t⟩
  | all_distrib f g=>exact ⟨.all_distrib f g⟩
  | all_shift f g=>exact ⟨.all_shift f g⟩
  | ex_intro f t=>exact hilbert_ex_intro f t
  | ex_dual f=>exact ⟨.ex_dual f⟩
  | ex_dual_rev f=>exact ⟨.ex_dual_rev f⟩

theorem plus_hilbert_iff (f:DFormula):Nonempty (PAProofPlus f)↔Nonempty (HilbertPA f):=
  ⟨fun ⟨p⟩=>plus_to_hilbert p,fun ⟨p⟩=>hilbert_embeds p⟩

#print axioms discharge
#print axioms hilbert_dn
#print axioms hilbert_contra
#print axioms hilbert_ex_intro
#print axioms plus_hilbert_iff
end ATG.PAResearch.L2709
