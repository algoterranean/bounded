import ClockExtract2541
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

-- Literal primitive-recursive exponentiation history, with variable
-- possibly nonstandard internal exponent. No exponentiation symbol.
def powD : DFormula :=
  .ex (.ex (dand (dbeta (.var 1) (.var 0) .zero (.succ .zero))
    (dallBelow (.var 2) (.ex (.ex
      (dand (dand (dbeta (.var 4) (.var 3) (.var 2) (.var 1))
                  (dbeta (.var 4) (.var 3) (.succ (.var 2)) (.var 0)))
            (.eq (.var 0) (.mul (.var 6) (.var 1)))))))))

def PowSeq (b d a c:A.α) : Prop :=
  beta E a c A.zero=oneA A ∧
  ∀i,ltP A i d→beta E a c (A.succ i)=A.mul b (beta E a c i)

theorem powD_eval (b d:A.α) :
    feval E (push d (fun _=>b)) powD ↔ ∃ a c,PowSeq A P b d a c := by
  unfold powD PowSeq
  change (∃ a c,feval E (push c (push a (push d (fun _=>b)))) (dand _ _)) ↔ _
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  constructor
  · rintro ⟨a,c,h0,h⟩
    refine ⟨a,c,h0.symm,?_⟩
    intro i hi
    obtain ⟨u,v,hv⟩:=h i hi
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H] at hv
    have hu : u=beta E a c i := hv.1.1
    have hv':v=beta E a c (A.succ i):=hv.1.2
    have he:v=A.mul b u:=hv.2
    rw [←hv',he,hu]
  · rintro ⟨a,c,h0,h⟩
    refine ⟨a,c,h0.symm,?_⟩
    intro i hi
    refine ⟨beta E a c i,beta E a c (A.succ i),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H]
    exact ⟨⟨rfl,rfl⟩,h i hi⟩

theorem actual_pow_total (b d:A.α) : ∃a c,PowSeq A P b d a c := by
  obtain ⟨a,c,h⟩:=(B).singleton (oneA A)
  have hb:feval E (push A.zero (fun _=>b)) powD :=
    (powD_eval A P b _).mpr ⟨a,c,h,fun i hi=>False.elim (not_lt_zero A C0 i hi)⟩
  have hs (k:A.α) (hk:feval E (push k (fun _=>b)) powD) :
      feval E (push (A.succ k) (fun _=>b)) powD := by
    obtain ⟨a,c,h0,hs⟩:=(powD_eval A P b k).mp hk
    obtain ⟨r,s,hprev,hnew⟩:=(B).append a c k (A.mul b (beta E a c k))
    apply (powD_eval A P b _).mpr
    refine ⟨r,s,(hprev _ (zero_le A C0 _)).trans h0,?_⟩
    intro i hi
    rcases (lt_succ_cases A C0 _ _).mp hi with hlt|rfl
    · rw [hprev _ ((succ_le_lt A C0 _ _).mpr hlt),hprev _ (lt_le A _ _ hlt)]
      exact hs _ hlt
    · change beta E r s (A.succ i)=A.mul b (beta E a c i) at hnew
      rw [hnew,hprev _ (ATG.PAResearch.L2525.le_refl A C0 _)]
  exact (powD_eval A P b d).mp (I powD (fun _=>b) hb hs d)

theorem actual_pow_unique (b d a c r s:A.α) (h:PowSeq A P b d a c) (h':PowSeq A P b d r s) :
    beta E a c d=beta E r s d :=
  histories_unique E H I d a c r s (fun _ x=>A.mul b x)
    (h.1.trans h'.1.symm) h.2 h'.2 d (ATG.PAResearch.L2525.le_refl A C0 _)

-- Canonical internal exponentiation graph (unique output).
def PowGraph (b d y:A.α) : Prop := ∃a c,PowSeq A P b d a c ∧ beta E a c d=y

theorem pow_graph_total_unique (b d:A.α) : ∃y,PowGraph A P b d y ∧
    ∀ y',PowGraph A P b d y'→y'=y := by
  obtain ⟨a,c,h⟩:=actual_pow_total A P b d
  refine ⟨beta E a c d,⟨a,c,h,rfl⟩,?_⟩
  rintro y ⟨r,s,h',hy⟩
  rw [←hy]
  exact actual_pow_unique A P b d r s a c h' h

#print axioms powD_eval
#print axioms actual_pow_total
#print axioms pow_graph_total_unique
end ATG.PAResearch.L2541
