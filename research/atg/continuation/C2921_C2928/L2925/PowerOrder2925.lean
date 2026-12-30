import SupportCompact2917
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open Arithmetic (feval push beta)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "I" => expanded_induction A C

-- Free [i,D,a,c,j]. Actual beta history row ordering.
def rowMonoD2925:DFormula:=
  .imp (dand (dle (.var 4) (.var 0)) (dle (.var 0) (.var 1)))
    (.ex (.ex (dand (dand
      (dbeta (.var 4) (.var 5) (.var 6) (.var 1))
      (dbeta (.var 4) (.var 5) (.var 2) (.var 0)))
      (dle (.var 1) (.var 0)))))
def rowMonoEnv2925(D a c j:A.α):A.Env
  | 0 => D
  | 1 => a
  | 2 => c
  | _ => j

include P in
theorem rowMonoModel2925(i D a c j:A.α):
    feval E (push i (rowMonoEnv2925 A D a c j)) rowMonoD2925↔
      (leP A j i ∧leP A i D→leP A (beta E a c j) (beta E a c i)):=by
  unfold rowMonoD2925
  change (feval E _ (dand _ _)→∃x y,feval E (push y (push x (push i (rowMonoEnv2925 A D a c j)))) (dand _ _))↔_
  rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H]
  constructor
  · intro h hle
    obtain ⟨x,y,hh⟩:=h hle
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H] at hh
    have hx:x=beta E a c j:=hh.1.1
    have hy:y=beta E a c i:=hh.1.2
    exact hx ▸ hy ▸ hh.2
  · intro h hi
    refine ⟨beta E a c j,beta E a c i,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,
      Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H]
    exact ⟨⟨rfl,rfl⟩,h hi⟩

include P in
theorem mulInflates2925(b x:A.α)(hb:leP A (oneA A) b):leP A x (A.mul b x):=by
  have hx:=mul_mono_left A C _ _ x hb
  change leP A (A.mul x (A.succ A.zero)) (A.mul x b) at hx
  rw [mul_one A C,mul_comm A C x b] at hx
  exact hx

include P in
theorem powerRowMono2925(b D a c j i:A.α)(hb:leP A (oneA A) b)
    (hseq:PowSeq A P b D a c)(hji:leP A j i)(hiD:leP A i D):
    leP A (beta E a c j) (beta E a c i):=by
  let ρ:=rowMonoEnv2925 A D a c j
  have h0:feval E (push A.zero ρ) rowMonoD2925:=by
    apply (rowMonoModel2925 A P _ _ _ _ _).mpr
    intro h
    have he:j=A.zero:=le_antisymm A C _ _ h.1 (zero_le A C _)
    subst j
    exact le_refl A C _
  have hs(k:A.α)(hk:feval E (push k ρ) rowMonoD2925):
      feval E (push (A.succ k) ρ) rowMonoD2925:=by
    apply (rowMonoModel2925 A P _ _ _ _ _).mpr
    intro h
    -- split j=succ k or j<succ k, then previous row dominates.
    rcases (le_lt_or_eq A C j (A.succ k)).mp h.1 with hlt|he
    · have hjk:leP A j k:=(lt_succ_le A C _ _).mp hlt
      have hkD:ltP A k D:=(succ_le_lt A C _ _).mp h.2
      have hprev:leP A (beta E a c j) (beta E a c k):=
        (rowMonoModel2925 A P _ _ _ _ _).mp hk ⟨hjk,lt_le A _ _ hkD⟩
      rw [hseq.2 k hkD]
      exact le_trans A C _ _ _ hprev (mulInflates2925 A P _ _ hb)
    · subst j;exact le_refl A C _
  exact (rowMonoModel2925 A P _ _ _ _ _).mp (I rowMonoD2925 ρ h0 hs i) ⟨hji,hiD⟩

include P in
theorem powerGraphMono2925(b d D x y:A.α)(hb:leP A (oneA A) b)
    (hd:leP A d D)(hx:PowGraph A P b d x)(hy:PowGraph A P b D y):leP A x y:=by
  obtain ⟨a,c,hs,rfl⟩:=hy
  have hsmall:PowSeq A P b d a c :=
    ⟨hs.1,fun i hi=>hs.2 i (lt_le_trans A C _ _ _ hi hd)⟩
  obtain ⟨r,s,hr,hrx⟩:=hx
  rw [←hrx,actual_pow_unique A P _ _ _ _ _ _ hr hsmall]
  exact powerRowMono2925 A P b D a c d D hb hs hd (le_refl A C _)

#print axioms rowMonoModel2925
#print axioms powerRowMono2925
#print axioms powerGraphMono2925
end ATG.PAResearch.L2781
