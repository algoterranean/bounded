import PABetaCommon2525
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (teval feval push beta)
variable (A : Arithmetic)

-- Actual pure formula used for finite CRT induction. k,N,B,a,b free.
def rosterD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.ex (.ex (dand (dand
      (dlt .zero (.var 0))
      (dallBelow (.var 2)
        (dand (dvdD (modAtT (.var 5) (.var 0)) (.var 1))
          (.ex (dand
            (dbeta (.var 3) (.var 6) (.var 1) (.var 0))
            (dbeta (.var 7) (.var 8) (.var 1) (.var 0)))))))
      (dallBelow (.succ (.var 3))
        (.imp (dle (.var 3) (.var 0))
          (copD (.var 1) (modAtT (.var 5) (.var 0))))))))

def RosterBody (C:Core A) (N B a b k r M:A.α) : Prop :=
  ltP A A.zero M ∧
    (∀ i,ltP A i k→Dvd A (modAt A B i) M∧
      beta (expanded A C) r B i=beta (expanded A C) a b i) ∧
    (∀ i,ltP A i (A.succ N)→leP A k i→Coprime A M (modAt A B i))

theorem rosterD_internal (C:Core A) (ρ:A.Env) :
    feval (expanded A C) ρ rosterD↔
      (leP A (ρ 0) (ρ 1)→∃ r M,RosterBody A C (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 0) r M) := by
  let H:=expanded_base A C
  unfold rosterD
  change (feval (expanded A C) ρ (dle _ _)→∃ r M,feval (expanded A C) (push M (push r ρ)) (dand (dand _ _) _))↔_
  rw [Arithmetic.dle_eval _ H]
  constructor
  · intro h hk
    obtain ⟨r,M,hh⟩:=h hk
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval _ H,
      Arithmetic.dallBelow_eval _ H,Arithmetic.dallBelow_eval _ H] at hh
    obtain ⟨⟨hm,hpast⟩,hfuture⟩:=hh
    refine ⟨r,M,hm,?_,?_⟩
    · intro i hi
      have hx:=hpast i hi
      rw [Arithmetic.dand_eval,dvdD_internal A C] at hx
      obtain ⟨hd,⟨v,hv⟩⟩:=hx
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval _ H,Arithmetic.dbeta_eval _ H] at hv
      exact ⟨hd,hv.1.symm.trans hv.2⟩
    · intro i hi hik
      have hf:=hfuture i hi
      change feval (expanded A C) (push i (push M (push r ρ))) (dle (.var 3) (.var 0))→
        feval (expanded A C) (push i (push M (push r ρ))) (copD (.var 1) (modAtT (.var 5) (.var 0))) at hf
      rw [Arithmetic.dle_eval _ H,copD_internal A C] at hf
      exact hf hik
  · intro h hk
    obtain ⟨r,M,hm,hpast,hfuture⟩:=h hk
    refine ⟨r,M,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval _ H,
      Arithmetic.dallBelow_eval _ H,Arithmetic.dallBelow_eval _ H]
    refine ⟨⟨hm,?_⟩,?_⟩
    · intro i hi
      obtain ⟨hd,he⟩:=hpast i hi
      rw [Arithmetic.dand_eval,dvdD_internal A C]
      refine ⟨hd,beta (expanded A C) r (ρ 2) i,?_⟩
      rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval _ H,Arithmetic.dbeta_eval _ H]
      exact ⟨rfl,he⟩
    · intro i hi
      change feval (expanded A C) (push i (push M (push r ρ))) (dle (.var 3) (.var 0))→
        feval (expanded A C) (push i (push M (push r ρ))) (copD (.var 1) (modAtT (.var 5) (.var 0)))
      rw [Arithmetic.dle_eval _ H,copD_internal A C]
      exact hfuture i hi

theorem modAt_pos (C:Core A) (b i:A.α) : ltP A A.zero (modAt A b i) :=
  succ_pos A C _

theorem common_moduli_cop (C:Core A) (N B i j:A.α)
    (hdiv:∀ d,leP A d N→ltP A A.zero d→Dvd A d B)
    (hi:ltP A i j) (hj:leP A j N) :
    Coprime A (modAt A B i) (modAt A B j) := by
  obtain ⟨d,hd⟩:=hi
  have hdp:ltP A A.zero (A.succ d):=succ_pos A C _
  have hdl:leP A (A.succ d) N:=by
    have hl:=add_ge_right A C i (A.succ d)
    rw [hd] at hl
    exact le_trans A C _ _ _ hl hj
  exact moduli_cop A C B i j (A.succ d) hd (hdiv _ hdl hdp)

theorem old_residue_lt (C:Core A) (a b B i:A.α) (h:ltP A a B) :
    ltP A (beta (expanded A C) a b i) (modAt A B i) :=
  lt_trans A C _ _ _
    (le_lt_trans A C _ _ _ (beta_residue_bounded A C _ _ _) h)
    (modAt_gt A C _ _)

theorem roster_base (C:Core A) (N B a b:A.α) :
    ∃ r M,RosterBody A C N B a b A.zero r M := by
  refine ⟨A.zero,A.succ A.zero,succ_pos A C _,?_,?_⟩
  · intro i hi
    exact False.elim (not_lt_zero A C _ hi)
  · intro i _ _
    exact cop_one A C _

theorem preserve_residue (C:Core A) (r s M B i:A.α)
    (hm:ltP A A.zero M) (hd:Dvd A (modAt A B i) M) (he:Cong A C M r s) :
    beta (expanded A C) r B i=beta (expanded A C) s B i := by
  change intendedRem A C r (modAt A B i)=intendedRem A C s (modAt A B i)
  have hp:=modAt_pos A C B i
  unfold Cong at he
  rw [←rem_divisor A C r M (modAt A B i) hm hp hd,he,
    rem_divisor A C s M (modAt A B i) hm hp hd]

theorem roster_extend (C:Core A) (N B a b k r M:A.α)
    (hdiv:∀ d,leP A d N→ltP A A.zero d→Dvd A d B)
    (hbig:ltP A a B) (hk:ltP A k N) (h:RosterBody A C N B a b k r M) :
    ∃ s M',RosterBody A C N B a b (A.succ k) s M' := by
  obtain ⟨hm,hpast,hfuture⟩:=h
  let m:=modAt A B k
  have hmp:ltP A A.zero m:=modAt_pos A C B k
  have hc:Coprime A M m:=hfuture k ((lt_succ_le A C _ _).mpr (lt_le A _ _ hk)) (le_refl A C _)
  obtain ⟨s,hsM,hsm⟩:=crt2 A C M m r (beta (expanded A C) a b k) hm hmp hc
  have hself:intendedRem A C (beta (expanded A C) a b k) m=beta (expanded A C) a b k :=
    rem_self A C _ _ hmp (old_residue_lt A C a b B k hbig)
  refine ⟨s,A.mul M m,positive_mul A C _ _ hm hmp,?_,?_⟩
  · intro i hi
    rcases (lt_succ_cases A C i k).mp hi with hlt|he
    · obtain ⟨hd,he⟩:=hpast _ hlt
      exact ⟨dvd_mul_right A C _ _ _ hd,(preserve_residue A C s r M B i hm hd hsM).trans he⟩
    · subst i
      exact ⟨dvd_mul_new A C _ _,hsm.trans hself⟩
  · intro i hi hik
    have hki:ltP A k i:=(succ_le_lt A C _ _).mp hik
    exact cop_mul A C M m _ (modAt_pos A C _ _)
      (hfuture _ hi (lt_le A _ _ hki))
      (common_moduli_cop A C N B k i hdiv hki ((lt_succ_le A C _ _).mp hi))

def rosterEnv (N B a b:A.α) : A.Env
  | 0=>N
  | 1=>B
  | 2=>a
  | 3=>b
  | _=>A.zero

theorem finite_crt_old_rows (C:Core A) (N B a b:A.α)
    (hdiv:∀ d,leP A d N→ltP A A.zero d→Dvd A d B)
    (hbig:ltP A a B) :
    ∃ r M,RosterBody A C N B a b N r M := by
  let ρ:=rosterEnv A N B a b
  have hs:∀ k,feval (expanded A C) (push k ρ) rosterD↔
      (leP A k N→∃ r M,RosterBody A C N B a b k r M) :=
    fun k=>rosterD_internal A C _
  have hb:feval (expanded A C) (push A.zero ρ) rosterD :=
    (hs _).mpr (fun _=>roster_base A C N B a b)
  have step (k:A.α) (hk:feval (expanded A C) (push k ρ) rosterD):
      feval (expanded A C) (push (A.succ k) ρ) rosterD := by
    apply (hs _).mpr
    intro hle
    have hlt:ltP A k N:=(succ_le_lt A C _ _).mp hle
    obtain ⟨r,M,hr⟩:=(hs k).mp hk (lt_le A _ _ hlt)
    exact roster_extend A C N B a b k r M hdiv hbig hlt hr
  exact (hs N).mp (expanded_induction A C rosterD ρ hb step N) (le_refl A C _)

-- THE ENTIRE BETA EXTENSION INTERFACE FROM BARE PA.
theorem expanded_beta (C:Core A) : (expanded A C).BetaExtend where
  singleton := by
    intro x
    refine ⟨x,x,?_⟩
    exact rem_self A C _ _ (modAt_pos A C _ _) (modAt_gt A C _ _)
  append := by
    intro a b n x
    let N:=A.succ n
    obtain ⟨B,hB,hdiv⟩:=common_multiple A C N (A.add a x)
    have ha:ltP A a B:=le_lt_trans A C _ _ _ (add_ge_left A _ _) hB
    have hx:ltP A x B:=le_lt_trans A C _ _ _ (add_ge_right A C _ _) hB
    obtain ⟨r,M,hm,hpast,hfuture⟩:=finite_crt_old_rows A C N B a b hdiv ha
    let m:=modAt A B N
    have hmp:ltP A A.zero m:=modAt_pos A C _ _
    have hc:Coprime A M m:=hfuture _ (lt_self_succ A C _) (le_refl A C _)
    obtain ⟨s,hsM,hsm⟩:=crt2 A C M m r x hm hmp hc
    have hsx:intendedRem A C x m=x:=rem_self A C _ _ hmp (lt_trans A C _ _ _ hx (modAt_gt A C _ _))
    refine ⟨s,B,?_,hsm.trans hsx⟩
    intro i hi
    obtain ⟨hd,he⟩:=hpast _ ((lt_succ_le A C _ _).mpr hi)
    exact (preserve_residue A C s r M B i hm hd hsM).trans he

#print axioms rosterD_internal
#print axioms finite_crt_old_rows
#print axioms expanded_beta
end ATG.PAResearch.L2525
