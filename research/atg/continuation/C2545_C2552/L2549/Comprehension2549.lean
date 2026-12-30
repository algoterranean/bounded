import AppendBit2549
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "I" => expanded_induction A C0
local notation "M" => actual_PA_words A P

-- Build marked word from high index down, starting at one (marker).
-- Free k,N,parameters; after z,start,j binders, j0,start1,z2,k3,N4.
def indexMap : TS
  | 0=>.add (.var 1) (.var 0)
  | n+1=>.var (n+5)

def iffD (p q:DFormula) : DFormula := dand (.imp p q) (.imp q p)

def prefixD (f:DFormula) : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (.ex (.ex
      (dand (dand (.eq (.add (.var 0) (.var 2)) (.var 3))
                   (divAt (.var 1) (.var 2) (.succ .zero)))
          (dallBelow (.var 2)
            (iffD (bitD (.var 2) (.var 0)) (substF indexMap f))))))

theorem prefixD_eval (f:DFormula) (k N:A.α) (ρ:A.Env) :
    feval E (push k (push N ρ)) (prefixD f) ↔
      (leP A k N→∃z s, A.add s k=N ∧ divRel E Q z k (oneA A) ∧
        ∀j,ltP A j k→ ((M).bit j z ↔ feval E (push (A.add s j) ρ) f)) := by
  unfold prefixD
  change (feval E _ (dle (.var 0) (.var 1))→∃z s,
    feval E (push s (push z (push k (push N ρ)))) (dand _ _))↔_
  rw [Arithmetic.dle_eval E H]
  have h (z s:A.α) :
      feval E (push s (push z (push k (push N ρ))))
        (dand (dand (.eq (.add (.var 0) (.var 2)) (.var 3))
                   (divAt (.var 1) (.var 2) (.succ .zero)))
          (dallBelow (.var 2)
            (iffD (bitD (.var 2) (.var 0)) (substF indexMap f)))) ↔
      A.add s k=N ∧ divRel E Q z k (oneA A) ∧
      ∀j,ltP A j k→((M).bit j z↔feval E (push (A.add s j) ρ) f) := by
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,divAt_eval A P,Arithmetic.dallBelow_eval E H]
    have h' (j:A.α) :
        feval E (push j (push s (push z (push k (push N ρ)))))
          (iffD (bitD (.var 2) (.var 0)) (substF indexMap f)) ↔
        ((M).bit j z ↔ feval E (push (A.add s j) ρ) f) := by
      unfold iffD
      rw [Arithmetic.dand_eval]
      change ((feval E _ (bitD _ _)→feval E _ (substF _ _))∧
              (feval E _ (substF _ _)→feval E _ (bitD _ _)))↔_
      rw [bitD_internal E H Q,Arithmetic.substF_eval]
      have he : Arithmetic.envT E (push j (push s (push z (push k (push N ρ))))) indexMap =
        push (A.add s j) ρ := by
        funext i; cases i <;> rfl
      rw [he]
      exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
    simp only [h',and_assoc]
    rfl
  simp only [h]
  rfl

theorem actual_marked_comprehension (f:DFormula) (N:A.α) (ρ:A.Env) :
    ∃z:A.α, (M).length z=A.succ N ∧
      (∀j,ltP A j N→((M).bit j z↔feval E (push j ρ) f)) ∧
      (M).bit N z := by
  classical
  have h0:feval E (push A.zero (push N ρ)) (prefixD f) := by
    apply (prefixD_eval A P f _ _ _).mpr
    intro _
    exact ⟨oneA A,N,(C0).add0 _, (div_at_zero A P _ _).mpr rfl,
      fun j hj=>False.elim (not_lt_zero A C0 _ hj)⟩
  have step (k:A.α) (hk:feval E (push k (push N ρ)) (prefixD f)) :
      feval E (push (A.succ k) (push N ρ)) (prefixD f) := by
    apply (prefixD_eval A P f _ _ _).mpr
    intro hkn
    have hkl:ltP A k N := (succ_le_lt A C0 _ _).mp hkn
    obtain ⟨z,s,hs,hz,hbits⟩:=(prefixD_eval A P f k N ρ).mp hk (lt_le A _ _ hkl)
    have hsn:s≠A.zero := by
      intro he
      rw [he,zero_add A C0] at hs
      exact lt_not_le A C0 _ _ hkl (hs ▸ ATG.PAResearch.L2525.le_refl A C0 k)
    obtain ⟨s',he⟩:=(zero_or_succ A C0 s).resolve_left hsn
    let r:=if feval E (push s' ρ) f then oneA A else A.zero
    have hr:r=A.zero∨r=oneA A := by by_cases hf:feval E (push s' ρ) f <;> simp [r,hf]
    refine ⟨prependBit A z r,s',?_,prepend_highest A P _ _ _ hr hz,?_⟩
    · rw [he,succ_add A C0] at hs
      rw [(C0).addS]
      exact hs
    · intro j hj
      rcases zero_or_succ A C0 j with rfl|⟨u,rfl⟩
      · rw [prepend_bit_zero A P _ _ hr,(C0).add0]
        by_cases hf:feval E (push s' ρ) f
        · simp [r,hf]
        · simp [r,hf]; exact Ne.symm ((C0).noZero A.zero)
      · have hu:ltP A u k := by
          obtain ⟨w,hw⟩:=hj
          rw [succ_add A C0] at hw
          exact ⟨w,(C0).inj _ _ hw⟩
        rw [prepend_bit_succ A P _ _ _ hr,hbits u hu,he,succ_add A C0,(C0).addS]
  obtain ⟨z,s,hs,hz,hbits⟩:=(prefixD_eval A P f N N ρ).mp
    (I (prefixD f) (push N ρ) h0 step N) (ATG.PAResearch.L2525.le_refl A C0 _)
  have hzero:s=A.zero := by
    rw [add_comm A C0] at hs
    exact add_cancel_left A C0 _ _ N (hs.trans ((C0).add0 N).symm)
  have hlen:A.succ N=(M).length z:=
    (actualWordGraphs E H (expanded_beta A C0) I Q (expanded_length_laws A C0)).len_exact _ _ |>.mp
      (Or.inr ⟨N,rfl,hz⟩)
  refine ⟨z,hlen.symm,?_,actual_last_bit A P z N hlen.symm⟩
  intro j hj
  have hh:=hbits j hj
  rwa [hzero,zero_add A C0] at hh

#print axioms prefixD_eval
#print axioms actual_marked_comprehension
end ATG.PAResearch.L2549
