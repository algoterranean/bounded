import PairPR2677
import CanonicalExact2685
namespace ATG.PAResearch.L2685
open PNP.Meta.PA Primrec
open ATG.PAResearch.L2677 (pair_PR unpair_PR)
set_option maxHeartbeats 3000000
theorem tagU_PR (k:Nat):Primrec (tagU k):=
  nat_add.comp (nat_mul.comp (const 5) Primrec.id) (const k)

theorem tagB_PR (k:Nat):Primrec₂ (tagB k):=
  ((tagU_PR k).comp (Primrec₂.uncurry.mpr pair_PR)).to₂


theorem lookup_PR:Primrec₂ lookup:=
  (option_getD.comp (Primrec₂.uncurry.mpr list_getElem?) (const none)).to₂


theorem map2_PR (k:Nat):Primrec₂ (map2 k):=by
  apply Primrec₂.mk
  exact option_bind fst (to₂ (option_map (snd.comp fst) (to₂ ((tagB_PR k).comp (snd.comp fst) snd))))


theorem branch2_PR (k:Nat):Primrec₂ (branch2 k):=by
  apply Primrec₂.mk
  exact option_bind (unpair_PR.comp snd) ((map2_PR k).comp
    (lookup_PR.comp (fst.comp fst) (fst.comp snd))
    (lookup_PR.comp (fst.comp fst) (snd.comp snd))).to₂


theorem termStep_PR:Primrec₂ termStep:=by
  apply Primrec₂.mk
  let q:Nat×List (Option Nat)→Nat:=fun p=>p.1/5
  let t:Nat×List (Option Nat)→Nat:=fun p=>p.1%5
  have hq:Primrec q:=nat_div.comp fst (const 5)
  have ht:Primrec t:=nat_mod.comp fst (const 5)
  have hk (k:Nat):PrimrecPred (fun p=>t p=k):=Primrec.eq.comp ht (const k)
  exact Primrec.ite (hk 0) (option_some.comp ((tagU_PR 0).comp hq))
    (Primrec.ite (hk 1) (Primrec.ite (Primrec.eq.comp hq (const 0)) (const (some 1)) (const none))
    (Primrec.ite (hk 2) (option_map₁ (tagU_PR 2) |>.comp (lookup_PR.comp snd hq))
    (Primrec.ite (hk 3) ((branch2_PR 3).comp snd hq)
    (Primrec.ite (hk 4) ((branch2_PR 4).comp snd hq) (const none)))))


theorem canonTerm_PR:Primrec canonTerm:=by
  have h:Primrec₂ (fun (_:Nat) n=>canonTerm n):=by
    apply nat_strong_rec (g:=fun (_:Nat) r=>some (termStep r.length r))
    · exact (option_some.comp (termStep_PR.comp (list_length.comp snd) snd)).to₂
    · intro a n
      simp [termStep_exact]
  exact h.comp (const 0) Primrec.id


#print axioms tagU_PR
#print axioms tagB_PR
#print axioms lookup_PR
#print axioms map2_PR
#print axioms branch2_PR
#print axioms termStep_PR
#print axioms canonTerm_PR
end ATG.PAResearch.L2685
