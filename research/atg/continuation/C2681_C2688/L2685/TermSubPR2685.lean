import ConstructorsPR2685
import TermSubExact2685
namespace ATG.PAResearch.L2685
open PNP.Meta.PA Primrec
open ATG.PAResearch.L2517
set_option maxHeartbeats 3000000
variable {α:Type} [Primcodable α]
theorem termSubStep_PR {s:α→Nat→PATerm} (H:Primrec₂ s):
    Primrec₂ (fun (p:α×Nat) r=>termSubStep s p.1 p.2 r):=by
  apply Primrec₂.mk
  let q:(α×Nat)×List (Option Nat)→Nat:=fun p=>p.1.2/5
  let t:(α×Nat)×List (Option Nat)→Nat:=fun p=>p.1.2%5
  have hq:Primrec q:=nat_div.comp (snd.comp fst) (const 5)
  have ht:Primrec t:=nat_mod.comp (snd.comp fst) (const 5)
  have hk (k:Nat):PrimrecPred (fun p=>t p=k):=Primrec.eq.comp ht (const k)
  exact Primrec.ite (hk 0) (option_some.comp (term_encode_PR.comp (H.comp (fst.comp fst) hq)))
    (Primrec.ite (hk 1) (Primrec.ite (Primrec.eq.comp hq (const 0)) (const (some 1)) (const none))
    (Primrec.ite (hk 2) ((option_map₁ (tagU_PR 2)).comp (lookup_PR.comp snd hq))
    (Primrec.ite (hk 3) ((branch2_PR 3).comp snd hq)
    (Primrec.ite (hk 4) ((branch2_PR 4).comp snd hq) (const none)))))


theorem substTermNum_PR {s:α→Nat→PATerm} (H:Primrec₂ s):
    Primrec₂ (substTermNum s):=by
  apply nat_strong_rec (g:=fun a r=>some (termSubStep s a r.length r))
  · exact (option_some.comp ((termSubStep_PR H).comp (Primrec.pair fst (list_length.comp snd)) snd)).to₂
  · intro a n; simp [termSubStep_exact]


theorem substTerm_PR {s:α→Nat→PATerm} (H:Primrec₂ s):
    Primrec₂ (fun a t=>substT (s a) t):=by
  have hh:Primrec (fun p:α×PATerm=>(substTermNum s p.1 (gnumTerm p.2))):=
    (substTermNum_PR H).comp fst (term_encode_PR.comp snd)
  have he:Primrec (fun p:α×PATerm=>some (gnumTerm (substT (s p.1) p.2))):=
    hh.of_eq (by intro p; simp [substTermNum,decodeTerm_gnumTerm])
  exact Primrec₂.encode_iff.mp (Primrec.option_some_iff.mp he).to₂

#print axioms termSubStep_PR
#print axioms substTermNum_PR
#print axioms substTerm_PR
end ATG.PAResearch.L2685
