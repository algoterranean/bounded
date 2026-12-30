import TermSubPR2685
import FormSubExact2685
namespace ATG.PAResearch.L2685
open PNP.Meta.PA Primrec
open ATG.PAResearch.L2517
open ATG.PAResearch.L2677 (unpair_PR)
set_option maxHeartbeats 3000000
variable {α:Type} [Primcodable α]

theorem children_PR:Primrec (@children α):=by
  let q:FormParam α→Nat:=fun p=>p.2.2/5
  let t:FormParam α→Nat:=fun p=>p.2.2%5
  have hq:Primrec q:=nat_div.comp (snd.comp snd) (const 5)
  have ht:Primrec t:=nat_mod.comp (snd.comp snd) (const 5)
  have hk (k:Nat):PrimrecPred (fun p=>t p=k):=Primrec.eq.comp ht (const k)
  have hm:Primrec (fun p=>Option.casesOn (motive:=fun _=>List (FormParam α)) (unpair (q p)) [] (fun ab=>[(p.1,p.2.1,ab.1),(p.1,p.2.1,ab.2)])):=by
    have hh:Primrec (fun p:FormParam α × (Nat×Nat)=>[(p.1.1,p.1.2.1,p.2.1),(p.1.1,p.1.2.1,p.2.2)]):=
      list_cons.comp (Primrec.pair (fst.comp fst) (Primrec.pair (fst.comp (snd.comp fst)) (fst.comp snd)))
        (list_cons.comp (Primrec.pair (fst.comp fst) (Primrec.pair (fst.comp (snd.comp fst)) (snd.comp snd))) (const []))
    exact option_casesOn (unpair_PR.comp hq) (const []) hh.to₂
  have h2:Primrec (fun p:FormParam α=>[(p.1,p.2.1,q p)]):=
    list_cons.comp (Primrec.pair fst (Primrec.pair (fst.comp snd) hq)) (const [])
  have h34:Primrec (fun p:FormParam α=>[(p.1,p.2.1+1,q p)]):=
    list_cons.comp (Primrec.pair fst (Primrec.pair (Primrec.succ.comp (fst.comp snd)) hq)) (const [])
  apply (Primrec.ite (hk 1) hm (Primrec.ite (hk 2) h2 (Primrec.ite ((hk 3).or (hk 4)) h34 (const [])))).of_eq
  intro p
  unfold children
  dsimp [q,t] at *
  split
  · cases unpair (p.2.2/5) <;> rfl
  · rfl

theorem formSubEq_PR {s:α→Nat→TS} (H:Primrec₂ (fun (p:α×Nat) i=>s p.1 p.2 i)):
    Primrec₂ (fun (p:α×Nat) n=>formSubEq s p.1 p.2 n):=by
  apply Primrec₂.mk
  have hs:=substTermNum_PR H
  have h:(Primrec (fun p:((α×Nat)×Nat)×(Nat×Nat)=>
      map2 0 (substTermNum (fun (q:α×Nat)=>s q.1 q.2) p.1.1 p.2.1)
      (substTermNum (fun (q:α×Nat)=>s q.1 q.2) p.1.1 p.2.2))):=
      (map2_PR 0).comp (hs.comp (fst.comp fst) (fst.comp snd))
        (hs.comp (fst.comp fst) (snd.comp snd))
  exact (option_bind (unpair_PR.comp snd) h.to₂).of_eq (by
    intro p;unfold formSubEq
    cases unpair p.2 <;> rfl)

theorem formSubStep_PR {s:α→Nat→TS} (H:Primrec₂ (fun (p:α×Nat) i=>s p.1 p.2 i)):
    Primrec₂ (formSubStep s):=by
  apply Primrec₂.mk
  let q:FormParam α × List (Option Nat)→Nat:=fun p=>p.1.2.2/5
  let t:FormParam α × List (Option Nat)→Nat:=fun p=>p.1.2.2%5
  have hq:Primrec q:=nat_div.comp (snd.comp (snd.comp fst)) (const 5)
  have ht:Primrec t:=nat_mod.comp (snd.comp (snd.comp fst)) (const 5)
  have hk (k:Nat):PrimrecPred (fun p=>t p=k):=Primrec.eq.comp ht (const k)
  have he:Primrec (fun p:FormParam α × List (Option Nat)=>formSubEq s p.1.1 p.1.2.1 (q p)):=
    (formSubEq_PR H).comp (Primrec.pair (fst.comp fst) (fst.comp (snd.comp fst))) hq
  have h0:Primrec (fun p:FormParam α × List (Option Nat)=>lookup p.2 0):=lookup_PR.comp snd (const 0)
  have h1:Primrec (fun p:FormParam α × List (Option Nat)=>lookup p.2 1):=lookup_PR.comp snd (const 1)
  have hm (k:Nat):Primrec (fun p:FormParam α × List (Option Nat)=>(lookup p.2 0).map (tagU k)):=
    (option_map₁ (tagU_PR k)).comp h0
  exact Primrec.ite (hk 0) he
    (Primrec.ite (hk 1) ((map2_PR 1).comp h0 h1)
    (Primrec.ite (hk 2) (hm 2)
    (Primrec.ite (hk 3) (hm 3)
    (Primrec.ite (hk 4) (hm 4) (const none)))))

theorem formSubNum_PR {s:α→Nat→TS}
    (H:Primrec₂ (fun (p:α×Nat) i=>s p.1 p.2 i))
    (hs:∀a d,s a (d+1)=under (s a d)):Primrec (formSubNum s):=by
  apply nat_omega_rec' (m:=fun p=>p.2.2) (l:=children) (g:=fun p r=>some (formSubStep s p r))
  · exact snd.comp snd
  · exact children_PR
  · exact (option_some.comp ((formSubStep_PR H).comp fst snd)).to₂
  · intro b b' hh; exact child_decreases hh
  · intro b; rw [formSubStep_exact s hs]

theorem substForm_PR {s:α→Nat→TS}
    (H:Primrec₂ (fun (p:α×Nat) i=>s p.1 p.2 i))
    (hs:∀a d,s a (d+1)=under (s a d)):
    Primrec₂ (fun a f=>substF (s a 0) f):=by
  have h:Primrec (fun p:α×DFormula=>formSubNum s (p.1,0,gnumDF p.2)):=
    (formSubNum_PR H hs).comp (Primrec.pair fst (Primrec.pair (const 0) (form_encode_PR.comp snd)))
  have h':Primrec (fun p:α×DFormula=>some (gnumDF (substF (s p.1 0) p.2))):=
    h.of_eq (by intro p; simp [formSubNum,decodeDF_gnumDF])
  exact Primrec₂.encode_iff.mp (Primrec.option_some_iff.mp h').to₂

#print axioms children_PR
#print axioms formSubEq_PR
#print axioms formSubStep_PR
#print axioms formSubNum_PR
#print axioms substForm_PR
end ATG.PAResearch.L2685
