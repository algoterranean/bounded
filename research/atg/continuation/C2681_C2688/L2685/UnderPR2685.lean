import FormSubPR2685
import SubstitutionDepth2677
namespace ATG.PAResearch.L2685
open PNP.Meta.PA Primrec ATG.PAResearch.L2517 ATG.PAResearch.L2669
open ATG.PAResearch.L2677 (underN liftN instMap_depth nextMap_depth shiftMap_depth)
set_option maxHeartbeats 2000000

theorem liftN_shift (t:PATerm) (d:Nat):
    liftN t d=substT (fun i=>.var (i+d)) t:=by
  have hs (t:PATerm) (d:Nat):liftT (substT (fun i=>.var (i+d)) t)=substT (fun i=>.var (i+(d+1))) t:=by
    induction t <;> simp_all [liftT,substT,Nat.add_assoc]
  induction d with
  | zero=>
    have h0 (u:PATerm):substT (fun i=>PATerm.var i) u=u:=by
      induction u <;> simp [substT] <;> first | assumption | exact ⟨by assumption,by assumption⟩
    simpa [liftN] using (h0 t).symm
  | succ d ih=>rw [liftN,ih,hs]

theorem liftN_PR:Primrec₂ liftN:=by
  have h:=substTerm_PR (α:=Nat) (s:=fun d i=>PATerm.var (i+d))
    ((var_PR.comp (nat_add.comp snd fst)).to₂)
  exact (h.comp snd fst).to₂.of_eq (by intro x y; exact (liftN_shift x y).symm)

theorem instUnder_PR:Primrec₂ (fun (p:PATerm×Nat) i=>underN (instMap p.1) p.2 i):=by
  apply Primrec₂.mk
  have hl:Primrec (fun p:(PATerm×Nat)×Nat=>liftN p.1.1 p.1.2):=liftN_PR.comp (fst.comp fst) (snd.comp fst)
  have h:Primrec (fun p:(PATerm×Nat)×Nat=>
      if p.2<p.1.2 then PATerm.var p.2 else if p.2=p.1.2 then liftN p.1.1 p.1.2 else PATerm.var (p.2-1)):=
    Primrec.ite (nat_lt.comp snd (snd.comp fst)) (var_PR.comp snd)
      (Primrec.ite (Primrec.eq.comp snd (snd.comp fst)) hl (var_PR.comp (nat_sub.comp snd (const 1))))
  exact h.of_eq (by intro p; exact (instMap_depth p.1.1 p.1.2 p.2).symm)

theorem instAny_PR:Primrec₂ instAny:=by
  have h:=substForm_PR (α:=PATerm) (s:=fun t d=>underN (instMap t) d)
    instUnder_PR (by intro a d; rfl)
  exact (h.comp snd fst).to₂.of_eq (by intro f t; rfl)

theorem nextUnder_PR:Primrec₂ (fun (p:Unit×Nat) i=>underN nextMap p.2 i):=by
  apply Primrec₂.mk
  exact (Primrec.ite (Primrec.eq.comp snd (snd.comp fst))
    (succ_PR.comp (var_PR.comp (snd.comp fst))) (var_PR.comp snd)).of_eq (by intro p; exact (nextMap_depth p.1.2 p.2).symm)

theorem shiftUnder_PR:Primrec₂ (fun (p:Unit×Nat) i=>underN (fun j=>PATerm.var (j+1)) p.2 i):=by
  apply Primrec₂.mk
  exact (Primrec.ite (nat_lt.comp snd (snd.comp fst))
    (var_PR.comp snd) (var_PR.comp (Primrec.succ.comp snd))).of_eq (by intro p; exact (shiftMap_depth p.1.2 p.2).symm)

theorem nextSub_PR:Primrec (substF nextMap):=
  (substForm_PR (α:=Unit) (s:=fun _ d=>underN nextMap d) nextUnder_PR
    (by intros; rfl)).comp (const ()) Primrec.id

theorem liftFormula_PR:Primrec liftFormula:=
  (substForm_PR (α:=Unit) (s:=fun _ d=>underN (fun j=>PATerm.var (j+1)) d)
    shiftUnder_PR (by intros; rfl)).comp (const ()) Primrec.id

#print axioms liftN_PR
#print axioms instAny_PR
#print axioms nextSub_PR
#print axioms liftFormula_PR
end ATG.PAResearch.L2685
