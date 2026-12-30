import BadExec2605
namespace ATG.PAResearch.L2605
open ATG.TwoSorted Primrec PaperI.OrdinaryVerifier PaperI.Native PaperI.TerminalFormula
set_option maxHeartbeats 1500000

theorem rawBool_PR : Primrec₂ rawBool := by
  have hh:Primrec (fun a:Nat×Nat=> ((([],0),([a.1],a.2)):EnvPairD)) :=
    Primrec.pair (const ([],0)) (Primrec.pair (list_cons.comp fst (const [])) snd)
  apply Primrec₂.uncurry.mp
  refine ((formEvalD_PR ordinaryRawVerifierFormula).comp hh).of_eq ?_
  intro a
  unfold rawBool
  congr 1
  · funext i;cases i <;> rfl

theorem satBool_PR:Primrec satBool :=
  bounded_any_PR (nat_pow_PR.comp (const 2) (nat_add.comp length_PR (const 2))) rawBool_PR

theorem rowSize_PR {α:Type} [Primcodable α] {q n t:α→Nat}
    (hq:Primrec q) (hn:Primrec n) (ht:Primrec t):
    Primrec (fun a=>rowSizeNat (q a) (n a) (t a)) :=
  nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp hq (const 2)) (nat_add.comp hn (const 2)))
    (nat_mul.comp (const (tapes .decision)) (Primrec.succ.comp ht)))
    (nat_mul.comp (const (2*tapes .decision)) (Primrec.succ.comp ht))

theorem traceSize_PR {α:Type} [Primcodable α] {q b n t:α→Nat}
    (hq:Primrec q) (hb:Primrec b) (hn:Primrec n) (ht:Primrec t):
    Primrec (fun a=>traceSizeNat (q a) (b a) (n a) (t a)) :=
  Primrec.succ.comp (nat_add.comp (nat_mul.comp (nat_add.comp hq (const 2)) hb)
    (nat_mul.comp (Primrec.succ.comp ht) (rowSize_PR hq hn ht)))

theorem record_PR {α:Type} [Primcodable α] (v:Bool) {e z q b n t Z:α→Nat}
    (he:Primrec e) (hz:Primrec z) (hq:Primrec q) (hb:Primrec b)
    (hn:Primrec n) (ht:Primrec t) (hZ:Primrec Z):
    Primrec (fun a=>recordBool v (e a) (z a) (q a) (b a) (n a) (t a) (Z a)) := by
  have hp:Primrec (fun a=> ((([q a,b a,n a],t a),([e a,Z a],z a)):EnvPairD)) :=
    Primrec.pair (Primrec.pair (list_cons.comp hq (list_cons.comp hb (list_cons.comp hn (const [])))) ht)
      (Primrec.pair (list_cons.comp he (list_cons.comp hZ (const []))) hz)
  refine ((formEvalD_PR (firstRecord v)).comp hp).of_eq ?_
  intro a
  unfold recordBool
  congr 1
  · funext i;rcases i with _|_|_|i <;> rfl
  · funext i;rcases i with _|_|i <;> rfl

theorem terminalScan_PR {α:Type} [Primcodable α] (v:Bool) {e z L n T Y:α→Nat}
    (he:Primrec e) (hz:Primrec z) (hL:Primrec L) (hn:Primrec n) (hT:Primrec T) (hY:Primrec Y):
    Primrec (fun a=>terminalScan v (e a) (z a) (L a) (n a) (T a) (Y a)) := by
  have hRec : Primrec (fun a:(((α×Nat)×Nat)×Nat)×Nat=>
    recordBool v (e a.1.1.1.1) (z a.1.1.1.1) a.1.1.1.2 a.1.1.2 (n a.1.1.1.1) a.1.2 a.2) :=
    record_PR v (he.comp (fst.comp (fst.comp (fst.comp fst))))
      (hz.comp (fst.comp (fst.comp (fst.comp fst))))
      (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))
      (hn.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst) snd
  have hZ:=bounded_any_PR (hY.comp (fst.comp (fst.comp fst))) hRec
  have ht:=bounded_any_PR (Primrec.succ.comp (hT.comp (fst.comp fst))) hZ
  have hb:=bounded_any_PR (Primrec.succ.comp (hL.comp fst)) ht
  exact bounded_any_PR (Primrec.succ.comp hL) hb

theorem terminalBool_PR {α:Type} [Primcodable α] (v:Bool) {e z d:α→Nat}
    (he:Primrec e) (hz:Primrec z) (hd:Primrec d):
    Primrec (fun a=>terminalBool v (e a) (z a) (d a)) := by
  unfold terminalBool
  apply Primrec.ite (Primrec.eq.comp hz (const 0)) (const false)
  have hL:=length_PR.comp he
  have hn:=nat_sub.comp (length_PR.comp hz) (const 1)
  have hT:=nat_pow_PR.comp (nat_add.comp hn (const 2)) hd
  have hY:=nat_pow_PR.comp (const 2) (traceSize_PR hL hL hn hT)
  exact terminalScan_PR v he hz hL hn hT hY

theorem badBool_PR:Primrec (fun a:Nat×Nat×Nat=>badBool a.1 a.2.1 a.2.2) := by
  unfold badBool
  have he:Primrec (fun a:Nat×Nat×Nat=>a.1):=fst
  have hd:Primrec (fun a:Nat×Nat×Nat=>a.2.1):=fst.comp snd
  have hz:Primrec (fun a:Nat×Nat×Nat=>a.2.2):=snd.comp snd
  have hS:=satBool_PR.comp hz
  have hY:=terminalBool_PR true he hz hd
  have hN:=terminalBool_PR false he hz hd
  have hmark:Primrec (fun a:Nat×Nat×Nat=>a.2.2 != 0):=
    (Primrec.not.comp (Primrec.beq.comp hz (const 0)))
  exact Primrec.and.comp hmark (Primrec.not.comp (Primrec.or.comp (Primrec.and.comp hY hS)
    (Primrec.and.comp hN (Primrec.not.comp hS))))

#print axioms rawBool_PR
#print axioms satBool_PR
#print axioms traceSize_PR
#print axioms record_PR
#print axioms terminalScan_PR
#print axioms terminalBool_PR
#print axioms badBool_PR
end ATG.PAResearch.L2605
