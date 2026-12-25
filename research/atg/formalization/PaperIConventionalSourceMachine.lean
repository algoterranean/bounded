import PaperIConventionalSourceGuardFinish
import PaperIConventionalTranslate

/-! Actual native source translator controller. Complete token queues are
emitted one bit per physical step while both work heads and input are
stationary. Invalid source always emits one poison bit at a token
boundary and accepts; it is not silently interpreted as empty SAT. -/
namespace PaperI.ConventionalSourceMachine
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 1000000

def emission : Nat→Word
  | 0=>tokenOpen++tokenPos++tokenStroke
  | 1=>tokenOpen++tokenNeg++tokenStroke
  | 2=>tokenPos++tokenStroke
  | 3=>tokenNeg++tokenStroke
  | 4=>tokenOpen++tokenClose
  | 5=>tokenClose
  | 6=>tokenStroke
  | 7=>tokenEnd
  | _=>[false]

def queue (r : Nat) : Nat := 20+12*r
def q : Nat := 128

def queueTarget (r:Nat) : Nat :=
  if r≤3 ∨ r=6 then 8 else if r=4 ∨ r=5 then 1 else if r=7 then 9 else q

def emitAct (s w v:Nat) : Action :=
  let r:=(s-20)/12
  let i:=(s-20)%12
  ⟨if i+1<(emission r).length then min q (s+1) else queueTarget r,
    1,w,1,v,1,if (emission r).getD i false then 2 else 1⟩

def quiet (dest im w wm v vm:Nat) : Action := ⟨dest,im,w,wm,v,vm,0⟩

def sourceAction (s a w v:Nat) : Action :=
  if s≥20 then emitAct s w v
  else if s=0 then quiet 1 2 w 1 2 1
  else if s=1 then
    if a=1 then quiet 3 2 w 1 v 1
    else if a=2 then quiet 4 2 w 1 v 1
    else quiet (queue 8) 1 w 1 v 1
  else if s=2 then
    if a=1 then quiet 5 2 w 1 v 1
    else if a=2 then quiet 6 2 w 1 v 1
    else quiet (queue 8) 1 w 1 v 1
  else if s=3 then
    if a=1 then quiet (queue 4) 2 w 1 v 1
    else if a=2 then quiet (queue 0) 2 w 1 v 1
    else quiet (queue 8) 1 w 1 v 1
  else if s=4 then
    if a=1 then quiet (queue 1) 2 w 1 v 1
    else if a=2 then quiet 7 2 w 1 v 1
    else quiet (queue 8) 1 w 1 v 1
  else if s=5 then
    if a=1 then quiet (queue 5) 2 w 1 v 1
    else if a=2 then quiet (queue 2) 2 w 1 v 1
    else quiet (queue 8) 1 w 1 v 1
  else if s=6 then
    if a=1 then quiet (queue 3) 2 w 1 v 1
    else quiet (queue 8) 1 w 1 v 1
  else if s=7 then
    if a=3 then quiet q 1 w 1 v 1
    else quiet (queue 8) 1 w 1 v 1
  else if s=8 then
    if a=2 then
      if w=1 then quiet (queue 6) 2 w 2 v 2
      else quiet (queue 8) 1 w 1 v 1
    else if a=1 then quiet (queue 7) 2 1 1 v 1
    else quiet (queue 8) 1 w 1 v 1
  else if s=9 then
    if v=2 then quiet 2 1 w 1 v 1
    else quiet 9 1 w 0 v 0
  else quiet (queue 8) 1 w 1 v 1

theorem emission_bound (r:Nat) : (emission r).length≤9 := by
  unfold emission
  split <;> simp [tokenOpen,tokenClose,tokenPos,tokenNeg,tokenStroke,tokenEnd]

def actOK (r:Action) : Prop := r.dest≤q+1 ∧ r.inputMove<3 ∧
  r.write<3 ∧ r.workMove<3 ∧ r.write2<3 ∧ r.workMove2<3 ∧ r.out<3

theorem actOK_ite (p:Prop) [Decidable p] (a b:Action) (ha:actOK a) (hb:actOK b) :
    actOK (if p then a else b) := by by_cases h:p <;> simp [h,ha,hb]

theorem sourceAction_legal (s a w v : Nat) (hs:s<q) (ha:a<4) (hw:w<3) (hv:v<3) :
    (sourceAction s a w v).dest≤q+1 ∧ (sourceAction s a w v).inputMove<3 ∧
    (sourceAction s a w v).write<3 ∧ (sourceAction s a w v).workMove<3 ∧
    (sourceAction s a w v).write2<3 ∧ (sourceAction s a w v).workMove2<3 ∧
    (sourceAction s a w v).out<3 := by
  change actOK (sourceAction s a w v)
  by_cases he:s≥20
  · simp only [sourceAction,he,if_true,emitAct]
    split
    · simp [actOK,Nat.min_le_left,hw,hv];split <;> decide
    · have ht (r:Nat):queueTarget r≤q+1:=by
        unfold queueTarget
        by_cases h:r≤3 ∨ r=6
        · rw [if_pos h];decide
        · rw [if_neg h]
          by_cases h':r=4 ∨ r=5
          · rw [if_pos h'];decide
          · rw [if_neg h']
            by_cases h'':r=7
            · rw [if_pos h''];decide
            · rw [if_neg h''];decide
      simp [actOK,ht,hw,hv];split <;> decide
  · simp only [sourceAction,he,if_false]
    repeat' apply actOK_ite <;> simp [actOK,quiet,queue,q,hw,hv]

def sourceSpec : Spec where
  q:=q
  action:=sourceAction
  pos:=by decide
  legal:=sourceAction_legal

def sourceCfg (T s pos j seen:Nat) (out:Word) : Config :=
  cfg T s pos j j (seenTape T seen) (originTape T) out

theorem emit_step (F:Word) (T pos j seen r i:Nat) (out:Word)
    (hr:r≤8) (hi:i<(emission r).length) (hp:pos≤F.length+1) :
    step .search (some (code sourceSpec)) F (sourceCfg T (queue r+i) pos j seen out)=
      sourceCfg T (if i+1<(emission r).length then queue r+(i+1) else queueTarget r)
        pos j seen (out++[(emission r).getD i false]) := by
  have hn:=emission_bound r
  have hq:queue r+i<q:=by simp [queue,q];omega
  have hge:20≤queue r+i:=by simp [queue];omega
  have hdiv:(queue r+i-20)/12=r:=by simp [queue];omega
  have hmod:(queue r+i-20)%12=i:=by simp [queue];omega
  have hmin:min q (queue r+i+1)=queue r+(i+1):=by rw [Nat.min_eq_right (by simp [queue,q];omega)];omega
  unfold sourceCfg
  have hw:(seenTape T seen).getD j 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD j 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ hq hw hv]
  simp only [sourceSpec,sourceAction,hge,if_true,emitAct,hdiv,hmod,hmin]
  rw [set_same,set_same]
  cases hb:(emission r).getD i false <;>
    simp [hb,moveInput,moveHead,Nat.min_eq_right hp,appendAction,cfg]

#print axioms emission_bound
#print axioms actOK_ite
#print axioms sourceAction_legal
#print axioms emit_step
end PaperI.ConventionalSourceMachine
