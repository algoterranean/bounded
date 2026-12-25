import PaperIIConventionalNativeStacks

/-! Actual finite native controller for arbitrary fixed conventional PNP
single-tape machine. Four physical tracks, no hidden extra tapes. The
read head symbol is held in finite control. A source move pops one stack
and advances the other stack's head, then writes the saved symbol. -/
set_option maxHeartbeats 600000
namespace ATG.PaperII.ConventionalNativeController
open PaperI.Native PCMDecisionFull ConventionalNativeStacks
open PNP.TM

def symId : Sym→Nat
  | .zero=>0 | .one=>1 | .blank=>2 | .mark=>3
def symOf (i:Nat):Sym:=if i=0 then .zero else if i=1 then .one else if i=2 then .blank else .mark
theorem symId_bound (s:Sym):symId s<4:=by cases s <;> decide
theorem symOf_exact (s:Sym):symOf (symId s)=s:=by cases s <;> decide

def total (n:Nat):Nat:=4+20*n
def liveBase (n:Nat):Nat:=4+4*n
def liveTag {n:Nat}(q:Fin n)(s:Sym):Nat:=4+4*q.val+symId s
def pendTag (n:Nat)(q:Fin n)(old new:Sym):Nat:=liveBase n+16*q.val+4*symId old+symId new
def tag (n:Nat)(s:MachineState n)(head:Sym):Nat:=
  match s with
  | .running q=>liveTag q head
  | .halted .accept=>total n
  | .halted .reject=>total n+1

theorem live_bounds {n:Nat}(q:Fin n)(h:Sym):4≤liveTag q h∧liveTag q h<liveBase n:=by
  have hh:=symId_bound h
  have hq:=q.isLt
  unfold liveTag liveBase
  omega
theorem pend_bounds (n:Nat)(q:Fin n)(old new:Sym):
    liveBase n≤pendTag n q old new∧pendTag n q old new<total n:=by
  have hq:=q.isLt
  have ho:=symId_bound old
  have hn:=symId_bound new
  unfold pendTag liveBase total
  omega
theorem tag_bound (n:Nat)(s:MachineState n)(h:Sym):tag n s h≤total n+1:=by
  cases s with
  | running q=>have :=(live_bounds q h).2;change liveTag q h≤total n+1;unfold total liveBase at *;omega
  | halted h=>cases h <;> simp [tag]

/-- All physical scan fields are supplied to the finite row. Four real
work heads have explicit actions; fifth work head stays put. -/
def mk (d a w mw v mv x mx y my z:Nat):Action:=⟨d,a,w,mw,v,mv,x,mx,y,my,z,1⟩

def initAction {n:Nat}(M:PNP.TM.TM n)(s a w v x y z:Nat):Action:=
  if s=0 then
    if a=3 then mk 1 0 w 1 v 1 x 1 y 1 z
    else mk 0 2 w 1 v 1 x 1 y 1 z
  else if s=1 then
    if a=0 then mk (liveTag M.start (decode x y)) 1 w 1 v 1 0 0 0 0 z
    else mk (if a=1 then 2 else 3) 1 w 1 v 1 x 2 y 2 z
  else mk 1 0 w 1 v 1 (high (if s=2 then .zero else .one)) 1
    (low (if s=2 then .zero else .one)) 1 z

def runAction {n:Nat}(M:PNP.TM.TM n)(q:Fin n)(head:Sym)(w v x y z:Nat):Action:=
  let r:=M.transition q head
  match r.move with
  | .stay=>mk (tag n r.nextState r.write) 1 w 1 v 1 x 1 y 1 z
  | .left=>mk (pendTag n q head (decode w v)) 1 0 0 0 0 x 2 y 2 z
  | .right=>mk (pendTag n q head (decode x y)) 1 w 2 v 2 0 0 0 0 z

def pendingAction {n:Nat}(M:PNP.TM.TM n)(q:Fin n)(old new:Sym)(w v x y z:Nat):Action:=
  let r:=M.transition q old
  match r.move with
  | .stay=>mk (tag n r.nextState r.write) 1 w 1 v 1 x 1 y 1 z
  | .left=>mk (tag n r.nextState new) 1 w 1 v 1 (high r.write) 1 (low r.write) 1 z
  | .right=>mk (tag n r.nextState new) 1 (high r.write) 1 (low r.write) 1 x 1 y 1 z

def action {n:Nat}(M:PNP.TM.TM n)(s a w v x y z:Nat):Action:=
  if s<4 then initAction M s a w v x y z
  else if hs:s<liveBase n then
    runAction M ⟨(s-4)/4,by have hm:=M.start.isLt;unfold liveBase at hs;omega⟩ (symOf ((s-4)%4)) w v x y z
  else if hs:s<total n then
    pendingAction M ⟨(s-liveBase n)/16,by unfold liveBase total at *;omega⟩
      (symOf ((s-liveBase n)%16/4)) (symOf ((s-liveBase n)%4)) w v x y z
  else mk (total n+1) 1 w 1 v 1 x 1 y 1 z

def LegalAction (n:Nat)(r:Action):Prop:=
  r.dest≤total n+1 ∧ r.inputMove<3 ∧ r.write1<3 ∧ r.move1<3 ∧
  r.write2<3 ∧ r.move2<3 ∧ r.write3<3 ∧ r.move3<3 ∧ r.write4<3 ∧ r.move4<3 ∧ r.write5<3 ∧ r.move5<3

theorem init_legal {n:Nat}(M:PNP.TM.TM n)(s a w v x y z:Nat)
    (hw:w<3)(hv:v<3)(hx:x<3)(hy:y<3)(hz:z<3):LegalAction n (initAction M s a w v x y z):=by
  have hL:liveTag M.start (decode x y)≤total n+1:=tag_bound n (.running M.start) (decode x y)
  unfold initAction
  split
  · split <;> simp [LegalAction,mk,hw,hv,hx,hy,hz,total]
  · split
    · split
      · simp [LegalAction,mk,hw,hv,hz,hL]
      · split <;> simp [LegalAction,mk,hw,hv,hx,hy,hz,total] <;> omega
    · simp [LegalAction,mk,hw,hv,hx,hy,hz,total,high_bound,low_bound]

theorem run_legal {n:Nat}(M:PNP.TM.TM n)(q:Fin n)(head:Sym)(w v x y z:Nat)
    (hw:w<3)(hv:v<3)(hx:x<3)(hy:y<3)(hz:z<3):LegalAction n (runAction M q head w v x y z):=by
  have hl:pendTag n q head (decode w v)≤total n+1:=by have:=(pend_bounds n q head (decode w v)).2;omega
  have hr:pendTag n q head (decode x y)≤total n+1:=by have:=(pend_bounds n q head (decode x y)).2;omega
  unfold runAction
  cases hm : (M.transition q head).move <;> simp [hm,LegalAction,mk,hw,hv,hx,hy,hz,hl,hr,tag_bound]

theorem pending_legal {n:Nat}(M:PNP.TM.TM n)(q:Fin n)(old new:Sym)(w v x y z:Nat)
    (hw:w<3)(hv:v<3)(hx:x<3)(hy:y<3)(hz:z<3):LegalAction n (pendingAction M q old new w v x y z):=by
  unfold pendingAction
  cases hm : (M.transition q old).move <;> simp [hm,LegalAction,mk,hw,hv,hx,hy,hz,tag_bound,high_bound,low_bound]

def spec {n:Nat}(M:PNP.TM.TM n):PCMDecisionFull.Spec where
  q:=total n
  action:=action M
  pos:=by simp [total]
  legal:=by
    intro s a w v x y z hs ha hw hv hx hy hz
    change LegalAction n (action M s a w v x y z)
    unfold action
    split
    · exact init_legal _ _ _ _ _ _ _ _ hw hv hx hy hz
    · split
      · exact run_legal _ _ _ _ _ _ _ _ hw hv hx hy hz
      · exact pending_legal _ _ _ _ _ _ _ _ _ hw hv hx hy hz

theorem action_init {n:Nat}(M:PNP.TM.TM n)(s a w v x y z:Nat)(hs:s<4):
    (spec M).action s a w v x y z=initAction M s a w v x y z:=by simp [spec,action,hs]

theorem action_live {n:Nat}(M:PNP.TM.TM n)(q:Fin n)(h:Sym)(a w v x y z:Nat):
    (spec M).action (liveTag q h) a w v x y z=runAction M q h w v x y z:=by
  obtain ⟨h0,h1⟩:=live_bounds q h
  have hS:symId h<4:=symId_bound h
  have hd:(liveTag q h-4)/4=q.val:=by unfold liveTag;omega
  have hm:(liveTag q h-4)%4=symId h:=by unfold liveTag;omega
  simp only [spec,action,if_neg (by omega:¬liveTag q h<4),dif_pos h1,hm,symOf_exact]
  have hQ:(⟨(liveTag q h-4)/4,by unfold liveTag;omega⟩:Fin n)=q:=Fin.ext hd
  rw [hQ]

theorem action_pending {n:Nat}(M:PNP.TM.TM n)(q:Fin n)(old new:Sym)(a w v x y z:Nat):
    (spec M).action (pendTag n q old new) a w v x y z=pendingAction M q old new w v x y z:=by
  obtain ⟨h0,h1⟩:=pend_bounds n q old new
  have ho:=symId_bound old
  have hn:=symId_bound new
  have hB:4≤liveBase n:=by simp [liveBase]
  have hd:(pendTag n q old new-liveBase n)/16=q.val:=by unfold pendTag;omega
  have hm:(pendTag n q old new-liveBase n)%16/4=symId old:=by unfold pendTag;omega
  have hm':(pendTag n q old new-liveBase n)%4=symId new:=by unfold pendTag;omega
  simp only [spec,action,if_neg (by omega:¬pendTag n q old new<4),dif_neg (by omega:¬pendTag n q old new<liveBase n),
    dif_pos h1,hm,hm',symOf_exact]
  have hQ:(⟨(pendTag n q old new-liveBase n)/16,by unfold pendTag;omega⟩:Fin n)=q:=Fin.ext hd
  rw [hQ]

def embed {n:Nat}(T:Nat)(c:PNP.TM.Config n):PaperI.Native.Config:=
  frame T (tag n c.state c.tape.head) 0 c.tape.left c.tape.right

#print axioms symOf_exact
#print axioms live_bounds
#print axioms pend_bounds
#print axioms tag_bound
#print axioms init_legal
#print axioms run_legal
#print axioms pending_legal
#print axioms action_init
#print axioms action_live
#print axioms action_pending
end ATG.PaperII.ConventionalNativeController
