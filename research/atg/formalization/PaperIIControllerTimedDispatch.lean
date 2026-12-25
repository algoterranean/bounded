import PaperIIControllerTimedCounter
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerTimedNative
open PaperI.Native PCMKernelClosure
open ControllerRepOn PCMSourceSimulator PCMVirtualSector
noncomputable section

variable {D:Input→ Prop}

def lim (x:Input):Nat:=limit x.P
def total (x:Input):Nat:=PCMSourceSimulator.q x.P
def readK (x:Input):Nat:=state x/readWidth
def readP (x:Input):Nat:=state x%readWidth
def readO (x:Input):Nat:=readBase (readK x)
def readSelected (x:Input):Nat:=rowId (readK x) (inp x) ((readP x/14)%243)
def rowN (x:Input):Nat:=(state x-lim x)/PCMSourceSimulator.rowWidth
def rowP (x:Input):Nat:=(state x-lim x)%PCMSourceSimulator.rowWidth
def rowO (x:Input):Nat:=rowBase x.P (rowN x)
def writeP (x:Input):Nat:=rowP x-20
def writeI (x:Input):Nat:=writeP x/18
def writePhase (x:Input):Nat:=writeP x%18

theorem n_lim:N D lim:=nr_mul (nr_const readWidth) n_q
theorem n_total:N D total:=nr_add n_lim (nr_mul (nr_const PCMSourceSimulator.rowWidth) (nr_mul (nr_const 972) n_q))
theorem n_readK:N D readK:=nr_div n_state readWidth (by decide)
theorem n_readP:N D readP:=nr_mod n_state readWidth (by decide)
theorem n_readO:N D readO:=nr_mul (nr_const readWidth) n_readK
theorem n_readSelected:N D readSelected:=nr_add (nr_add (nr_mul (nr_const 972) n_readK)
  (nr_mul (nr_const 243) n_inp)) (nr_mod (nr_div n_readP 14 (by decide)) 243 (by decide))
theorem n_rowN:N D rowN:=nr_div (nr_sub n_state n_lim) PCMSourceSimulator.rowWidth (by decide)
theorem n_rowP:N D rowP:=nr_mod (nr_sub n_state n_lim) PCMSourceSimulator.rowWidth (by decide)
theorem n_rowO:N D rowO:=nr_add n_lim (nr_mul (nr_const PCMSourceSimulator.rowWidth) n_rowN)
theorem n_writeP:N D writeP:=nr_sub n_rowP (nr_const 20)
theorem n_writeI:N D writeI:=nr_div n_writeP 18 (by decide)
theorem n_writePhase:N D writePhase:=nr_mod n_writeP 18 (by decide)

theorem rowN_bound (x:Input)(hx:live x):rowN x<972*x.P.q:=by
  have hs:=state_bound x hx
  have hp:=x.P.pos
  change state x<total x at hs
  unfold total PCMSourceSimulator.q rowBase rowN lim PCMSourceSimulator.rowWidth at *
  omega

theorem readP_bound (x:Input):readP x<readWidth:=Nat.mod_lt _ (by decide)
theorem rowP_bound (x:Input):rowP x<PCMSourceSimulator.rowWidth:=Nat.mod_lt _ (by decide)
theorem writeI_bound (x:Input)(h:rowP x<110):writeI x<5:=by unfold writeI writeP;omega

theorem read_counter (hRead:∀ x,D x→ state x<lim x):
    CounterOn D (fun x=>PCMSourceSimulator.action x.P (state x) (inp x) (work x)):=by
  let p:=fun x:Input=>readP x<PCMFiveSector.base 5 0
  let f:=fun x:Input=>shifted (readO x) (PCMFiveSector.action (readP x) (inp x) (work x))
  let g:Input→A:=fun x=>⟨rowBase x.P (readSelected x),1,work x,1⟩
  have hp:B D (fun x=>decide (p x)):=nr_lt n_readP (nr_const (PCMFiveSector.base 5 0))
  have hf:CounterOn (fun x=>D x∧p x) f:=counter_shift
    (reader_on n_readP (fun x _=>readP_bound x)) n_readO
  have hg:CounterOn (fun x=>D x∧¬p x) g:=counter_fields
    (nr_add n_lim (nr_mul (nr_const PCMSourceSimulator.rowWidth) n_readSelected)) (nr_const 1) n_work (nr_const 1)
  refine counter_congr (counter_if hp hf hg) (fun x hx=>?_ )
  have h:=hRead x hx
  change state x<limit x.P at h
  unfold PCMSourceSimulator.action
  rw [if_pos h]
  rfl

#print axioms n_lim
#print axioms n_total
#print axioms n_readK
#print axioms n_readP
#print axioms n_readO
#print axioms n_readSelected
#print axioms n_rowN
#print axioms n_rowP
#print axioms n_rowO
#print axioms n_writeP
#print axioms n_writeI
#print axioms n_writePhase
#print axioms rowN_bound
#print axioms read_counter
end
end ATG.PaperII.ControllerTimedNative
