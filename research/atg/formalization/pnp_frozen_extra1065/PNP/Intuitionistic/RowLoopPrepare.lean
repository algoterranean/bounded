import PNP.TM.MarkedFieldExtend
import PNP.Intuitionistic.RowSourceLoop

/-! Construct the five arguments of the valid-row loop from a retained
twenty-one-field bank. Only fixed delimiter positions are compiled. -/
namespace PNP.Intuitionistic.SATArithmetic.RowLoopPrepare

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.FramedOutput
open MarkedFieldOutput FixedFrameScan

set_option maxHeartbeats 600000

def counted (fields : List (List Symbol)) (count : Nat) := fields++unary [count]
def stated (fields : List (List Symbol)) (count states : Nat) := counted fields count++unary [states+1]
def widened (fields : List (List Symbol)) (count states width : Nat) := stated fields count states++unary [width]
def emptied (fields : List (List Symbol)) (count states width : Nat) := widened fields count states width++unary [0]
def prepared (fields : List (List Symbol)) (count states width : Nat) := emptied fields count states width++unary [3]

def copyCount := MarkedFieldAccess.append 21 ⟨7,by decide⟩
def loadStates := MarkedFieldAccess.add 22 ⟨8,by decide⟩
def copyWidth := MarkedFieldAccess.append 23 ⟨4,by decide⟩
def finish := seq (MarkedFieldExtend.machine 25 3) (rightMachine 21)
def empty := seq (MarkedFieldCopy.save 24) finish
def widths := seq copyWidth empty
def states := seq (MarkedFieldExtend.machine 22 1) widths
def load := seq loadStates states
def machine : TM 1070 := seq copyCount load

def space (count states width : Nat) := count+states+width+9
def runtime (fields : List (List Symbol)) (count states width written : Nat) :=
  MarkedFieldAccess.appendRuntime fields 7 count written+
  MarkedFieldAccess.runtime (counted fields count) 8 states 0 written+
  MarkedFieldExtend.runtime (counted fields count) 1 states written+
  MarkedFieldAccess.appendRuntime (stated fields count states) 4 width written+
  MarkedFieldCopy.saveRuntime (widened fields count states width) 0 written+
  MarkedFieldExtend.runtime (emptied fields count states width) 3 0 written+
  volume fields+22

theorem lengths (fields : List (List Symbol)) (count states width : Nat) :
    (counted fields count).length=fields.length+1 ∧
    (stated fields count states).length=fields.length+2 ∧
    (widened fields count states width).length=fields.length+3 ∧
    (emptied fields count states width).length=fields.length+4 ∧
    (prepared fields count states width).length=fields.length+5 := by
  simp [counted,stated,widened,emptied,prepared,unary_length]

theorem volumes (fields : List (List Symbol)) (count states width : Nat) :
    volume (counted fields count)=volume fields+count ∧
    volume (stated fields count states)=volume fields+count+states+1 ∧
    volume (widened fields count states width)=volume fields+count+states+width+1 ∧
    volume (emptied fields count states width)=volume fields+count+states+width+1 ∧
    volume (prepared fields count states width)=volume fields+count+states+width+4 := by
  simp [counted,stated,widened,emptied,prepared,volume_append,unary_volume,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem old_field (fields : List (List Symbol)) (extra : List Nat) (i value : Nat)
    (hi : i<fields.length) (hv : fields[i]?=some (List.replicate value .one)) :
    (fields++unary extra)[i]?=some (List.replicate value .one) := by
  rw [List.getElem?_append_left hi]; exact hv

theorem prepared_eq (fields : List (List Symbol)) (count states width : Nat) :
    prepared fields count states width=fields++unary [count,states+1,width,0,3] := by
  simp only [prepared,emptied,widened,stated,counted,unary,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append]

theorem output_layout (fields : List (List Symbol)) (count states remaining : Nat)
    (word : BitString) (capacity : Nat) (left right : List Symbol) :
    tape (prepared fields count states (remaining+1)) (RemoteAdd.suffix 0 word capacity right) left=
      tape fields (RemoteAdd.suffix count [] 0 (RemoteAdd.suffix (states+1) [] 0
        (RowStateLoad.data (remaining+1) 3 0 word capacity right))) left := by
  simp only [prepared_eq,tape,data_append,unary,List.map_cons,List.map_nil,data,
    RowStateLoad.data,RemoteAdd.suffix,List.map_nil,List.replicate_zero,List.nil_append]

theorem run (fields : List (List Symbol)) (count states remaining : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hlen : fields.length=21) (hc : Clean fields)
    (hcount : fields[7]?=some (List.replicate count .one))
    (hstates : fields[8]?=some (List.replicate states .one))
    (hwidth : fields[4]?=some (List.replicate (remaining+1) .one)) :
    ∃ k, k≤runtime fields count states (remaining+1) word.length ∧
      steps machine ⟨.running machine.start,tape fields
        (RemoteAdd.suffix 0 word (space count states (remaining+1)+spare+1) right) left⟩ k=
          ⟨.halted .accept,RowSourceLoop.inputTape 0 states remaining count word (spare+1) (frame fields left) right⟩ := by
  have hl := lengths fields count states (remaining+1)
  have hclean1 : Clean (counted fields count) := clean_append hc (unary_clean _)
  have hclean2 : Clean (stated fields count states) := clean_append hclean1 (unary_clean _)
  have hclean3 : Clean (widened fields count states (remaining+1)) := clean_append hclean2 (unary_clean _)
  have hclean4 : Clean (emptied fields count states (remaining+1)) := clean_append hclean3 (unary_clean _)
  have hs : (counted fields count)[8]?=some (List.replicate states .one) :=
    old_field fields [count] 8 states (by omega) hstates
  have hw : (stated fields count states)[4]?=some (List.replicate (remaining+1) .one) :=
    old_field (counted fields count) [states+1] 4 (remaining+1) (by omega)
      (old_field fields [count] 4 (remaining+1) (by omega) hwidth)
  obtain ⟨a,ha,ht⟩ := MarkedFieldAccess.append_run fields ⟨7,by decide⟩ count word
    (states+(remaining+1)+spare+8) left right hlen hc hcount
  obtain ⟨b,hb,hu⟩ := MarkedFieldAccess.add_run (n:=22) (counted fields count) ⟨8,by decide⟩ states 0 word
    ((remaining+1)+spare+8) left right (by omega) hclean1 hs
  simp only [Nat.zero_add] at hu
  obtain ⟨c,hc',hv⟩ := MarkedFieldExtend.run (counted fields count) 1 states word
    ((remaining+1)+spare+6) left right hclean1
  rw [show (counted fields count).length=22 by omega] at hv
  obtain ⟨d,hd,hx⟩ := MarkedFieldAccess.append_run (n:=23) (stated fields count states) ⟨4,by decide⟩
    (remaining+1) word (spare+5) left right (by omega) hclean2 hw
  obtain ⟨e,he,hy⟩ := MarkedFieldCopy.save_run (widened fields count states (remaining+1)) 0 word (spare+4) left right hclean3
  rw [show (widened fields count states (remaining+1)).length=24 by omega] at hy
  obtain ⟨f,hf,hz⟩ := MarkedFieldExtend.run (emptied fields count states (remaining+1)) 3 0 word spare left right hclean4
  rw [show (emptied fields count states (remaining+1)).length=25 by omega] at hz
  simp only [Nat.zero_add] at hz
  have hforward := forward_run fields (RemoteAdd.suffix count [] 0 (RemoteAdd.suffix (states+1) [] 0
    (RowStateLoad.data (remaining+1) 3 0 word (spare+1) right))) left hc
  rw [hlen,←output_layout fields count states remaining word (spare+1) left right] at hforward
  obtain ⟨g,hg,hr⟩ := seq_bounded_runs (MarkedFieldExtend.machine 25 3) (rightMachine 21) _ _ _ f (volume fields+21+1) .accept hz hforward
  have cap1 : spare+4+1=3+spare+2 := by omega
  rw [cap1] at hy
  obtain ⟨j,hj,hjrun⟩ := seq_bounded_runs (MarkedFieldCopy.save 24) finish _ _ _ e g .accept hy hr
  have cap2 : spare+5+1=spare+4+2 := by omega
  rw [cap2] at hx
  obtain ⟨l,hl',hlrun⟩ := seq_bounded_runs copyWidth empty _ _ _ d j .accept hx hjrun
  have cap3 : remaining+1+spare+6+1=remaining+1+(spare+5)+2 := by omega
  rw [cap3] at hv
  obtain ⟨m,hm,hmrun⟩ := seq_bounded_runs (MarkedFieldExtend.machine 22 1) widths _ _ _ c l .accept hv hlrun
  have cap4 : remaining+1+spare+8+1=1+(remaining+1+spare+6)+2 := by omega
  rw [cap4] at hu
  obtain ⟨o,ho,horun⟩ := seq_bounded_runs loadStates RowLoopPrepare.states _ _ _ b m .accept hu hmrun
  have cap5 : states+(remaining+1)+spare+8+1=states+(remaining+1+spare+8)+1 := by omega
  rw [cap5] at ht
  obtain ⟨k,hk,hkrun⟩ := seq_bounded_runs copyCount load _ _ _ a o .accept ht horun
  change a≤MarkedFieldAccess.appendRuntime fields 7 count word.length at ha
  change b≤MarkedFieldAccess.runtime (counted fields count) 8 states 0 word.length at hb
  change d≤MarkedFieldAccess.appendRuntime (stated fields count states) 4 (remaining+1) word.length at hd
  refine ⟨k,by simp only [runtime]; omega,?_⟩
  have hin : count+(states+(remaining+1)+spare+8)+2=space count states (remaining+1)+spare+1 := by unfold space; omega
  simpa only [hin] using hkrun

def boundPolynomial : Polynomial := Polynomial.add MarkedFieldCopy.appendPolynomial
  (Polynomial.add MarkedFieldCopy.polynomial (Polynomial.add (MarkedFieldExtend.polynomial 1)
    (Polynomial.add MarkedFieldCopy.appendPolynomial (Polynomial.add [8,4]
      (Polynomial.add (MarkedFieldExtend.polynomial 3) [1,1])))))
def polynomial : Polynomial := Polynomial.compose boundPolynomial [10,2]
def spacePolynomial : Polynomial := [9,1]

theorem bounds (fields : List (List Symbol)) (count states width written limit : Nat)
    (hlen : fields.length=21) (hcount : fields[7]?=some (List.replicate count .one))
    (hstates : fields[8]?=some (List.replicate states .one))
    (hwidth : fields[4]?=some (List.replicate width .one))
    (h : volume fields+21+count+states+width+written≤limit) :
    runtime fields count states width written≤polynomial.eval limit ∧
      space count states width≤spacePolynomial.eval limit := by
  let bound := 2*limit+10
  have hl := lengths fields count states width
  have hv := volumes fields count states width
  have hs := old_field fields [count] 8 states (by omega) hstates
  have hw := old_field (counted fields count) [states+1] 4 width (by omega)
    (old_field fields [count] 4 width (by omega) hwidth)
  have ha := MarkedFieldAccess.appendRuntime_le fields 7 count written bound (by omega) hcount (by dsimp [bound]; omega)
  have hb := MarkedFieldAccess.runtime_le (counted fields count) 8 states 0 written bound (by omega) hs (by dsimp [bound]; omega)
  have hc := MarkedFieldExtend.runtime_le (counted fields count) 1 states written bound (by dsimp [bound]; omega)
  have hd := MarkedFieldAccess.appendRuntime_le (stated fields count states) 4 width written bound (by omega) hw (by dsimp [bound]; omega)
  have he : MarkedFieldCopy.saveRuntime (widened fields count states width) 0 written≤Polynomial.eval [8,4] bound := by
    simp only [MarkedFieldCopy.saveRuntime,Polynomial.eval]; dsimp [bound]; omega
  have hf := MarkedFieldExtend.runtime_le (emptied fields count states width) 3 0 written bound (by dsimp [bound]; omega)
  have hg : volume fields+22≤Polynomial.eval [1,1] bound := by simp only [Polynomial.eval]; dsimp [bound]; omega
  have hall : runtime fields count states width written≤boundPolynomial.eval bound := by
    simp only [runtime,boundPolynomial,Polynomial.eval_add]; omega
  constructor
  · simpa only [polynomial,Polynomial.eval_compose,Polynomial.eval,Nat.mul_zero,Nat.add_zero,
      Nat.mul_comm limit 2,Nat.add_comm 10,bound] using hall
  · simp only [space,spacePolynomial,Polynomial.eval]; omega

theorem run_blank_tail (fields : List (List Symbol)) (count states remaining : Nat) (word : BitString)
    (left : List Symbol) (hlen : fields.length=21) (hc : Clean fields)
    (hcount : fields[7]?=some (List.replicate count .one))
    (hstates : fields[8]?=some (List.replicate states .one))
    (hwidth : fields[4]?=some (List.replicate (remaining+1) .one)) :
    ∃ k, k≤runtime fields count states (remaining+1) word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape fields (RemoteAdd.suffix 0 word 0 []) left⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (RowSourceLoop.inputTape 0 states remaining count word 0 (frame fields left) []) := by
  obtain ⟨k,hk,ht⟩ := run fields count states remaining word 0 left [] hlen hc hcount hstates hwidth
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (MarkedFieldAccess.tape_blank_tail fields 0 word (space count states (remaining+1)+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (RowSourceLoop.input_blank_tail _ _ _ _ _ _ _)⟩

end PNP.Intuitionistic.SATArithmetic.RowLoopPrepare
