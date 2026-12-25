import PNP.TM.PaddedBinaryCopy
import PNP.TM.FramedSourceSeal
import PNP.Intuitionistic.CleanSystemWriter

/-! Close and copy the tableau source, prepare the retained variable count,
and erase the entire old bank. The result is the clean writer's exact input;
old padding and arithmetic registers survive only as implicit blank tape. -/
namespace PNP.Intuitionistic.SATArithmetic.SourceWriterPrepare

open PNP.Strings PNP.TM PNP.Complexity Tape FramedOutput MarkedFieldOutput FixedFrameScan

def bank (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) :=
  before++[[],PaddedBinaryCopy.span values padding]++unary following
def closed (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) :=
  bank before (values++[true]) padding following
def sealed (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) :=
  FramedSourceSeal.fields (closed before values padding following) 0 (values++[true])
def counted (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) :=
  sealed before values padding following++[[]]
def obsolete (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) :=
  closed before values padding following++[[]]

def closeSource := through (FramedOutput.bit true) 8
def copySource := PaddedBinaryCopy.bankMachine 9 28
def copying := seq closeSource copySource
def sealSource := FramedSourceSeal.bankMachine 38
def saveCount := MarkedFieldCopy.save 40
def loadBase := MarkedFieldAccess.add 41 ⟨12,by decide⟩
def eraseOld := MarkedFieldErase.machine 39
def loading := seq loadBase eraseOld
def counting := seq saveCount loading
def finishing := seq sealSource counting
def machine := seq copying finishing

def closeRuntime (before : List (List Symbol)) (values : BitString) := 2*volume before+4*before.length+2*values.length+5
def copyRuntime (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) :=
  PaddedBinaryCopy.bankRuntime (before++[[]]) (unary following) padding 0 (values++[true]).length 0
def finishRuntime (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) (base : Nat) :=
  FramedSourceSeal.runtime (closed before values padding following) 0 (values++[true]).length+
  MarkedFieldCopy.saveRuntime (sealed before values padding following) 0 0+
  MarkedFieldAccess.runtime (counted before values padding following) 12 base 0 0+
  MarkedFieldErase.runtime (obsolete before values padding following)
def runtime (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) (base : Nat) :=
  closeRuntime before values+copyRuntime before values padding following+finishRuntime before values padding following base

theorem bank_length (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) :
    (bank before values padding following).length=before.length+following.length+2 := by
  simp only [bank,List.length_append,List.length_cons,List.length_nil,unary_length]; omega
theorem bank_volume (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) :
    volume (bank before values padding following)=volume before+values.length+padding+following.sum := by
  simp only [bank,volume_append,volume_cons,unary_volume,PaddedBinaryCopy.span,
    List.length_append,List.length_map,List.length_replicate,List.length_nil,show volume []=0 from rfl]; omega
theorem bank_clean (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat)
    (hc : Clean before) : Clean (bank before values padding following) := by
  apply clean_append _ (unary_clean following)
  apply clean_append hc
  intro f hf s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · cases hs
  · exact PaddedBinaryCopy.span_clean values padding s hs

theorem lengths (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat)
    (hb : before.length=8) (hf : following.length=28) :
    (closed before values padding following).length=38 ∧
    (sealed before values padding following).length=40 ∧
    (counted before values padding following).length=41 ∧
    (obsolete before values padding following).length=39 := by
  simp only [closed,sealed,counted,obsolete,FramedSourceSeal.fields_length,bank_length,
    List.length_append,List.length_cons,List.length_nil,hb,hf]
  decide

theorem clean (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat)
    (hc : Clean before) : Clean (closed before values padding following) ∧
    Clean (sealed before values padding following) ∧ Clean (counted before values padding following) ∧
    Clean (obsolete before values padding following) := by
  have h1 := bank_clean before (values++[true]) padding following hc
  have h2 := FramedSourceSeal.fields_clean (closed before values padding following) 0 (values++[true]) h1
  exact ⟨h1,h2,clean_append h2 (unary_clean [0]),clean_append h1 (unary_clean [0])⟩

theorem base_field (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) (base : Nat)
    (hb : before.length=8) (hf : following.length=28) (hv : following[2]?=some base) :
    (counted before values padding following)[12]?=some (List.replicate base .one) := by
  have hl := lengths before values padding following hb hf
  rw [counted,List.getElem?_append_left (by omega),sealed,FramedSourceSeal.fields,
    List.getElem?_append_left (by omega),closed,bank,List.getElem?_append_right (by simp [hb])]
  simp only [List.length_append,List.length_cons,List.length_nil,hb]
  simp only [unary,List.getElem?_map,hv,Option.map_some]

theorem close_run (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat)
    (left rest : List Symbol) (hb : before.length=8) (hc : Clean before) :
    ∃ k, k≤closeRuntime before values ∧
      steps closeSource ⟨.running closeSource.start,tape (bank before values (padding+1) following) rest left⟩ k=
        ⟨.halted .accept,tape (closed before values padding following) rest left⟩ := by
  have ht := bit_run true 0 values padding (frame before left) (.mark::data (unary following) rest)
  obtain ⟨k,hk,hr⟩ := through_run (FramedOutput.bit true) before _ _ left (2*0+2*values.length+5) hc ht
  rw [hb] at hr
  refine ⟨k,by simp only [closeRuntime]; omega,?_⟩
  simpa only [closed,bank,tape,data_append,data,PaddedBinaryCopy.span,RemoteAdd.suffix,
    List.replicate_zero,List.nil_append,List.append_assoc] using hr

theorem copy_run (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat)
    (hb : before.length=8) (hf : following.length=28) (hc : Clean before) :
    ∃ k, k≤copyRuntime before values padding following ∧ ∃ actual,
      steps copySource ⟨.running copySource.start,tape (closed before values padding following) (RemoteAdd.suffix 0 [] 0 []) []⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual
          (tape (closed before values padding following) (RemoteAdd.suffix 0 (values++[true]) 0 []) []) := by
  obtain ⟨k,hk,actual,ht,he⟩ := PaddedBinaryCopy.bank_run_blank_tail (before++[[]]) (unary following)
    (values++[true]) padding 0 [] [] (clean_append hc (unary_clean [0])) (unary_clean following)
  have hl : (before++[[]]).length=9 := by simp [hb]
  rw [hl,unary_length,hf] at ht
  refine ⟨k,hk,actual,?_,?_⟩
  · simpa only [closed,bank,List.append_assoc,List.cons_append,List.nil_append] using ht
  · simpa only [closed,bank,List.append_assoc,List.cons_append,List.nil_append,List.nil_append] using he

theorem counted_layout (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat)
    (base : Nat) (left : List Symbol) :
    tape (counted before values padding following) (RemoteAdd.suffix base [] 0 []) left=
      tape (obsolete before values padding following)
        ((values++[true]).map bitToSymbol++ .mark:: .mark::RemoteAdd.suffix base [] 0 []) left := by
  simp only [counted,sealed,obsolete,FramedSourceSeal.fields,tape,data_append,data,List.replicate_zero,
    List.nil_append,List.append_assoc]

theorem finish_run (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) (base : Nat)
    (hb : before.length=8) (hf : following.length=28) (hc : Clean before) (hv : following[2]?=some base) :
    ∃ k, k≤finishRuntime before values padding following base ∧ ∃ actual,
      steps finishing ⟨.running finishing.start,
        tape (closed before values padding following) (RemoteAdd.suffix 0 (values++[true]) 0 []) []⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (ConstraintWriter.inputTape (values++[true]) 0 base [] 0 [] []) := by
  have hl := lengths before values padding following hb hf
  have hclean := clean before values padding following hc
  obtain ⟨a,ha,first,ht,he⟩ := FramedSourceSeal.bank_run_blank_tail (closed before values padding following) 0 (values++[true]) [] hclean.1
  rw [hl.1] at ht
  obtain ⟨b,hb',hu⟩ := MarkedFieldCopy.save_run (sealed before values padding following) 0 [] 0 [] [] hclean.2.1
  rw [hl.2.1] at hu
  obtain ⟨second,hv',he'⟩ := run_of_tapeEquiv saveCount
    (he.trans (MarkedFieldAccess.tape_blank_tail _ 0 [] 2 []).symm) hu
  have hcounted : (sealed before values padding following)++[List.replicate 0 Symbol.one]=counted before values padding following := rfl
  rw [hcounted] at he'
  have hsecond := he'.trans (MarkedFieldAccess.tape_blank_tail _ 0 [] 1 [])
  obtain ⟨c,hc',hw⟩ := MarkedFieldAccess.add_run (counted before values padding following) ⟨12,by decide⟩ base 0 [] 0 [] []
    hl.2.2.1 hclean.2.2.1 (base_field before values padding following base hb hf hv)
  obtain ⟨third,hx,he''⟩ := run_of_tapeEquiv loadBase
    (hsecond.trans (MarkedFieldAccess.tape_blank_tail _ 0 [] (base+0+1) []).symm) hw
  simp only [Nat.zero_add] at he''
  have hthird := he''.trans (MarkedFieldAccess.tape_blank_tail _ base [] 1 [])
  obtain ⟨d,hd,hy⟩ := MarkedFieldErase.run (obsolete before values padding following)
    ((values++[true]).map bitToSymbol++ .mark:: .mark::RemoteAdd.suffix base [] 0 []) [] hclean.2.2.2
  rw [hl.2.2.2,←counted_layout] at hy
  obtain ⟨actual,hz,he3⟩ := run_of_tapeEquiv eraseOld hthird hy
  have hfinal : TapeEquiv (FramedSourceLoop.marked
      ((values++[true]).map bitToSymbol++ .mark:: .mark::RemoteAdd.suffix base [] 0 [])
      (List.replicate (MarkedFieldErase.freed (obsolete before values padding following)) .blank++[]))
      (ConstraintWriter.inputTape (values++[true]) 0 base [] 0 [] []) := by
    refine ⟨rfl,?_,ListEquiv.refl _⟩
    simp only [List.append_nil]
    exact blanks_equiv _
  obtain ⟨e,heB,hload⟩ := seq_bounded_runs loadBase eraseOld _ _ _ c d .accept hx hz
  obtain ⟨f,hfB,hcount⟩ := seq_bounded_runs saveCount loading _ _ _ b e .accept hv' hload
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs sealSource counting _ _ _ a f .accept ht hcount
  exact ⟨k,by simp only [finishRuntime,sealed,List.length_nil] at *; omega,actual,hr,he3.trans hfinal⟩

theorem run (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat) (base : Nat)
    (hb : before.length=8) (hf : following.length=28) (hc : Clean before) (hv : following[2]?=some base) :
    ∃ k, k≤runtime before values padding following base ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape (bank before values (padding+1) following) (RemoteAdd.suffix 0 [] 0 []) []⟩ k=
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (ConstraintWriter.inputTape (values++[true]) 0 base [] 0 [] []) := by
  obtain ⟨a,ha,ht⟩ := close_run before values padding following [] (RemoteAdd.suffix 0 [] 0 []) hb hc
  obtain ⟨b,hb',first,hu,he⟩ := copy_run before values padding following hb hf hc
  obtain ⟨c,hc',out,hv',he'⟩ := finish_run before values padding following base hb hf hc hv
  obtain ⟨actual,hw,he''⟩ := run_of_tapeEquiv finishing he hv'
  obtain ⟨d,hd,hcopy⟩ := seq_bounded_runs closeSource copySource _ _ _ a b .accept ht hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs copying finishing _ _ _ d c .accept hcopy hw
  exact ⟨k,by simp only [runtime]; omega,actual,hr,he''.trans he'⟩

def stagePolynomial : Polynomial := Polynomial.add [5,4] (Polynomial.add PaddedBinaryCopy.bankPolynomial
  (Polynomial.add FramedSourceSeal.polynomial (Polynomial.add [8,4]
    (Polynomial.add MarkedFieldCopy.polynomial MarkedFieldErase.polynomial))))
def polynomial : Polynomial := Polynomial.compose stagePolynomial [4,4]

theorem measure_bound (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat)
    (base limit : Nat) (hb : before.length=8) (hf : following.length=28) (hv : base≤following.sum)
    (h : volume (bank before values (padding+1) following)+38≤limit) :
    volume before+before.length+values.length+padding+following.sum+following.length+base+4≤Polynomial.eval [4,2] limit := by
  rw [bank_volume] at h
  simp only [hb,hf,Polynomial.eval]
  omega

theorem measure_bound_of_eq (fields before : List (List Symbol)) (values : BitString) (padding : Nat)
    (following : List Nat) (base limit : Nat) (hb : before.length=8) (hf : following.length=28)
    (hv : base≤following.sum) (he : fields=bank before values (padding+1) following)
    (h : volume fields+38≤limit) :
    volume before+before.length+values.length+padding+following.sum+following.length+base+4≤Polynomial.eval [4,2] limit := by
  rw [he] at h
  exact measure_bound before values padding following base limit hb hf hv h

theorem runtime_le (before : List (List Symbol)) (values : BitString) (padding : Nat) (following : List Nat)
    (base limit : Nat) (hb : before.length=8) (hf : following.length=28) (hv : following[2]?=some base)
    (h : volume before+before.length+values.length+padding+following.sum+following.length+base+4≤limit) :
    runtime before values padding following base≤polynomial.eval limit := by
  let bound := 4+4*limit
  have hl := lengths before values padding following hb hf
  have hs : volume (closed before values padding following)+38+(values++[true]).length+base+4≤bound := by
    simp only [closed,bank_volume,List.length_append,List.length_cons,List.length_nil] at *
    dsimp only [bound]; omega
  have hsealed : volume (sealed before values padding following)+40+base+2≤bound := by
    simp only [sealed,FramedSourceSeal.fields_volume]; omega
  have hcounted : volume (counted before values padding following)+41+base≤bound := by
    simp only [counted,volume_append,volume_cons,List.length_nil,show volume []=0 from rfl]; omega
  have hobsolete : volume (obsolete before values padding following)+39≤bound := by
    simp only [obsolete,volume_append,volume_cons,List.length_nil,show volume []=0 from rfl]; omega
  have h1 : closeRuntime before values≤Polynomial.eval [5,4] bound := by
    simp only [closeRuntime,Polynomial.eval]; dsimp only [bound]; omega
  have h2 := PaddedBinaryCopy.bankRuntime_le (before++[[]]) (unary following) padding 0 (values++[true]).length 0 bound (by
    simp only [volume_append,volume_cons,unary_volume,List.length_append,List.length_cons,List.length_nil,
      unary_length,show volume []=0 from rfl]
    dsimp only [bound]; omega)
  have h3 := FramedSourceSeal.runtime_le (closed before values padding following) 0 (values++[true]).length bound
    (by rw [hl.1]; omega)
  have h4 : MarkedFieldCopy.saveRuntime (sealed before values padding following) 0 0≤Polynomial.eval [8,4] bound := by
    simp only [MarkedFieldCopy.saveRuntime,hl.2.1,Polynomial.eval]; omega
  have h5 := MarkedFieldAccess.runtime_le (counted before values padding following) 12 base 0 0 bound
    (by rw [hl.2.2.1]; decide) (base_field before values padding following base hb hf hv)
    (by rw [hl.2.2.1]; omega)
  have h6 := MarkedFieldErase.runtime_le (obsolete before values padding following) bound (by rw [hl.2.2.2]; exact hobsolete)
  have hp : polynomial.eval limit=stagePolynomial.eval bound := by
    simp only [polynomial,Polynomial.eval_compose,Polynomial.eval,Nat.mul_zero,Nat.add_zero]
    simp only [bound,Nat.mul_comm]
  rw [hp,stagePolynomial,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_add]
  simp only [runtime,finishRuntime,copyRuntime]
  omega

end PNP.Intuitionistic.SATArithmetic.SourceWriterPrepare
