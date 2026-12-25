import PaperIConventionalBackward

/-! Exact coordinate identities for the two physical sweep output
representations. Each directional head flag is transported exactly one
column; each write uses the OLD flag. No new flag can cascade in one
pass. This handles the physical read/write coordination independently
of origin/right-sentinel direction normalization. -/
namespace PaperI.ConventionalTrack
noncomputable section

theorem forward_length (A:ForwardPlan) (c:Carry) (cols:List Column) :
    (forwardGrid A c cols).length=cols.length := by
  induction cols generalizing c with
  | nil=>rfl
  | cons B bs ih=>simp [forwardGrid,ih]

theorem backward_length (L:Carry) (c:Carry) (cols:List Column) :
    (backwardGrid L c cols).length=cols.length := by
  induction cols generalizing c with
  | nil=>rfl
  | cons B bs ih=>simp [backwardGrid,ih]

theorem forward_at (A:ForwardPlan) (c:Carry) (cols:List Column) (i:Nat) (h:i<cols.length) :
    (forwardGrid A c cols)[i]'(by rw [forward_length];exact h) =
      fwdColumn A (if h0:i=0 then c else fwdNext (cols[i-1]'(by omega))) cols[i] := by
  induction cols generalizing c i with
  | nil=>simp at h
  | cons B bs ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      have hh:i<bs.length:=by simpa using h
      simp only [forwardGrid,List.getElem_cons_succ,Nat.succ_ne_zero,dif_neg]
      rw [ih (fwdNext B) i hh]
      cases i <;> rfl

theorem backward_at (L:Carry) (c:Carry) (cols:List Column) (i:Nat) (h:i<cols.length) :
    (backwardGrid L c cols)[i]'(by rw [backward_length];exact h) =
      backColumn L (if h0:i=0 then c else fwdNext (cols[i-1]'(by omega))) cols[i] := by
  induction cols generalizing c i with
  | nil=>simp at h
  | cons B bs ih=>
    cases i with
    | zero=>rfl
    | succ i=>
      have hh:i<bs.length:=by simpa using h
      simp only [backwardGrid,List.getElem_cons_succ,Nat.succ_ne_zero,dif_neg]
      rw [ih (fwdNext B) i hh]
      cases i <;> rfl

theorem forward_payload_at (A:ForwardPlan) (c:Carry) (cols:List Column) (i:Nat) (h:i<cols.length) (j:Fin 6) :
    (((forwardGrid A c cols)[i]'(by rw [forward_length];exact h)) j).value=
      if (cols[i] j).flag && A.write j then A.value j else (cols[i] j).value := by
  rw [forward_at A c cols i h]
  rfl

theorem forward_flag_at (A:ForwardPlan) (c:Carry) (cols:List Column) (i:Nat) (h:i<cols.length) (j:Fin 6) :
    (((forwardGrid A c cols)[i]'(by rw [forward_length];exact h)) j).flag=
      if A.right j then
        if h0:i=0 then c j else ((cols[i-1]'(by omega)) j).flag
      else (cols[i] j).flag := by
  rw [forward_at A c cols i h]
  simp only [fwdColumn,forwardSlot,outputFlag]
  split
  · split <;> simp [fwdNext]
  · rfl

def fullGrid (A:ForwardPlan) (L:Carry) (cols:List Column) : List Column :=
  (backwardGrid L (fun _=>false) (forwardGrid A (fun _=>false) cols).reverse).reverse

theorem full_length (A:ForwardPlan) (L:Carry) (cols:List Column) :
    (fullGrid A L cols).length=cols.length := by
  simp [fullGrid,forward_length,backward_length]

theorem back_preserve (L:Carry) (c:Carry) (cols:List Column) (i:Nat) (h:i<cols.length) (j:Fin 6) :
    (((backwardGrid L c cols)[i]'(by rw [backward_length];exact h)) j).value=(cols[i] j).value := by
  rw [backward_at L c cols i h]
  rfl

theorem elem_index_congr {α : Type} (xs : List α) {i k : Nat} (he:i=k) (hi:i<xs.length) (hk:k<xs.length) : xs[i]=xs[k] := by
  subst k
  rfl

theorem backward_reversed_payload (L:Carry) (cols:List Column) (i:Nat) (h:i<cols.length) (j:Fin 6) :
    ((((backwardGrid L (fun _=>false) cols.reverse).reverse)[i]'(by simp [backward_length];exact h)) j).value=
      (cols[i] j).value := by
  rw [List.getElem_reverse]
  let out:=backwardGrid L (fun _=>false) cols.reverse
  have hlen:out.length=cols.length:=by simp [out,backward_length]
  have hi:cols.length-1-i<cols.reverse.length:=by simp;omega
  have ho:cols.length-1-i<out.length:=by rw [hlen];omega
  have hidx:out.length-1-i=cols.length-1-i:=by omega
  rw [elem_index_congr out hidx (by omega) ho]
  have he:=back_preserve L (fun _=>false) cols.reverse (cols.length-1-i) hi j
  rw [List.getElem_reverse] at he
  have hidx':cols.length-1-(cols.length-1-i)=i:=by omega
  rw [elem_index_congr cols hidx' (by omega) h] at he
  exact he

theorem payload_full (A:ForwardPlan) (L:Carry) (cols:List Column) (i:Nat) (h:i<cols.length) (j:Fin 6) :
    (((fullGrid A L cols)[i]'(by rw [full_length];exact h)) j).value=
      if (cols[i] j).flag && A.write j then A.value j else (cols[i] j).value := by
  unfold fullGrid
  rw [backward_reversed_payload L (forwardGrid A (fun _=>false) cols) i (by rwa [forward_length]) j]
  exact forward_payload_at A _ cols i h j

theorem backward_reversed_flag (L:Carry) (cols:List Column) (i:Nat) (h:i<cols.length) (j:Fin 6) :
    ((((backwardGrid L (fun _=>false) cols.reverse).reverse)[i]'(by simp [backward_length];exact h)) j).flag=
      if L j then
        if hi:i+1<cols.length then (cols[i+1] j).flag else false
      else (cols[i] j).flag := by
  rw [List.getElem_reverse]
  let out:=backwardGrid L (fun _=>false) cols.reverse
  have hlen:out.length=cols.length:=by simp [out,backward_length]
  have hi:cols.length-1-i<cols.reverse.length:=by simp;omega
  have ho:cols.length-1-i<out.length:=by rw [hlen];omega
  have hidx:out.length-1-i=cols.length-1-i:=by omega
  rw [elem_index_congr out hidx (by omega) ho]
  rw [backward_at L (fun _=>false) cols.reverse (cols.length-1-i) hi]
  simp only [backColumn,backSlot,backFlag]
  by_cases hl:L j
  · simp only [hl,if_true]
    by_cases hnext:i+1<cols.length
    · have hz:cols.length-1-i≠0:=by omega
      rw [dif_neg hz,dif_pos hnext]
      simp only [fwdNext,List.getElem_reverse]
      have hidx':cols.length-1-(cols.length-1-i-1)=i+1:=by omega
      rw [elem_index_congr cols hidx' (by omega) hnext]
    · have hz:cols.length-1-i=0:=by omega
      simp [hz,hnext]
  · have hf:L j=false:=Bool.eq_false_of_not_eq_true hl
    simp only [hf,Bool.false_eq_true,if_false]
    rw [List.getElem_reverse]
    have hidx':cols.length-1-(cols.length-1-i)=i:=by omega
    rw [elem_index_congr cols hidx' (by omega) h]

theorem flag_full (A:ForwardPlan) (L:Carry) (cols:List Column) (i:Nat) (h:i<cols.length) (j:Fin 6)
    (hdir:L j=true→A.right j=false) :
    (((fullGrid A L cols)[i]'(by rw [full_length];exact h)) j).flag=
      if L j then
        if hi:i+1<cols.length then (cols[i+1] j).flag else false
      else if A.right j then
        if h0:i=0 then false else ((cols[i-1]'(by omega)) j).flag
      else (cols[i] j).flag := by
  unfold fullGrid
  rw [backward_reversed_flag L (forwardGrid A (fun _=>false) cols) i (by rwa [forward_length]) j]
  by_cases hl:L j
  · simp only [hl,if_true,forward_length]
    split
    · next hi=>rw [forward_flag_at A _ cols (i+1) hi j,hdir hl];rfl
    · rfl
  · simp only [hl,if_false]
    exact forward_flag_at A _ cols i h j

#print axioms forward_length
#print axioms backward_length
#print axioms forward_at
#print axioms backward_at
#print axioms forward_payload_at
#print axioms forward_flag_at
#print axioms full_length
#print axioms back_preserve
#print axioms elem_index_congr
#print axioms backward_reversed_payload
#print axioms payload_full
#print axioms backward_reversed_flag
#print axioms flag_full
end
end PaperI.ConventionalTrack
