import PNP.TM.MarkedFieldCopy

/-! Address a unary field at a fixed position in an otherwise arbitrary
mark-free bank. These wrappers compile only delimiter positions and retain
the existing cell-by-cell copying and register-insertion machines. -/
namespace PNP.TM.MarkedFieldAccess

open PNP.Strings PNP.Complexity Tape FramedOutput MarkedFieldOutput FixedFrameScan

def add (n : Nat) (source : Fin n) := MarkedFieldCopy.machine source.val (n-(source.val+1))
def append (n : Nat) (source : Fin n) := MarkedFieldCopy.append source.val (n-(source.val+1))
def runtime (fields : List (List Symbol)) (source count index written : Nat) : Nat :=
  MarkedFieldCopy.runtime (fields.take source) (fields.drop (source+1)) count index written
def appendRuntime (fields : List (List Symbol)) (source count written : Nat) : Nat :=
  MarkedFieldCopy.appendRuntime (fields.take source) (fields.drop (source+1)) count written

theorem split (fields : List (List Symbol)) (source count : Nat) (hi : source<fields.length)
    (hv : fields[source]?=some (List.replicate count .one)) :
    fields.take source++List.replicate count .one::fields.drop (source+1)=fields := by
  have hs := List.take_append_drop source fields
  rw [List.drop_eq_getElem_cons hi] at hs
  rw [List.getElem?_eq_getElem hi] at hv
  simpa only [Option.some.inj hv] using hs

theorem add_run (fields : List (List Symbol)) (source : Fin n) (count index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hlen : fields.length=n) (hc : Clean fields)
    (hv : fields[source.val]?=some (List.replicate count .one)) :
    ∃ k, k≤runtime fields source.val count index word.length ∧
      steps (add n source) ⟨.running (add n source).start,
        tape fields (RemoteAdd.suffix index word (count+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape fields (RemoteAdd.suffix (index+count) word (spare+1) right) left⟩ := by
  have hi : source.val<fields.length := by omega
  have hs := split fields source.val count hi hv
  obtain ⟨k,hk,ht⟩ := MarkedFieldCopy.run (fields.take source.val) (fields.drop (source.val+1)) count index word spare left right
    (fun f hf => hc f (List.mem_of_mem_take hf)) (fun f hf => hc f (List.mem_of_mem_drop hf))
  have hb : (fields.take source.val).length=source.val := List.length_take_of_le (by omega)
  have ha : (fields.drop (source.val+1)).length=n-(source.val+1) := by simp only [List.length_drop,hlen]
  rw [hb,ha,hs] at ht
  exact ⟨k,hk,ht⟩

theorem append_run (fields : List (List Symbol)) (source : Fin n) (count : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hlen : fields.length=n) (hc : Clean fields)
    (hv : fields[source.val]?=some (List.replicate count .one)) :
    ∃ k, k≤appendRuntime fields source.val count word.length ∧
      steps (append n source) ⟨.running (append n source).start,
        tape fields (RemoteAdd.suffix 0 word (count+spare+2) right) left⟩ k=
          ⟨.halted .accept,tape (fields++[List.replicate count .one]) (RemoteAdd.suffix 0 word (spare+1) right) left⟩ := by
  have hi : source.val<fields.length := by omega
  have hs := split fields source.val count hi hv
  obtain ⟨k,hk,ht⟩ := MarkedFieldCopy.append_run (fields.take source.val) (fields.drop (source.val+1)) count word spare left right
    (fun f hf => hc f (List.mem_of_mem_take hf)) (fun f hf => hc f (List.mem_of_mem_drop hf))
  have hb : (fields.take source.val).length=source.val := List.length_take_of_le (by omega)
  have ha : (fields.drop (source.val+1)).length=n-(source.val+1) := by simp only [List.length_drop,hlen]
  rw [hb,ha,hs] at ht
  exact ⟨k,hk,ht⟩

theorem split_measure (fields : List (List Symbol)) (source count : Nat) (hi : source<fields.length)
    (hv : fields[source]?=some (List.replicate count .one)) :
    volume (fields.take source)+(fields.take source).length+count+
      volume (fields.drop (source+1))+(fields.drop (source+1)).length+1=volume fields+fields.length := by
  have hs := split fields source count hi hv
  have hvol := congrArg volume hs
  have hlen := congrArg List.length hs
  simp only [volume_append,volume_cons,List.length_replicate,List.length_append,List.length_cons] at hvol hlen
  omega

theorem runtime_le (fields : List (List Symbol)) (source count index written limit : Nat)
    (hi : source<fields.length) (hv : fields[source]?=some (List.replicate count .one))
    (h : volume fields+fields.length+index+written≤limit) :
    runtime fields source count index written≤MarkedFieldCopy.polynomial.eval limit := by
  have hs := split_measure fields source count hi hv
  exact MarkedFieldCopy.runtime_le _ _ _ _ _ _ (by omega)

theorem appendRuntime_le (fields : List (List Symbol)) (source count written limit : Nat)
    (hi : source<fields.length) (hv : fields[source]?=some (List.replicate count .one))
    (h : volume fields+fields.length+written≤limit) :
    appendRuntime fields source count written≤MarkedFieldCopy.appendPolynomial.eval limit := by
  have hs := split_measure fields source count hi hv
  exact MarkedFieldCopy.appendRuntime_le _ _ _ _ _ (by omega)

theorem data_blank_tail (fields : List (List Symbol)) (index : Nat) (word : BitString) (capacity : Nat) :
    data fields (RemoteAdd.suffix index word capacity [])=
      data fields (RemoteAdd.suffix index word 0 [])++List.replicate capacity .blank := by
  induction fields with
  | nil => simp [data,RemoteAdd.suffix,List.append_assoc]
  | cons field fields ih => simp only [data,ih,List.append_assoc,List.cons_append]

theorem tape_blank_tail (fields : List (List Symbol)) (index : Nat) (word : BitString)
    (capacity : Nat) (left : List Symbol) :
    TapeEquiv (tape fields (RemoteAdd.suffix index word capacity []) left)
      (tape fields (RemoteAdd.suffix index word 0 []) left) := by
  refine ⟨rfl,ListEquiv.refl _,?_⟩
  change ListEquiv (data fields (RemoteAdd.suffix index word capacity [])) (data fields (RemoteAdd.suffix index word 0 []))
  rw [data_blank_tail]
  exact trailing_blanks_equiv _ _

end PNP.TM.MarkedFieldAccess
