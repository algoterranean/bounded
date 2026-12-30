import WRepWord2458
import NativeRoster2450

/-! Apply the checked actual WRep→formed theorem to arbitrary represented
numeric arguments, including marked raw words and unary seed input.
Both marked and decoded output are available. -/
namespace ATG.PaperII.WRepRepresented2458
open ATG.PaperII.WRepWord2458 ATG.PaperII.ForwardStages2442
open ATG.PaperII.NativeRoster2450
open ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMRecordFields
open ATG.PaperII.PCMRecordCompose ATG.PaperII.PCMWordCompFull
open ATG.PaperII.ConePack
open ATG.AdviceNative2431 ATG.C2438 ATG.C2430
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open PaperI.Native Filter
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem wrep_tuple_rep {n : Nat} (U : Ultrafilter Nat)
    (f : Word→Word) (hf : WRep f) (r : Fin n→Seq)
    (hr : ∀ j,represented U (r j)) :
    represented U (fun m=>markNum (f (inputCode (fun j=>r j m)))) := by
  obtain ⟨t,ht⟩:=wrep_tuple_formed (n:=n) f hf
  exact represented_equiv U ((fullHull U).term_rep t r hr)
    (Filter.Eventually.of_forall (fun m=>(ht _).symm))

def unmarkTerm {n : Nat} (t : Term n) : Term n := lowT (ms t one) t

theorem unmarkTerm_exact {n : Nat} (t : Term n) (x : Args n)
    (w : Word) (h : evalTerm t x=markNum w) :
    evalTerm (unmarkTerm t) x=decodeBits w := by
  unfold unmarkTerm
  rw [lowT_exact]
  change evalTerm t x%2^((evalTerm t x)/2).size=_
  rw [h,markClock,markLow]

theorem wrep_tuple_decoded_formed {n : Nat} (f : Word→Word) (hf : WRep f) :
    ∃ t : Term n,∀ x,evalTerm t x=decodeBits (f (inputCode x)) := by
  obtain ⟨t,ht⟩:=wrep_tuple_formed (n:=n) f hf
  exact ⟨unmarkTerm t,fun x=>unmarkTerm_exact t x _ (ht x)⟩

theorem wrep_tuple_decoded_rep {n : Nat} (U : Ultrafilter Nat)
    (f : Word→Word) (hf : WRep f) (r : Fin n→Seq)
    (hr : ∀ j,represented U (r j)) :
    represented U (fun m=>decodeBits (f (inputCode (fun j=>r j m)))) := by
  obtain ⟨t,ht⟩:=wrep_tuple_decoded_formed (n:=n) f hf
  exact represented_equiv U ((fullHull U).term_rep t r hr)
    (Filter.Eventually.of_forall (fun m=>(ht _).symm))

/-- One argument decoded from the actual ConePack input. -/
theorem inputCode_one (x : Nat) : nth 0 (inputCode (fun _ : Fin 1=>x))=x.bits := by
  change nth 0 (encode [x.bits])=x.bits
  rw [nth_encode]
  rfl
  simp

theorem wrep_unary_formed (f : Word→Word) (hf : WRep f) :
    ∃ t : Term 1,∀ x,evalTerm t (fun _=>x)=markNum (f x.bits) := by
  obtain ⟨t,ht⟩:=wrep_tuple_formed (n:=1) (fun w=>f (nth 0 w))
    (wordComp f (nth 0) hf (nth_rep 0))
  refine ⟨t,fun x=>?_⟩
  rw [ht,inputCode_one]

theorem wrep_unary_decoded_rep (U : Ultrafilter Nat) (f : Word→Word) (hf : WRep f)
    (r : Seq) (hr : represented U r) :
    represented U (fun m=>decodeBits (f (r m).bits)) := by
  have h := wrep_tuple_decoded_rep (n:=1) U (fun w=>f (nth 0 w))
    (wordComp f (nth 0) hf (nth_rep 0)) (fun _=>r) (fun _=>hr)
  apply represented_equiv U h
  exact Filter.Eventually.of_forall (fun m=>by
    change decodeBits (f (r m).bits)=decodeBits (f (nth 0 (inputCode (fun _ : Fin 1=>r m))))
    rw [inputCode_one])

theorem wrep_seed_decoded_rep (U : Ultrafilter Nat) (f : Word→Word) (hf : WRep f) :
    represented U (fun m=>decodeBits (f (List.replicate m true))) := by
  have h:=wrep_unary_decoded_rep U f hf seed (core_represented U CoreRep.seed)
  exact represented_equiv U h
    (Filter.Eventually.of_forall (fun m=>by rw [seed_bits_replicate]))

theorem wrep_unary_marked_rep (U : Ultrafilter Nat) (f : Word→Word) (hf : WRep f)
    (r : Seq) (hr : represented U r) :
    represented U (fun m=>markNum (f (r m).bits)) := by
  obtain ⟨t,ht⟩:=wrep_unary_formed f hf
  exact represented_equiv U ((fullHull U).term_rep t (fun _=>r) (fun _=>hr))
    (Filter.Eventually.of_forall (fun m=>(ht _).symm))

theorem wrep_seed_marked_rep (U : Ultrafilter Nat) (f : Word→Word) (hf : WRep f) :
    represented U (fun m=>markNum (f (List.replicate m true))) := by
  have h:=wrep_unary_marked_rep U f hf seed (core_represented U CoreRep.seed)
  exact represented_equiv U h
    (Filter.Eventually.of_forall (fun m=>by rw [seed_bits_replicate]))

/-- Unpack each represented raw word's own numeric marker before
constructing the actual raw input record. This preserves trailing false
bits and removes no literal marker belonging to the raw word itself. -/
def rawFrame (n : Nat) : Word→Word :=
  packFields (List.ofFn (fun j : Fin n=>fun w=>strip (nth j.val w)))

theorem rawFrame_rep (n : Nat) : WRep (rawFrame n) := by
  apply packFields_rep
  intro f hf
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hf
  exact wordComp strip (nth j.val) PCMStrip.strip_rep (nth_rep j.val)

theorem inputCode_marked_exact {n : Nat} (x : Fin n→Word) (j : Fin n) :
    nth j.val (inputCode (fun k=>markNum (x k)))=mark (x j) := by
  unfold inputCode
  rw [nth_encode _ _ (by simpa using j.isLt)]
  simp [List.getD_eq_getElem?_getD,j.isLt,markNum_bits_exact]

theorem rawFrame_exact {n : Nat} (x : Fin n→Word) :
    rawFrame n (inputCode (fun j=>markNum (x j)))=encode (List.ofFn x) := by
  unfold rawFrame packFields
  rw [List.map_ofFn]
  congr 1
  congr 1
  funext j
  change strip (nth j.val (inputCode (fun k=>markNum (x k))))=x j
  rw [inputCode_marked_exact]
  simp [strip,unmark_mark]

theorem wrep_raw_tuple_formed {n : Nat} (f : Word→Word) (hf : WRep f) :
    ∃ t : Term n,∀ x : Fin n→Word,
      evalTerm t (fun j=>markNum (x j))=markNum (f (encode (List.ofFn x))) := by
  obtain ⟨t,ht⟩:=wrep_tuple_formed (n:=n) (fun w=>f (rawFrame n w))
    (wordComp f (rawFrame n) hf (rawFrame_rep n))
  refine ⟨t,fun x=>?_⟩
  rw [ht,rawFrame_exact]

theorem wrep_raw_tuple_rep {n : Nat} (U : Ultrafilter Nat)
    (f : Word→Word) (hf : WRep f) (r : Fin n→Nat→Word)
    (hr : ∀ j,represented U (fun m=>markNum (r j m))) :
    represented U (fun m=>markNum (f (encode (List.ofFn fun j=>r j m)))) := by
  obtain ⟨t,ht⟩:=wrep_raw_tuple_formed (n:=n) f hf
  have h := (fullHull U).term_rep t (fun j m=>markNum (r j m)) hr
  exact represented_equiv U h (Filter.Eventually.of_forall (fun m=>(ht _).symm))

theorem wrep_raw_tuple_decoded_rep {n : Nat} (U : Ultrafilter Nat)
    (f : Word→Word) (hf : WRep f) (r : Fin n→Nat→Word)
    (hr : ∀ j,represented U (fun m=>markNum (r j m))) :
    represented U (fun m=>decodeBits (f (encode (List.ofFn fun j=>r j m)))) := by
  obtain ⟨t,ht⟩:=wrep_raw_tuple_formed (n:=n) f hf
  have h := (fullHull U).term_rep (unmarkTerm t) (fun j m=>markNum (r j m)) hr
  exact represented_equiv U h (Filter.Eventually.of_forall
    (fun m=>(unmarkTerm_exact t _ _ (ht _)).symm))

#print axioms wrep_tuple_rep
#print axioms wrep_tuple_decoded_formed
#print axioms wrep_tuple_decoded_rep
#print axioms wrep_unary_formed
#print axioms wrep_unary_decoded_rep
#print axioms wrep_seed_decoded_rep
#print axioms wrep_unary_marked_rep
#print axioms wrep_seed_marked_rep
#print axioms rawFrame_rep
#print axioms rawFrame_exact
#print axioms wrep_raw_tuple_formed
#print axioms wrep_raw_tuple_rep
#print axioms wrep_raw_tuple_decoded_rep
end
end ATG.PaperII.WRepRepresented2458
