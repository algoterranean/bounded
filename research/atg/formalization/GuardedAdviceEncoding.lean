import GuardedResourcePrograms

/-! Fixed finite numeric advice is serialized by one-hot rows of width
T+1, T=1+24r. The original r data bits remain independent, and reading
an advice field is a pure bounded-number selection, not an oracle. -/
set_option linter.unusedSimpArgs false
namespace ATG.GuardedAdviceEncoding
open ATG.GuardedResourcePrograms
open ATG.CoordinateResourcePrograms (Value getN getS getNS getSS numEnv strEnv)
open ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.TwoSorted ATG.BoundedSelectorEval
open PaperI.Native PaperI.NativeFormula
noncomputable section

def T (r : Nat) := 1+24*r
def start (r : Nat) := 2*r+1
def adviceWidth (r : Nat) := T r+1
def packSize (r k : Nat) := start r+k*adviceWidth r+1

def packedBit (r k : Nat) (a : Nat→Nat) (X : Bits) (i : Nat) : Bool :=
  if i<r then true else if i=r then false else
  if i<start r then X.getD (i-(r+1)) false else
  if i<start r+k*adviceWidth r then
    decide ((i-start r)%adviceWidth r=a ((i-start r)/adviceWidth r))
  else decide (i=start r+k*adviceWidth r)

def pack (r k : Nat) (a : Nat→Nat) (X : Bits) : Bits :=
  List.ofFn (fun i : Fin (packSize r k)=>packedBit r k a X i)

theorem pack_length (r k : Nat) (a : Nat→Nat) (X : Bits) :
    (pack r k a X).length=packSize r k := by simp only [pack,List.length_ofFn]

theorem pack_get (r k : Nat) (a : Nat→Nat) (X : Bits) (i : Nat) (hi : i<packSize r k) :
    (pack r k a X).getD i false=packedBit r k a X i := by
  have hlen : i<(pack r k a X).length := by rwa [pack_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen]
  change (pack r k a X)[i]=_
  unfold pack
  rw [List.getElem_ofFn]

theorem pack_canon (r k : Nat) (a : Nat→Nat) (X : Bits) : Canon (pack r k a X) := by
  right
  let j:=start r+k*adviceWidth r
  have hj : packSize r k=j+1 := rfl
  have h := pack_get r k a X j (by omega : j<packSize r k)
  have hp : packedBit r k a X j=true := by
    have hstart : r<start r := by unfold start;omega
    simp [packedBit,j,show ¬start r+k*adviceWidth r<r by omega,
      show start r+k*adviceWidth r≠r by omega,
      show ¬start r+k*adviceWidth r<start r by omega]
  have hbit := h.trans hp
  rw [List.getLast?_eq_getElem?]
  rw [pack_length,hj]
  change (pack r k a X)[j]?=some true
  have hlen : j<(pack r k a X).length := by rw [pack_length,hj];omega
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen] using hbit

theorem header_bit (r k : Nat) (a : Nat→Nat) (X : Bits) (i : Nat) (hi : i<r) :
    rawBit i (pack r k a X) := by
  change (pack r k a X).getD i false=true
  rw [pack_get _ _ _ _ _ (by unfold packSize start;omega)]
  simp [packedBit,hi]

theorem header_end (r k : Nat) (a : Nat→Nat) (X : Bits) :
    ¬rawBit r (pack r k a X) := by
  change (pack r k a X).getD r false≠true
  rw [pack_get _ _ _ _ _ (by unfold packSize start;omega)]
  simp [packedBit]

theorem data_bit (r k : Nat) (a : Nat→Nat) (X : Bits) (i : Nat) (hi : i<r) :
    rawBit (r+1+i) (pack r k a X) ↔ rawBit i X := by
  change (pack r k a X).getD (r+1+i) false=true ↔ X.getD i false=true
  rw [pack_get _ _ _ _ _ (by unfold packSize start;omega)]
  have he : r+1+i-(r+1)=i := by omega
  simp [packedBit,start,show ¬r+1+i<r by omega,show r+1+i≠r by omega,
    show r+1+i<2*r+1 by omega,he]

theorem advice_bit (r k : Nat) (a : Nat→Nat) (X : Bits) (j i : Nat)
    (hj : j<k) (hi : i≤T r) :
    rawBit (start r+j*adviceWidth r+i) (pack r k a X) ↔ i=a j := by
  have hw : i<adviceWidth r := by unfold adviceWidth;omega
  have hmul : j*adviceWidth r+i<k*adviceWidth r := by
    calc
      _ < (j+1)*adviceWidth r := by rw [Nat.add_mul,Nat.one_mul];omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hs : r<start r := by unfold start;omega
  change (pack r k a X).getD (start r+j*adviceWidth r+i) false=true ↔ _
  rw [pack_get _ _ _ _ _ (by unfold packSize;omega)]
  have he : start r+j*adviceWidth r+i-start r=j*adviceWidth r+i := by omega
  simp only [packedBit,if_neg (show ¬start r+j*adviceWidth r+i<r by omega),
    if_neg (show start r+j*adviceWidth r+i≠r by omega),
    if_neg (show ¬start r+j*adviceWidth r+i<start r by omega),
    if_pos (show start r+j*adviceWidth r+i<start r+k*adviceWidth r by omega),he,
    decide_eq_true_eq]
  rw [Nat.mul_comm j (adviceWidth r),Nat.mul_add_mod,Nat.mod_eq_of_lt hw,
    Nat.mul_add_div (Nat.zero_lt_of_lt hw),Nat.div_eq_of_lt hw,Nat.add_zero]

def constN : Nat→GProgram
  | 0=>.zero
  | k+1=>.add (constN k) .one

theorem constN_run (m : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (k : Nat) :
    run m H n X (constN k)=.num k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [constN,run,ih,getN,Nat.succ_eq_add_one]

def rProg : GProgram :=
  .select (.length 0) (.not (.bit (.var 0) 0)) .nilN (.consS .input .nilS)
def timeProg : GProgram := .add .one (.mul (constN 24) rProg)
def widthProg : GProgram := .add timeProg .one
def dataProg : GProgram :=
  .comp (.bit (.add (.add (.var 1) .one) (.var 0)) 0)
    (.consN rProg .nilN) (.consS .input .nilS) rProg

def adviceAddress (j : Nat) : GProgram :=
  .add (.add (.mul (constN 2) rProg) .one) (.mul (constN j) widthProg)
def adviceProg (j : Nat) : GProgram :=
  .select (.var 1) (.bit (.add (.var 1) (.var 0)) 0)
    (.consN (adviceAddress j) (.consN timeProg .nilN)) (.consS .input .nilS)

theorem rProg_run (m : Nat) (H : Nat→Nat) (n r k : Nat) (a : Nat→Nat) (X : Bits) :
    run m H n (pack r k a X) rProg=.num r := by
  simp only [rProg,run,getS,getNS,getSS,numEnv,strEnv,trim_of_canon _ (pack_canon _ _ _ _)]
  congr 1
  apply (select_min_or_default _ _ _ _ r).mpr
  left
  refine ⟨?_,?_,?_⟩
  · change r≤(pack r k a X).length
    rw [pack_length]
    unfold packSize start
    omega
  · exact header_end _ _ _ _
  · intro j hj h
    exact h (header_bit _ _ _ _ _ hj)

theorem timeProg_run (m : Nat) (H : Nat→Nat) (n r k : Nat) (a : Nat→Nat) (X : Bits) :
    run m H n (pack r k a X) timeProg=.num (T r) := by
  simp [timeProg,run,constN_run,rProg_run,getN,T]

theorem dataProg_run (m : Nat) (H : Nat→Nat) (n r k : Nat) (a : Nat→Nat) (X : Bits)
    (hX : X.length=r) :
    run m H n (pack r k a X) dataProg=.str (trim X) := by
  simp only [dataProg,run,rProg_run,getN,getNS,getSS,getS,numEnv,strEnv,
    trim_of_canon _ (pack_canon _ _ _ _)]
  congr 1
  apply canon_ext (trim_canon _) (trim_canon _)
  intro i
  rw [trim_bit,trim_bit]
  by_cases hi:i<r
  · exact (comp_bit _ _ _ _ _ hi).trans (data_bit _ _ _ _ _ hi)
  · have hc : ¬rawBit i (comp (.bit (.add (.add (.var 1) .one) (.var 0)) 0)
        (fun j=>[r].getD j 0) (fun j=>[pack r k a X].getD j []) r) :=
      fun h=>hi (by have hh:=rawBit_lt h;simpa [comp_length] using hh)
    have hx : ¬rawBit i X := fun h=>hi (hX ▸ rawBit_lt h)
    exact ⟨fun h=>(hc h).elim,fun h=>(hx h).elim⟩

theorem adviceProg_run (m : Nat) (H : Nat→Nat) (n r k j : Nat) (a : Nat→Nat) (X : Bits)
    (hj : j<k) (ha : a j≤T r) :
    run m H n (pack r k a X) (adviceProg j)=.num (a j) := by
  simp only [adviceProg,adviceAddress,widthProg,run,constN_run,rProg_run,timeProg_run,
    getN,getNS,getSS,getS,numEnv,strEnv,trim_of_canon _ (pack_canon _ _ _ _)]
  congr 1
  apply (select_min_or_default _ _ _ _ (a j)).mpr
  left
  refine ⟨ha,?_,?_⟩
  · change rawBit (start r+j*adviceWidth r+a j) (pack r k a X)
    exact (advice_bit _ _ _ _ _ _ hj ha).mpr rfl
  · intro i hi h
    change rawBit (start r+j*adviceWidth r+i) (pack r k a X) at h
    have he := (advice_bit _ _ _ _ _ _ hj (by omega)).mp h
    omega

#print axioms pack_canon
#print axioms header_bit
#print axioms header_end
#print axioms data_bit
#print axioms advice_bit
#print axioms rProg_run
#print axioms timeProg_run
#print axioms dataProg_run
#print axioms adviceProg_run
end
end ATG.GuardedAdviceEncoding
