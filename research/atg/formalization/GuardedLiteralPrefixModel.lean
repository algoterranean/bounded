import GuardedPureGuard
import PaperILiveProof
import PaperIIINativeScanFormula

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.CanonicalStrings ATG.CoordinateResourcePrograms ATG.GuardedGateCompiler
open PaperI.Native PaperI.NativeFormula PaperI.DynamicProof PaperI.RankFormula PaperI.TransitionProof
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace ATGPaperIIINativeScanFormula
noncomputable section

def wordMatrix (E : Bits) (j : Nat) : Formula :=
  (PaperI.NativeFormula.and (eq (len j) (numeral E.length))
    (all (numeral E.length) fun i=>imp (lt i (numeral E.length))
      (iff (bit i j) (fixedOne (trueIndices E) i)))) 0

theorem wordMatrix_standard (E : Bits) (j : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (wordMatrix E j) ↔ s j=E := by
  simp only [wordMatrix,PaperI.NativeFormula.and,eq,len,numeral,all,imp,lt,iff,bit,Eval,evalTerm,
    eval_natTerm_expanded,listModel,push,Nat.lt_iff_le_and_ne]
  constructor
  · rintro ⟨hlen,hb⟩
    apply bits_eq_of_getD hlen
    intro i hi
    have hie : i<E.length := by omega
    have hstep := hb i hie.le ⟨hie.le,by omega⟩
    have he := fixedOne_eval (trueIndices E) (fun d=>.var (d-1)) 1 (push i n) s
    change (Eval listModel (push i n) s (fixedOne (trueIndices E) (fun d=>.var (d-1)) 1) ↔ i∈trueIndices E) at he
    change ((s j).getD i false=true → Eval listModel (push i n) s (fixedOne (trueIndices E) (fun d=>.var (d-1)) 1)) ∧ (Eval listModel (push i n) s (fixedOne (trueIndices E) (fun d=>.var (d-1)) 1) → (s j).getD i false=true) at hstep
    rw [he] at hstep
    have hm : i∈trueIndices E ↔ E.getD i false=true := by simp [trueIndices,hie]
    rw [hm] at hstep
    cases h₁ : (s j).getD i false <;> cases h₂ : E.getD i false <;> simp_all
  · intro h
    refine ⟨by rw [h],?_⟩
    intro i hi1 hi2
    have hlt : i<E.length := Nat.lt_of_le_of_ne hi2.1 hi2.2
    have he := fixedOne_eval (trueIndices E) (fun d=>.var (d-1)) 1 (push i n) s
    change (Eval listModel (push i n) s (fixedOne (trueIndices E) (fun d=>.var (d-1)) 1) ↔ i∈trueIndices E) at he
    change ((s j).getD i false=true → Eval listModel (push i n) s (fixedOne (trueIndices E) (fun d=>.var (d-1)) 1)) ∧ (Eval listModel (push i n) s (fixedOne (trueIndices E) (fun d=>.var (d-1)) 1) → (s j).getD i false=true)
    rw [he,h]
    simp [trueIndices,hlt]

/-- n slots: T, host size, bitlen T, bitlen host, raw F length.
s slots before the witness: F,E. A new output string is pushed before F,E.
The exact original valid-native-trace checker is substituted, not redefined. -/
def fixedPrefixCheck (C : Code) : Formula :=
  subBound (fun j=>if j=0 then numeral C.q 0 else if j=1 then numeral (width C.q) 0 else
    if j=2 then .var 4 else .var 0)
    (fun j=>if j=0 then 2 else if j=1 then 0 else 1) (validNativeTraceFormula .search)

theorem fixedPrefixCheck_standard {E : Bits} {C : Code} (hp : parseMarked .search E=some C)
    (n : NEnv listModel) (s : SEnv listModel) (raw : Bits)
    (hE : s 2=E) (hF : s 1=mark raw) (hn : n 4=raw.length) :
    Eval listModel n s (fixedPrefixCheck C) ↔ checkPackedTrace .search E (mark raw) (n 0) (s 0)=true := by
  unfold fixedPrefixCheck
  rw [eval_subBound]
  have hN : subNEnv listModel n s (fun j=>if j=0 then numeral C.q 0 else if j=1 then numeral (width C.q) 0 else if j=2 then .var 4 else .var 0)=
      dynamicEnv C.q (width C.q) raw.length (n 0) := by
    funext j
    by_cases h₀:j=0
    · simp [h₀,subNEnv,dynamicEnv,numeral,eval_natTerm]
    · by_cases h₁:j=1
      · simp [h₀,h₁,subNEnv,dynamicEnv,numeral,eval_natTerm]
      · by_cases h₂:j=2 <;> simp [h₀,h₁,h₂,subNEnv,dynamicEnv,evalTerm,hn]
  have hS : subSEnv listModel s (fun j=>if j=0 then 2 else if j=1 then 0 else 1)=
      traceStrings E (s 0) (mark raw) := by
    funext j
    by_cases h₀:j=0 <;> by_cases h₁:j=1 <;> simp [subSEnv,traceStrings,hE,hF,h₀,h₁]
  rw [hN,hS]
  exact PaperI.LiveProof.valid_native_formula_exact hp

def fixedPrefixAnte (a d : Nat) (E : Bits) : Formula :=
  .and (pureGuard cnExp a d) (.and (wordMatrix E 1)
    ((PaperI.NativeFormula.and (eq (len 0) (succ (free 4))) (bit (free 4) 0)) 0))

def fixedPrefixGrant (a d : Nat) (E : Bits) (C : Code) : FullFormula :=
  .implies (.bounded (fixedPrefixAnte a d E)) (.someS (.bounded (fixedPrefixCheck C)))

theorem ante_standard (a d : Nat) (E : Bits) (n : NEnv listModel) (s : SEnv listModel)
    (h : Eval listModel n s (fixedPrefixAnte a d E)) :
    Guard a d (n 0) (n 1) ∧ s 1=E ∧ ∃ raw : Bits,s 0=mark raw ∧ raw.length=n 4 := by
  change Eval listModel n s (pureGuard cnExp a d) ∧ Eval listModel n s (wordMatrix E 1) ∧
    (s 0).length=(show Nat from n 4)+1 ∧ (s 0).getD (n 4) false=true at h
  refine ⟨((pureGuard_standard_exact _ _ _ _).1 h.1).2.1,(wordMatrix_standard _ _ _ _).1 h.2.1,?_⟩
  have hlen : (s 0).length=(show Nat from n 4)+1 := h.2.2.1
  let raw := (s 0).take (n 4)
  have hsize : raw.length=n 4 := by simp [raw,h.2.2.1]
  refine ⟨raw,?_,hsize⟩
  apply bits_eq_of_getD (by simp [mark,hsize,h.2.2.1])
  intro i hi
  by_cases hh : i<n 4
  · unfold mark
    rw [append_getD_left _ _ _ (by rw [hsize]; exact hh)]
    exact (getD_take _ _ hh).symm
  · have he : i=n 4 := by
      have hi' : i < (show Nat from n 4)+1 := hlen ▸ hi
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp hi') (Nat.le_of_not_gt hh)
    subst i
    rw [h.2.2.2]
    unfold mark
    have hw := append_getD_right raw [true] false 0
    simp only [Nat.add_zero,List.getD_cons_zero] at hw
    simpa [hsize] using hw.symm

variable (G : GuardedSeed)
def CapAdequate (a d : Nat) : Prop :=
  ∀ r x : GProgram,∀ᶠ i in (U : Filter Nat),Guard a d (nr G r i) (nr G x i) →
    nr G r i≤G.cap (G.host i)

theorem actual_fixedPrefixGrant (a d : Nat) (hcap : CapAdequate G a d)
    (E : Bits) (C : Code) (hE : parseMarked .search E=some C)
    (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Holds (hull G) n s (fixedPrefixGrant a d E C) := by
  intro ha
  let nr' : NR := fun j=>nr G (nName G (n j))
  let sr' : SR := fun j=>sr G (sName G (s j))
  have hn : Nrep nr'=(emb G).nImage n := by funext j; exact nName_den G (n j)
  have hs : Srep sr'=(emb G).sImage s := by funext j; exact sName_den G (s j)
  have ha' := (actual_absolute G _ _ _).mp ha
  rw [←hn,←hs,bounded_los] at ha'
  let w := GProgram.nativePrefix E (nName G (n 0)) (sName G (s 0))
  let z := namedStr G w (fun h=>⟨nName_allowed G (n 0) h,sName_allowed G (s 0) h⟩)
  refine ⟨z,?_⟩
  apply (actual_absolute G _ _ _).mpr
  have hs' : Srep (push (sr G w) sr')=(emb G).sImage (push z s) := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact sName_den G (s j)
  rw [←hn,←hs',bounded_los]
  apply (ha'.and (hcap (nName G (n 0)) (nName G (n 1)))).mono
  intro i hi
  obtain ⟨hg,hcode,raw,hF,hraw⟩ := ante_standard _ _ _ _ _ hi.1
  have hc : nr G (nName G (n 0)) i≤G.cap (G.host i) := hi.2 hg
  have hzero : strAt (push (sr G w) sr') i 0=sr G w i := rfl
  have hone : strAt (push (sr G w) sr') i 1=mark raw := hF
  have htwo : strAt (push (sr G w) sr') i 2=E := hcode
  apply (fixedPrefixCheck_standard hE _ _ raw htwo hone hraw.symm).2
  change checkPackedTrace .search E (mark raw) (nr G (nName G (n 0)) i) (sr G w i)=true
  have hF' : sr G (sName G (s 0)) i=mark raw := hF
  have he := guardedWord_correct hc hE (show unmark (sr G (sName G (s 0)) i)=some raw by rw [hF'];exact unmark_mark _)
  change checkPackedTrace .search E (mark raw) (nr G (nName G (n 0)) i) (guardedWord E (G.cap (G.host i)) (nr G (nName G (n 0)) i) (sr G (sName G (s 0)) i))=true
  nth_rw 1 [←hF']
  exact he

#print axioms fixedPrefixCheck_standard
#print axioms actual_fixedPrefixGrant
end
end ATG.GuardedResourcePrograms
