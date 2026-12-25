import PaperI
import BooleanTensorSpan
import PolynomialApproxComposition
import BooleanFieldApprox

/-! Actual finite native prefix locality at a supplied ordinary horizon,
and exact truth-table interpolation with degree charged by the number of
read input bits. This is a missing finite piece for the proper resource
stages, not an internal nonstandard construction or strict-stage theorem. -/
namespace ATG.GuardedPrefixTruthTable
open PaperI PaperI.Native
open BigOperators MvPolynomial ATG.BooleanTensorLower ATG.PolynomialApproxComposition
noncomputable section

theorem inputSymbol_agree (F G : Bits) (head cap : Nat) (hl : F.length=G.length)
    (hh : head ≤ cap) (hb : ∀ j, j<cap→F.getD j false=G.getD j false) :
    inputSymbol F head=inputSymbol G head := by
  unfold inputSymbol
  rw [←hl]
  by_cases hz : head=0
  · simp [hz]
  · simp only [hz,if_false]
    by_cases he : head≤F.length
    · simp only [he,if_true]
      rw [hb _ (by omega)]
    · simp [he]

theorem same_step (k : Kind) (M : Option Code) (F G : Bits)
    (c : Config) (cap : Nat) (hl : F.length=G.length)
    (hh : c.inputHead ≤ cap) (hb : ∀ j,j<cap→F.getD j false=G.getD j false) :
    step k M F c=step k M G c := by
  cases M with
  | none => rfl
  | some C =>
    have hi := inputSymbol_agree F G c.inputHead cap hl hh hb
    have hr : actualRule k C F c=actualRule k C G c := by simp [actualRule,hi]
    by_cases h : c.state<C.q
    · simp only [step,h,if_true,hr,applyRow,hl]
    · simp [step,h]

theorem step_input_elapsed {k : Kind} {E F : Bits} {M : Option Code}
    {T i : Nat} {c : Config} (hp : parseMarked k E=M)
    (hv : PaperI.Native.Inv k M F T i c) (hh : c.inputHead ≤ i) :
    (step k M F c).inputHead ≤ i+1 := by
  cases M with
  | none => exact hh.trans (by omega)
  | some C =>
    by_cases hs : c.state<C.q
    · have hr := actualRule_legal (F:=F) hp hs (inv_scanned hv)
      have ha := valid_getD hr.2.2 (tapes k) 1 (by decide)
      have hm := (moveHead_unit (h:=c.inputHead) ha).1
      simp only [step,hs,if_true,applyRow,moveInput]
      exact (Nat.min_le_right _ _).trans (hm.trans (by omega))
    · simpa [step,hs] using hh.trans (show i ≤ i+1 by omega)

theorem chain_depends_prefix {k : Kind} {E F G : Bits} {M : Option Code}
    {T cap : Nat} (hp : parseMarked k E=M) (hl : F.length=G.length)
    (hb : ∀ j,j<cap→F.getD j false=G.getD j false) :
    ∀ t i c, i+t ≤ cap→PaperI.Native.Inv k M F T i c → c.inputHead ≤ i → 
      makeChain (step k M F) c t=makeChain (step k M G) c t := by
  intro t
  induction t with
  | zero => intro i c _ _ _; rfl
  | succ t ih =>
    intro i c ht hv hh
    have hstep := same_step k M F G c cap hl (hh.trans (by omega)) hb
    simp only [makeChain,←hstep]
    rw [ih (i+1) (step k M F c) (by omega) (inv_step hp hv) (step_input_elapsed hp hv hh)]

theorem initial_chain_depends {k : Kind} {E F G : Bits}
    {M : Option Code} {T : Nat} (hp : parseMarked k E=M) (hl : F.length=G.length)
    (hb : ∀ j,j<T→F.getD j false=G.getD j false) :
    makeChain (step k M F) (initial k M T) T =
      makeChain (step k M G) (initial k M T) T := by
  exact chain_depends_prefix hp hl hb T 0 _ (by omega) (initial_inv k M F T) (by simp [initial])

/-- Rebuild a raw input of the same physical length, replacing only the
unread suffix by zero. The input sentinel position is preserved. -/
def paddedInput (n T : Nat) (x : Fin (min T n)→Bool) : Bits :=
  List.ofFn (fun i : Fin n=>if h:i.val<min T n then x ⟨i.val,h⟩ else false)

theorem paddedInput_length (n T : Nat) (x : Fin (min T n)→Bool) :
    (paddedInput n T x).length=n := by simp [paddedInput]

def firstBits (F : Bits) (T : Nat) : Fin (min T F.length)→Bool :=
  fun i=>F.getD i.val false

theorem firstBits_agree (F : Bits) (T j : Nat) (hj : j<T) :
    F.getD j false=(paddedInput F.length T (firstBits F T)).getD j false := by
  by_cases h : j<F.length
  · have hm : j<min T F.length := lt_min hj h
    simp [paddedInput,firstBits,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,hm,h,hj]
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : F.length≤j),
      paddedInput_length,show ¬ j<F.length from h]

/-- Actual full rank and chronological wire history for a legal table,
represented as the existing physical packed word. -/
def actualWord (k : Kind) (C : Code) (F : Bits) (T : Nat) : Bits :=
  packTrace k C.q F.length T (rankRows C.q)
    ((makeChain (step k (some C) F) (initial k (some C) T) T).map
      (encodeWire k C.q F.length T))

theorem actualWord_checks {k : Kind} {E F : Bits} {C : Code} (T : Nat)
    (hp : parseMarked k E=some C) :
    checkPackedTrace k E (mark F) T (actualWord k C F T)=true := by
  unfold actualWord
  apply checked_packed_roundtrip_valid hp
  exact (checkRows_exact _ _ _ _ _).mpr
    ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩

theorem actualWord_depends {k : Kind} {E F G : Bits} {C : Code} (T : Nat)
    (hp : parseMarked k E=some C) (hl : F.length=G.length)
    (hb : ∀ j,j<T→F.getD j false=G.getD j false) :
    actualWord k C F T=actualWord k C G T := by
  unfold actualWord
  rw [initial_chain_depends hp hl hb,hl]

/-- The truth-table output is a genuine bit of the actual packed word;
    each gate's fan-in is min(horizon,raw input length). -/
def traceBit (k : Kind) (C : Code) (n T w : Nat)
    (x : Fin (min T n)→Bool) : Bool :=
  (actualWord k C (paddedInput n T x) T).getD w false

theorem traceBit_correct {k : Kind} {E F : Bits} {C : Code} (T w : Nat)
    (hp : parseMarked k E=some C) :
    traceBit k C F.length T w (firstBits F T)=
      (actualWord k C F T).getD w false := by
  unfold traceBit
  exact congrArg (fun B : Bits=>B.getD w false)
    (actualWord_depends (F:=F) (G:=paddedInput F.length T (firstBits F T)) T hp
      (paddedInput_length _ _ _).symm (firstBits_agree F T)).symm

section Polynomial
variable {p : Nat} [Fact p.Prime]
variable {I : Type*} [Fintype I] [DecidableEq I]

def cubeMask (a : I→Bool) : MvPolynomial I (ZMod p) :=
  ∏ i : I, if a i then X i else 1-X i

theorem cubeMask_degree (a : I→Bool) : (cubeMask (p:=p) a).totalDegree≤Fintype.card I := by
  unfold cubeMask
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ _i : I,(1:Nat) := Finset.sum_le_sum (fun i _=>by
      split
      · simp
      · exact (ATG.BooleanFieldApprox.sub_degree p (X i)).trans (by simp))
    _ = _ := by simp

theorem cubeMask_eval (a x : I→Bool) :
    evalBool (cubeMask (p:=p) a) x=if a=x then 1 else 0 := by
  classical
  unfold cubeMask evalBool
  rw [map_prod]
  by_cases h : a=x
  · subst a
    simp only [if_true]
    apply Finset.prod_eq_one
    intro i _
    cases hi:x i <;> simp [hi,bitVec]
  · simp only [h,if_false]
    obtain ⟨i,hi⟩ : ∃ i,a i≠x i := by
      by_contra! he
      exact h (funext he)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases ha:a i <;> cases hx:x i <;> simp_all [bitVec]

def truthPolynomial (f : (I→Bool)→Bool) : MvPolynomial I (ZMod p) :=
  ∑ a ∈ Finset.univ.filter (fun a=>f a=true),cubeMask a

theorem truthPolynomial_degree (f : (I→Bool)→Bool) :
    (truthPolynomial (p:=p) f).totalDegree≤Fintype.card I := by
  unfold truthPolynomial
  exact totalDegree_finsetSum_le (fun a _=>cubeMask_degree a)

theorem truthPolynomial_eval (f : (I→Bool)→Bool) (x : I→Bool) :
    evalBool (truthPolynomial (p:=p) f) x=if f x then 1 else 0 := by
  classical
  unfold truthPolynomial evalBool
  rw [map_sum]
  by_cases h : f x=true
  · simp only [h,if_true]
    have hx : x∈Finset.univ.filter (fun a=>f a=true) := by simp [h]
    rw [Finset.sum_eq_single_of_mem x hx]
    · change evalBool (cubeMask x) x=_
      simp [cubeMask_eval]
    · intro a ha hn
      change evalBool (cubeMask a) x=0
      simp [cubeMask_eval,hn]
  · simp only [h,if_false]
    apply Finset.sum_eq_zero
    intro a ha
    have hn : a≠x := by
      intro he; subst a
      exact h (Finset.mem_filter.mp ha).2
    change evalBool (cubeMask a) x=0
    simp [cubeMask_eval,hn]

/-- Actual legal machine's packed native prefix bit has an exact Fp
polynomial of degree at most the number of potentially read input bits,
not the host input length. No polynomial-size coefficient claim. -/
theorem traceBit_polynomial {k : Kind} {E F : Bits} {C : Code} (T w : Nat)
    (hp : parseMarked k E=some C) :
    ∃ P : MvPolynomial (Fin (min T F.length)) (ZMod p),
      P.totalDegree≤min T F.length ∧
      evalBool P (firstBits F T)=if (actualWord k C F T).getD w false then 1 else 0 := by
  refine ⟨truthPolynomial (p:=p) (traceBit k C F.length T w),?_,?_⟩
  · simpa using truthPolynomial_degree (p:=p) (traceBit k C F.length T w)
  · rw [truthPolynomial_eval,traceBit_correct T w hp]
end Polynomial

#print axioms inputSymbol_agree
#print axioms same_step
#print axioms step_input_elapsed
#print axioms chain_depends_prefix
#print axioms initial_chain_depends
#print axioms paddedInput_length
#print axioms firstBits_agree
#print axioms actualWord_checks
#print axioms actualWord_depends
#print axioms traceBit_correct
#print axioms cubeMask_degree
#print axioms cubeMask_eval
#print axioms truthPolynomial_degree
#print axioms truthPolynomial_eval
#print axioms traceBit_polynomial
end
end ATG.GuardedPrefixTruthTable
