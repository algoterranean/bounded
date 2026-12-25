import PaperIVCoordinateResources1087
import PaperIVSeries1082WordOps

/-! Executable synchronous tape passes, with explicit transition counts.
Each add tick reads one bit from each input, updates the one-bit finite
control carry, writes one output bit and advances the three tape heads.
A final tick halts. No natural arithmetic on decoded register values is
used in the transition functions. The cost counter is instrumentation,
not an input or oracle. -/
namespace ATG.PaperIVCoordinate1088
open ATG.BinaryPVCut ATG.PaperIVSeries1082.Word ATG.PaperIVCoordinate1087
set_option linter.unusedSectionVars false

structure AddRun where
  bits : List Bool
  carry : Bool
  ticks : Nat

def addPass : List Bool → List Bool → Bool → AddRun
  | a::as,b::bs,c =>
    let z := addPass as bs (maj a b c)
    ⟨xor3 a b c::z.bits,z.carry,z.ticks+1⟩
  | _,_,c => ⟨[],c,1⟩

theorem addPass_exact (x y : List Bool) (c : Bool) (h : x.length=y.length) :
    (addPass x y c).bits.length=x.length ∧
    (addPass x y c).ticks=x.length+1 ∧
    decodeBits x+decodeBits y+c.toNat =
      decodeBits (addPass x y c).bits+2^x.length*(addPass x y c).carry.toNat := by
  induction x generalizing y c with
  | nil =>
    cases y with
    | nil => simp [addPass,decodeBits]
    | cons => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hh : xs.length=ys.length := by simpa using h
      obtain ⟨hl,ht,he⟩ := ih ys (maj a b c) hh
      refine ⟨by simp [addPass,hl],by simp [addPass,ht],?_⟩
      simp only [addPass,decodeBits,List.length_cons,pow_succ]
      have hfa := fullAdder a b c
      cases hz : (addPass xs ys (maj a b c)).carry <;> simp [hz] at he ⊢ <;> omega

theorem addPass_no_overflow (x y : List Bool) (h : x.length=y.length)
    (hval : decodeBits x+decodeBits y<2^x.length) :
    (addPass x y false).carry=false ∧
    decodeBits (addPass x y false).bits=decodeBits x+decodeBits y := by
  obtain ⟨_,_,he⟩ := addPass_exact x y false h
  cases hc : (addPass x y false).carry
  · simp [hc] at he ⊢
    exact he.symm
  · simp [hc] at he
    omega

structure CompareRun where
  less : Bool
  ticks : Nat

/-- Less-than scan consumes little-endian bits, retaining the last
different bit's order in one bit of finite control. -/
def comparePass : List Bool → List Bool → Bool → CompareRun
  | a::as,b::bs,c =>
    let z := comparePass as bs (if a=b then c else (!a && b))
    ⟨z.less,z.ticks+1⟩
  | _,_,c => ⟨c,1⟩

theorem comparePass_exact (x y : List Bool) (c : Bool) (h : x.length=y.length) :
    (comparePass x y c).ticks=x.length+1 ∧
    ((comparePass x y c).less=true ↔
      decodeBits x<decodeBits y ∨ (decodeBits x=decodeBits y ∧ c=true)) := by
  induction x generalizing y c with
  | nil =>
    cases y with
    | nil => simp [comparePass,decodeBits]
    | cons => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hh : xs.length=ys.length := by simpa using h
      obtain ⟨ht,he⟩ := ih ys (if a=b then c else (!a && b)) hh
      refine ⟨by simp [comparePass,ht],?_⟩
      simp only [comparePass,decodeBits]
      rw [he]
      cases a <;> cases b <;> cases c <;> simp <;> omega

/-- Exact equality check is the conjunction of two opposite comparisons;
one forward pass per comparison. -/
def equalPass (x y : List Bool) : Bool × Nat :=
  let a := comparePass x y false
  let b := comparePass y x false
  (!a.less && !b.less,a.ticks+b.ticks)

theorem equalPass_exact (x y : List Bool) (h : x.length=y.length) :
    (equalPass x y).2=2*(x.length+1) ∧
      ((equalPass x y).1=true ↔ decodeBits x=decodeBits y) := by
  obtain ⟨ha,hale⟩ := comparePass_exact x y false h
  obtain ⟨hb,hble⟩ := comparePass_exact y x false h.symm
  constructor
  · simp [equalPass,ha,hb,h]
    omega
  · simp only [equalPass,Bool.and_eq_true,Bool.not_eq_true']
    have he1 : (comparePass x y false).less=false ↔ ¬decodeBits x<decodeBits y := by
      rw [Bool.eq_false_iff]
      exact not_congr (by simpa using hale)
    have he2 : (comparePass y x false).less=false ↔ ¬decodeBits y<decodeBits x := by
      rw [Bool.eq_false_iff]
      exact not_congr (by simpa using hble)
    rw [he1,he2]
    omega

#print axioms addPass_exact
#print axioms addPass_no_overflow
#print axioms comparePass_exact
#print axioms equalPass_exact
end ATG.PaperIVCoordinate1088
