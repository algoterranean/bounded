import PaperIVUnaryPreparedPair1090
import PaperIVPrimeQuery1081
namespace ATG.PaperIVUnaryParams1091
open ATG.PaperIVUnaryPrime1090 ATG.PaperIVUnaryPair1090 ATG.PaperIVUnaryPreparedPair1090
open ATG.PaperIVUnaryFieldSearch1090 ATG.PaperIVUnaryParamChoice1090 ATG.PaperIVPrimeConstruct1081

abbrev UParams := List Unit × UPair

def interpretParams (p : List Unit) (z : UParams) : ZMod p.length × Pair p.length :=
  (z.1.length,interpret p z.2)

/-- Actual selection of a nonsquare, followed by the actual unary
two-primary exponent and pair search. No large field arithmetic,
primality oracle or unbounded factoring is used in these stages. -/
def uChooseParams (p : List Unit) : FindRun UParams :=
  let b := uChooseBase p
  match b.result with
  | none => ⟨none,b.ticks+1⟩
  | some y =>
    let e := preparedExponent p
    let z := uChoosePair p y e.value
    ⟨z.result.map (fun x => (y,x)),b.ticks+e.ticks+z.ticks+4*(p.length+1)+1⟩

def baseBudget (B : Nat) := B*(baseTestCost B+1)+1+5*(B+1)^3
def exponentBudget (B : Nat) := (B^2+1)*(8*(B^2+1)+1)+4*(B+1)^2+1
def pairBudget (B : Nat) := B*B*(orderCost B (B^2)+1)+1+14*(B+1)^3
def paramBudget (B : Nat) := baseBudget B+exponentBudget B+pairBudget B+4*(B+1)+1

theorem uChooseBase_mem (p b : List Unit) (hp : 0<p.length)
    (h : (uChooseBase p).result=some b) : b∈uRange p := by
  obtain ⟨he,_⟩ := scanFind_exact (nonsquareRun p) (uRange p) (baseTestCost p.length)
    (fun b hb=>(nonsquareRun_exact p b hp (uRange_mem p b hb)).2)
  change (scanFind (nonsquareRun p) (uRange p)).result=some b at h
  rw [he] at h
  exact List.mem_of_find?_eq_some h

theorem uChooseParams_exact (p : List Unit) (hp : p.length.Prime) (hp2 : p.length≠2) :
    (uChooseParams p).result.map (interpretParams p)=chooseParams p.length ∧
    (uChooseParams p).ticks≤paramBudget p.length := by
  obtain ⟨hB,hBt⟩ := uChooseBase_exact p hp.pos
  cases h : (uChooseBase p).result with
  | none =>
    have hnone : chooseBase p.length=none := by rw [←hB,h]; rfl
    refine ⟨?_,?_⟩
    · simp [uChooseParams,h,chooseParams,hnone]
    · unfold uChooseParams paramBudget baseBudget
      simp only [h]
      omega
  | some b =>
    have hb : b.length<p.length := uRange_mem p b (uChooseBase_mem p b hp.pos h)
    have hbase : chooseBase p.length=some (b.length:ZMod p.length) := by rw [←hB,h]; rfl
    obtain ⟨hP,hPt⟩ := prepared_pair p b hp hp2 hb
    have hEt := (exponent_prepared_exact p hp.one_lt).2.2
    refine ⟨?_,?_⟩
    · unfold uChooseParams chooseParams
      simp only [h,hbase,Option.bind_some,Option.map_map]
      have he : (interpretParams p ∘ fun z => (b,z)) =
          (fun z => ((b.length:ZMod p.length),z)) ∘ interpret p := rfl
      rw [he,←Option.map_map,hP]
      change Option.map (fun x => ((b.length:ZMod p.length),x)) (choosePair (b.length:ZMod p.length)) = (choosePair (b.length:ZMod p.length)).bind (fun x => some ((b.length:ZMod p.length),x))
      cases choosePair (b.length:ZMod p.length) <;> rfl
    · unfold uChooseParams paramBudget baseBudget exponentBudget pairBudget
      simp only [h]
      omega

theorem uChooseParams_success (p : List Unit) (hp : p.length.Prime) (hp2 : p.length≠2) :
    ∃ z, (uChooseParams p).result=some z ∧ chooseParams p.length=some (interpretParams p z) := by
  obtain ⟨he,_⟩ := uChooseParams_exact p hp hp2
  obtain ⟨b,x,h,_,_⟩ := chooseParams_correct p.length hp hp2
  cases hz : (uChooseParams p).result with
  | none => rw [hz,h] at he; simp at he
  | some z =>
    exact ⟨z,rfl,by rw [hz] at he; exact he.symm⟩
#print axioms uChooseBase_mem
#print axioms uChooseParams_exact
#print axioms uChooseParams_success
end ATG.PaperIVUnaryParams1091
