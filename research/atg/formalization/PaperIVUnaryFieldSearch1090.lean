import PaperIVUnaryFieldTests1090
namespace ATG.PaperIVUnaryFieldSearch1090
open ATG.PaperIVUnaryPrime1090 ATG.PaperIVUnaryModArith1090 ATG.PaperIVUnaryPair1090
open ATG.PaperIVUnaryFieldTests1090 ATG.PaperIVTwoPart1090 ATG.PaperIVPrimeConstruct1081

def uRange : List Unit → List (List Unit)
  | [] => []
  | _::ps => uRange ps++[ps]

theorem uRange_lengths (p : List Unit) : (uRange p).map List.length=List.range p.length := by
  induction p with
  | nil => rfl
  | cons a ps ih => simp [uRange,ih,List.range_succ]

theorem uRange_mem (p x : List Unit) (hx : x∈uRange p) : x.length<p.length := by
  have h : x.length∈(uRange p).map List.length := List.mem_map.2 ⟨x,hx,rfl⟩
  rw [uRange_lengths] at h
  exact List.mem_range.1 h

theorem uRange_size (p : List Unit) : (uRange p).length=p.length := by
  have h := congrArg List.length (uRange_lengths p)
  simpa using h

structure FindRun (α : Type) where
  result : Option α
  ticks : Nat

def scanFind {α : Type} (check : α→TrialRun) : List α→FindRun α
  | [] => ⟨none,1⟩
  | a::as =>
    let z := check a
    if z.ok then ⟨some a,z.ticks+1⟩ else
      let s := scanFind check as
      ⟨s.result,z.ticks+s.ticks+1⟩

theorem scanFind_exact {α : Type} (check : α→TrialRun) (l : List α) (B : Nat)
    (h : ∀ a∈l,(check a).ticks≤B) :
    (scanFind check l).result=l.find? (fun a => (check a).ok) ∧
      (scanFind check l).ticks≤l.length*(B+1)+1 := by
  induction l with
  | nil => simp [scanFind]
  | cons a l ih =>
    obtain ⟨he,ht⟩ := ih (fun z hz=>h z (by simp [hz]))
    have ha := h a (by simp)
    cases hk:(check a).ok
    · refine ⟨?_,?_⟩
      · simp [scanFind,List.find?,hk,he]
      · rw [scanFind,hk]
        change (check a).ticks+(scanFind check l).ticks+1≤(l.length+1)*(B+1)+1
        rw [Nat.add_mul,one_mul]
        omega
    · refine ⟨?_,?_⟩
      · simp [scanFind,List.find?,hk]
      · rw [scanFind,hk]
        change (check a).ticks+1≤(l.length+1)*(B+1)+1
        rw [Nat.add_mul,one_mul]
        omega

/-- Every square-test uses the actual unary multiply/remainder scan.
The equality compares two bounded unary residue buffers. -/
def squareHit (p b x : List Unit) : TrialRun :=
  let z := mulMod p x x
  ⟨decide (z.value=b),z.ticks+4*(p.length+1)⟩

theorem squareHit_exact (p b x : List Unit) (hp : 0<p.length)
    (hb : b.length<p.length) (hx : x.length<p.length) :
    ((squareHit p b x).ok=true ↔ (x.length:ZMod p.length)*(x.length:ZMod p.length)=b.length) ∧
      (squareHit p b x).ticks≤mulCost p.length+4*(p.length+1) := by
  obtain ⟨hm,ht⟩ := mulMod_exact p x x hp hx hx
  have hbound : (mulMod p x x).value.length<p.length := by rw [hm]; exact Nat.mod_lt _ hp
  refine ⟨?_,?_⟩
  · unfold squareHit
    dsimp
    rw [decide_eq_true_eq,←residue_inj p _ b hp hbound hb,mulMod_zmod p x x hp hx hx]
  · unfold squareHit; dsimp; omega

def nonsquareRun (p b : List Unit) : TrialRun :=
  let z := scanFind (squareHit p b) (uRange p)
  ⟨z.result.isNone,z.ticks+4*(p.length+1)^2+1⟩

def baseTestCost (p : Nat) := p*(mulCost p+4*(p+1)+1)+2+4*(p+1)^2

theorem nonsquareRun_exact (p b : List Unit) (hp : 0<p.length) (hb : b.length<p.length) :
    (nonsquareRun p b).ok=nonsquareTest p.length (b.length:ZMod p.length) ∧
      (nonsquareRun p b).ticks≤baseTestCost p.length := by
  letI : NeZero p.length := ⟨by omega⟩
  obtain ⟨he,ht⟩ := scanFind_exact (squareHit p b) (uRange p) (mulCost p.length+4*(p.length+1))
    (fun x hx=>(squareHit_exact p b x hp hb (uRange_mem p x hx)).2)
  have hmap : (uRange p).map (fun x : List Unit => (x.length:ZMod p.length))=residues p.length := by
    unfold residues
    rw [←uRange_lengths p,List.map_map]
    rfl
  refine ⟨?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [nonsquareTest_exact]
    change (scanFind (squareHit p b) (uRange p)).result.isNone=true ↔ _
    rw [he,Option.isNone_iff_eq_none,List.find?_eq_none]
    constructor
    · intro h hs
      obtain ⟨x,hx⟩ := hs
      have hm : x∈(uRange p).map (fun x : List Unit => (x.length:ZMod p.length)) := by rw [hmap]; exact mem_residues _ x
      obtain ⟨y,hy,heq⟩ := List.mem_map.1 hm
      have hhit := (squareHit_exact p b y hp hb (uRange_mem p y hy)).1.2 (by rw [heq]; exact hx.symm)
      specialize h y hy
      simp [hhit] at h
    · intro h x hx
      have heq := (squareHit_exact p b x hp hb (uRange_mem p x hx)).1
      intro hc
      exact h ⟨(x.length:ZMod p.length),(heq.1 hc).symm⟩
  · unfold nonsquareRun baseTestCost; dsimp
    rw [uRange_size] at ht
    omega

#print axioms uRange_lengths
#print axioms uRange_mem
#print axioms uRange_size
#print axioms scanFind_exact
#print axioms squareHit_exact
#print axioms nonsquareRun_exact
end ATG.PaperIVUnaryFieldSearch1090
