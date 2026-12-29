import RuntimeResources
import FullNumericAdvice
namespace ATG.PaperII.BatchRuntime2443
open BatchModel (Raw Row)
open PCMEnum (Routine routineAt)
open ATG.AdviceNative2431 (Seq PolyMag)

def generatorClock (i m:Nat):Nat:=(m+2)^(routineAt i).degree
def checkInputCap (j m:Nat):Nat:=
  2*(m+1+residualCap (generatorClock j m)+generatorClock j m)+7

/-- Tick budget for the actual two source machine simulations and
negative checker simulation. Explicit data operations are additionally
bounded by polynomials in these paid input/record sizes, but not
included as physical interpreter ticks here. -/
def stageTicks (r:Routine)(ij:Nat×Nat)(m:Nat):Nat:=
  generatorClock ij.1 m+generatorClock ij.2 m+(checkInputCap ij.2 m+1)^r.degree

theorem generatorClock_poly (i:Nat):PolyMag (generatorClock i):=
  ⟨(routineAt i).degree,fun _=>Nat.le_refl _⟩

theorem poly_pow {f:Seq}(hf:PolyMag f)(d:Nat):PolyMag (fun m=>f m^d):=by
  induction d with
  | zero=>simpa using PolyMag.constant 1
  | succ d ih=>simpa [Nat.pow_succ] using ih.mul hf

theorem residualCap_poly {B:Seq}(hB:PolyMag B):PolyMag (fun m=>residualCap (B m)):=by
  have h3:=PolyMag.constant 3
  have h6:=PolyMag.constant 6
  have h7:=PolyMag.constant 7
  have h1:=PolyMag.constant 1
  unfold residualCap
  exact (hB.add h7).add (hB.mul (((hB.add h3).mul ((h3.mul (hB.add h1)).add h6)).add h6))

theorem checkInputCap_poly (j:Nat):PolyMag (checkInputCap j):=by
  have hm:PolyMag (fun m=>m+1):=⟨1,fun m=>by simp⟩
  have hB:=generatorClock_poly j
  exact ((PolyMag.constant 2).mul ((hm.add (residualCap_poly hB)).add hB)).add (PolyMag.constant 7)

theorem stageTicks_poly (r:Routine)(ij:Nat×Nat):PolyMag (stageTicks r ij):=
  ((generatorClock_poly ij.1).add (generatorClock_poly ij.2)).add
    (poly_pow ((checkInputCap_poly ij.2).add (PolyMag.constant 1)) r.degree)

def prefixTicks (r:Routine)(ps:List (Nat×Nat))(m:Nat):Nat:=
  (ps.map (fun ij=>stageTicks r ij m)).sum

theorem prefixTicks_poly (r:Routine)(ps:List (Nat×Nat)):PolyMag (prefixTicks r ps):=by
  induction ps with
  | nil=>exact PolyMag.constant 0
  | cons p ps ih=>exact (stageTicks_poly r p).add ih

/-- Charge only evaluated stage prefixes, not every pair in the square.
Even high-degree later descriptors do not contribute after success. -/
def paidTicks (r:Routine)(m:Nat)(F:Raw):List (Nat×Nat)→Nat
  | []=>0
  | ij::ps=>stageTicks r ij m+if (stage r m F ij).isSome then 0 else paidTicks r m F ps

theorem paidTicks_bound (r:Routine)(m:Nat)(F:Raw)(ps:List (Nat×Nat)):
    paidTicks r m F ps≤prefixTicks r ps m:=by
  induction ps with
  | nil=>rfl
  | cons ij ps ih=>
    rw [paidTicks]
    change _ ≤ stageTicks r ij m+prefixTicks r ps m
    split <;> omega

theorem paidTicks_stable (r:Routine)(m:Nat)(F:Raw)(ps qs:List (Nat×Nat))
    (v:(Nat×Nat)×Row)(h:runtime r m F ps=some v):
    paidTicks r m F (ps++qs)=paidTicks r m F ps:=by
  induction ps with
  | nil=>simp [runtime] at h
  | cons p ps ih=>
    cases hs:stage r m F p with
    | none=>
      have hh:=ih (by simpa [runtime,hs] using h)
      simp [paidTicks,hs,hh]
    | some row=>simp [paidTicks,hs]

/-- For a selected successful fixed pair, a single exterior exponent
bounds the machine simulation clocks of all actually visited stages
on that coordinate, independent of the queried raw word. -/
theorem fixed_pair_clock_bound (r:Routine)(i j:Nat):
    ∃ d,∀ m F row,m>i→m>j→stage r m F (i,j)=some row →
      paidTicks r m F (FiniteFairIndices.squarePrefix m)≤(m+2)^d:=by
  let ps:=FiniteFairIndices.squarePrefix (max i j+1)
  obtain ⟨d,hd⟩:=prefixTicks_poly r ps
  refine ⟨d,?_⟩
  intro m F row hi hj hs
  obtain ⟨v,hv,hfair⟩:=fair_success r m i j F row hi hj hs
  obtain ⟨tail,he⟩:=FiniteFairIndices.nested_prefix (max i j+1) m (by omega)
  rw [he,paidTicks_stable _ _ _ _ _ _ hv]
  exact (paidTicks_bound _ _ _ _).trans (hd m)

#print axioms generatorClock_poly
#print axioms checkInputCap_poly
#print axioms stageTicks_poly
#print axioms prefixTicks_poly
#print axioms paidTicks_stable
#print axioms fixed_pair_clock_bound
end ATG.PaperII.BatchRuntime2443
