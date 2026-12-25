import PaperIVUnaryFieldSearch1090
namespace ATG.PaperIVUnaryParamChoice1090
open ATG.PaperIVUnaryPrime1090 ATG.PaperIVUnaryPair1090 ATG.PaperIVTwoPart1090
open ATG.PaperIVUnaryFieldTests1090 ATG.PaperIVUnaryFieldSearch1090 ATG.PaperIVPrimeConstruct1081

theorem find_map_exact {α β : Type} (f : α→β) (a : α→Bool) (b : β→Bool)
    (l : List α) (h : ∀ z∈l,a z=b (f z)) :
    (l.find? a).map f=(l.map f).find? b := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have he := h x (by simp)
    have hi := ih (fun z hz=>h z (by simp [hz]))
    simp only [List.find?,List.map_cons,he]
    cases hh:b (f x) <;> simp [hh,hi]

def rangeCost : List Unit → Nat
  | []=>1
  | a::ps => rangeCost ps+4*((a::ps).length+1)^2+1

theorem rangeCost_bound (p : List Unit) :
    rangeCost p≤5*(p.length+1)^3 := by
  induction p with
  | nil => simp [rangeCost]
  | cons a p ih =>
    simp only [rangeCost,List.length_cons]
    nlinarith [Nat.zero_le p.length,Nat.zero_le (p.length^2),Nat.zero_le (p.length^3)]

def uChooseBase (p : List Unit) : FindRun (List Unit) :=
  let r := scanFind (nonsquareRun p) (uRange p)
  ⟨r.result,r.ticks+rangeCost p⟩

theorem uChooseBase_exact (p : List Unit) (hp : 0<p.length) :
    (uChooseBase p).result.map (fun b => (b.length:ZMod p.length))=chooseBase p.length ∧
    (uChooseBase p).ticks≤p.length*(baseTestCost p.length+1)+1+5*(p.length+1)^3 := by
  let f : List Unit→ZMod p.length := fun b => b.length
  obtain ⟨he,ht⟩ := scanFind_exact (nonsquareRun p) (uRange p) (baseTestCost p.length)
    (fun b hb=>(nonsquareRun_exact p b hp (uRange_mem p b hb)).2)
  have hm : (uRange p).map f=residues p.length := by
    unfold residues
    rw [←uRange_lengths p,List.map_map]
    rfl
  refine ⟨?_,?_⟩
  · change (scanFind (nonsquareRun p) (uRange p)).result.map f=_
    rw [he,find_map_exact f (fun b => (nonsquareRun p b).ok) (nonsquareTest p.length) _
      (fun b hb=>(nonsquareRun_exact p b hp (uRange_mem p b hb)).1),hm]
    rfl
  · unfold uChooseBase; dsimp
    rw [uRange_size] at ht
    exact Nat.add_le_add ht (rangeCost_bound p)

def uPairs (p : List Unit) : List UPair := (uRange p).product (uRange p)
theorem uPairs_small (p : List Unit) (x : UPair) (hx : x∈uPairs p) : small p x := by
  obtain ⟨h1,h2⟩ := List.mem_product.mp hx
  exact ⟨uRange_mem p _ h1,uRange_mem p _ h2⟩

theorem uPairs_map (p : List Unit) :
    (uPairs p).map (interpret p)=allPairs p.length := by
  have hm : (uRange p).map (fun b : List Unit => (b.length:ZMod p.length))=residues p.length := by
    unfold residues
    rw [←uRange_lengths p,List.map_map]
    rfl
  unfold uPairs allPairs
  rw [←hm]
  have hh (xs ys : List (List Unit)) : (xs.product ys).map (interpret p)=
      (xs.map (fun b : List Unit => (b.length:ZMod p.length))).product
        (ys.map (fun b : List Unit => (b.length:ZMod p.length))) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (ys.map (fun y => (a,y)) ++ xs.product ys).map (interpret p)=
        ((ys.map (fun b : List Unit => (b.length:ZMod p.length))).map (fun y => ((a.length:ZMod p.length),y))) ++
          (xs.map (fun b : List Unit => (b.length:ZMod p.length))).product (ys.map (fun b : List Unit => (b.length:ZMod p.length)))
      simp [List.map_append,List.map_map,interpret,Function.comp_def,ih]
  exact hh _ _

def orderCost (p e : Nat) := 2*e*(pairCost p+1)+2+8*(e+p+1)
def uChoosePair (p b e : List Unit) : FindRun UPair :=
  let z := scanFind (uOrderTest p b e) (uPairs p)
  ⟨z.result,z.ticks+2*rangeCost p+4*(p.length+1)^3⟩

theorem uChoosePair_exact (p b e : List Unit) (hp : 1<p.length)
    (hb : b.length<p.length) (hc : 0<twoExponent p.length)
    (he : e.length=2^(twoExponent p.length)) :
    (uChoosePair p b e).result.map (interpret p)=choosePair (b.length:ZMod p.length) ∧
    (uChoosePair p b e).ticks≤p.length*p.length*(orderCost p.length e.length+1)+1+14*(p.length+1)^3 := by
  obtain ⟨hex,ht⟩ := scanFind_exact (uOrderTest p b e) (uPairs p) (orderCost p.length e.length)
    (fun x hx=>(uOrderTest_exact p b e x _ hp hb (uPairs_small p x hx) hc he).2)
  have hl : (uPairs p).length=p.length*p.length := by
    unfold uPairs
    exact (List.length_product _ _).trans (by rw [uRange_size])
  refine ⟨?_,?_⟩
  · change (scanFind (uOrderTest p b e) (uPairs p)).result.map (interpret p)=_
    rw [hex,find_map_exact _ _ _ _ (fun x hx=>(uOrderTest_exact p b e x _ hp hb (uPairs_small p x hx) hc he).1),uPairs_map]
    rfl
  · unfold uChoosePair; dsimp
    rw [hl] at ht
    have hR := rangeCost_bound p
    omega

#print axioms find_map_exact
#print axioms rangeCost_bound
#print axioms uChooseBase_exact
#print axioms uPairs_small
#print axioms uPairs_map
#print axioms uChoosePair_exact
end ATG.PaperIVUnaryParamChoice1090
