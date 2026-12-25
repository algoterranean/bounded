import PaperIVUnaryParams1091
import PaperIVOddPrimeEnum1090
import PaperIVRawCNFReduction1090
namespace ATG.PaperIVRequestEncode1091
open ATG.PaperIVUnaryParams1091 ATG.PaperIVUnaryPair1090 ATG.PaperIVUnaryParamChoice1090
open ATG.PaperIVUnaryFieldTests1090 ATG.PaperIVUnaryFieldSearch1090 ATG.PaperIVUnaryPreparedPair1090
open ATG.PaperIVPrimeConstruct1081 ATG.PaperIVCoordinate1087 ATG.PaperIVPrimeSupply1079

theorem uChoosePair_mem (p b e : List Unit) (x : UPair)
    (hp : 1<p.length) (hb : b.length<p.length) (hc : 0<twoExponent p.length)
    (he : e.length=2^twoExponent p.length)
    (h : (uChoosePair p b e).result=some x) : small p x := by
  obtain ⟨hex,_⟩ := scanFind_exact (uOrderTest p b e) (uPairs p) (orderCost p.length e.length)
    (fun x hx=>(uOrderTest_exact p b e x _ hp hb (uPairs_small p x hx) hc he).2)
  change (scanFind (uOrderTest p b e) (uPairs p)).result=some x at h
  rw [hex] at h
  exact uPairs_small p x (List.mem_of_find?_eq_some h)

theorem uChooseParams_small (p : List Unit) (z : UParams)
    (hp : p.length.Prime) (hp2 : p.length≠2)
    (h : (uChooseParams p).result=some z) :
    z.1.length<p.length ∧ small p z.2 := by
  unfold uChooseParams at h
  cases hB : (uChooseBase p).result with
  | none => simp [hB] at h
  | some b =>
    simp only [hB] at h
    have hb : b.length<p.length := uRange_mem p b (uChooseBase_mem p b hp.pos hB)
    obtain ⟨he,_,_⟩ := exponent_prepared_exact p hp.one_lt
    have hc := (exponent_properties p.length hp hp2).2.2.2.1
    cases hP : (uChoosePair p b (preparedExponent p).value).result with
    | none => simp [hP] at h
    | some x =>
      have hx := uChoosePair_mem p b (preparedExponent p).value x hp.one_lt hb hc he hP
      simp [hP] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨hb,hx⟩

/-- Convert an actual unary field buffer to a delimited binary header,
without decoding a numeric value and re-encoding in an opaque call. -/
def unaryField (xs : List Unit) : List Bool :=
  xs.map (fun _=>true) ++ [false]

theorem unaryField_exact (xs : List Unit) : unaryField xs=unary xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change true::unaryField xs=unary (xs.length+1)
    rw [ih]
    rfl

structure EncodedRequest where
  p : Nat
  b : Nat
  a : Nat
  c : Nat
  query : List Bool

def encodeRequest (p : List Unit) (z : UParams) (q : List Bool) : List Bool :=
  unaryField p ++ unaryField z.1 ++ unaryField z.2.1 ++ unaryField z.2.2 ++ q

def decodeRequest (s : List Bool) : Option EncodedRequest := do
  let (p,s) ← readUnary s
  let (b,s) ← readUnary s
  let (a,s) ← readUnary s
  let (c,s) ← readUnary s
  pure ⟨p,b,a,c,s⟩

theorem decodeRequest_exact (p : List Unit) (z : UParams) (q : List Bool) :
    decodeRequest (encodeRequest p z q)=some ⟨p.length,z.1.length,z.2.1.length,z.2.2.length,q⟩ := by
  unfold decodeRequest encodeRequest
  rw [unaryField_exact,unaryField_exact,unaryField_exact,unaryField_exact]
  simp [List.append_assoc,readUnary_encode]

theorem encodeRequest_length (p : List Unit) (z : UParams) (q : List Bool) :
    (encodeRequest p z q).length=p.length+z.1.length+z.2.1.length+z.2.2.length+q.length+4 := by
  simp [encodeRequest,unaryField]
  omega

theorem encoded_field_size (B : Nat) (p : List Unit) (z : UParams) (q : List Bool)
    (hp : p.length≤B) (h : z.1.length<p.length ∧ small p z.2) :
    (encodeRequest p z q).length≤4*(B+1)+q.length := by
  rw [encodeRequest_length]
  obtain ⟨h1,h2,h3⟩ := h
  omega

#print axioms uChoosePair_mem
#print axioms uChooseParams_small
#print axioms unaryField_exact
#print axioms decodeRequest_exact
#print axioms encodeRequest_length
#print axioms encoded_field_size
end ATG.PaperIVRequestEncode1091
