import PaperIIFormedBound2434
import StandardBridge2430

/-! Ordinary certificate-size and verifier correctness for the archived
self-delimiting tuple parser. Once an actual polynomial-time decider for
the explicit certificate relation has been obtained, the formed NP
predicate lies in ordinary NP. This lemma does not assume the general
TM-to-code Cobham direction. -/
namespace ATG.PaperII.TupleCert2434
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVOpenInduction
open ATG.C2430 ATG.PaperII.FormedBound2434
open PNP.Complexity PNP.Strings PNP.Problems
noncomputable section
set_option maxHeartbeats 1000000

theorem parse_sound : ∀ w a b : BitString, parseSD w=some (a,b) → w=encodeSD a b
  | [],a,b,h => by simp [parseSD] at h
  | [c],a,b,h => by cases c <;> simp [parseSD] at h
  | c::d::w,a,b,h => by
    cases c <;> cases d
    · simp only [parseSD] at h
      cases he:parseSD w with
      | none=>simp [he] at h
      | some u=>
        obtain ⟨u,v⟩:=u
        simp only [he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩:=h
        change false::false::w=false::false::encodeSD u v
        rw [parse_sound w u v he]
    · simp only [parseSD,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩:=h
      rfl
    · simp [parseSD] at h
    · simp only [parseSD] at h
      cases he:parseSD w with
      | none=>simp [he] at h
      | some u=>
        obtain ⟨u,v⟩:=u
        simp only [he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩:=h
        change true::true::w=true::true::encodeSD u v
        rw [parse_sound w u v he]

theorem parse_len (w a b : BitString) (h : parseSD w=some (a,b)) :
    a.length≤w.length ∧ b.length≤w.length := by
  rw [parse_sound w a b h,encodeSD_length]
  omega

theorem tupleDecode_size : ∀ n (w : BitString) (j : Fin n),
    (tupleDecode n w j).size≤w.length
  | 0,w,j => Fin.elim0 j
  | n+1,w,j => by
    cases he:parseSD w with
    | none => simp [tupleDecode,he]
    | some u =>
      obtain ⟨a,b⟩:=u
      have hh:=parse_len w a b he
      cases j using Fin.cases with
      | zero =>
        change (tupleDecode (n+1) w 0).size≤w.length
        rw [tupleDecode,he]
        exact (decode_size_le a).trans hh.1
      | succ j =>
        rw [tupleDecode,he]
        exact (tupleDecode_size n b j).trans hh.2

theorem cert_size {n : Nat} {P : Args n→Prop} (C : Cert P) :
    ∃ d : Nat, ∀ w a, a≤evalTerm C.bound (tupleDecode n w) →
      a.bits.length≤(w.length+2)^d := by
  obtain ⟨d,hd⟩:=term_size_bound C.bound
  refine ⟨d,fun w a ha=>?_⟩
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_size ha).trans (hd w.length (tupleDecode n w) (tupleDecode_size n w))

def certRel {n : Nat} {P : Args n→Prop} (C : Cert P) (w cert : BitString) : Prop :=
  decodeBits cert≤evalTerm C.bound (tupleDecode n w) ∧
    standardEval (push (decodeBits cert) (tupleDecode n w)) C.test

/-- A total decision language, rejecting malformed outer encodings. The
inner tuple decoder remains A2430's exact all-zero fallback on failures. -/
def checkLang {n : Nat} {P : Args n→Prop} (C : Cert P) : Language :=
  fun w=> ∃ data cert, parseSD w=some (data,cert) ∧ certRel C data cert

theorem checkLang_exact {n : Nat} {P : Args n→Prop} (C : Cert P) (w cert : BitString) :
    checkLang C (encodeSD w cert) ↔ certRel C w cert := by
  constructor
  · rintro ⟨u,v,h,hc⟩
    rw [decode_encodeSD] at h
    cases h
    exact hc
  · intro h
    exact ⟨w,cert,decode_encodeSD _ _,h⟩

theorem formed_np_from_actual_checker {n : Nat} {P : Args n→Prop}
    (C : Cert P) (hcheck : inP (checkLang C)) : TupleNP P := by
  obtain ⟨k,M,hM,hTime⟩:=hcheck
  obtain ⟨d,hd⟩:=cert_size C
  refine ⟨k,M,polyPow d,hTime,?_⟩
  intro w
  change P (tupleDecode n w)↔_
  constructor
  · intro h
    obtain ⟨a,ha,hq⟩:=(C.exact _).mp h
    refine ⟨a.bits,?_,?_⟩
    · rw [polyPow_eval]
      exact hd w a ha
    · apply (hM (encodeSD w a.bits)).2.mpr
      apply (checkLang_exact C w a.bits).mpr
      simpa [certRel,decode_bits] using And.intro ha hq
  · rintro ⟨a,_,ha⟩
    have hC := (checkLang_exact C w a).mp ((hM (encodeSD w a)).2.mp ha)
    exact (C.exact _).mpr ⟨decodeBits a,hC.1,hC.2⟩

#print axioms parse_sound
#print axioms parse_len
#print axioms tupleDecode_size
#print axioms cert_size
#print axioms checkLang_exact
#print axioms formed_np_from_actual_checker
end
end ATG.PaperII.TupleCert2434
