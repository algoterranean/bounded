import PaperIISourceNecessity
/-! Concrete polynomial output-length envelopes for every canonical
name, globally on all parameter words, not merely on the U-large success
event. Polynomial output length is not identified with polynomial runtime. -/
namespace ATG.PaperII.SourceSizeEnvelope
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SourceCodeBudget
open ATG.PaperII.SaturatedSourceHull ATG.PaperII.CanonicalBounded
abbrev Bits := PaperI.Native.Bits

def PolyBound (f : Bits→Nat) : Prop := ∃ C D : Nat, ∀ x,f x≤C*(x.length+2)^D

theorem poly_mono {f g : Bits→Nat} (hg:PolyBound g) (h:∀ x,f x≤g x) : PolyBound f := by
  obtain ⟨C,D,hg⟩:=hg
  exact ⟨C,D,fun x=>Nat.le_trans (h x) (hg x)⟩

theorem poly_const (c : Nat) : PolyBound (fun _=>c) := ⟨c,0,by simp⟩

theorem poly_length : PolyBound (fun x=>x.length+2) := ⟨1,1,by simp⟩

theorem poly_add {f g : Bits→Nat} (hf:PolyBound f) (hg:PolyBound g) :
    PolyBound (fun x=>f x+g x) := by
  obtain ⟨C,D,hf⟩:=hf
  obtain ⟨C',D',hg⟩:=hg
  refine ⟨C+C',max D D',?_⟩
  intro x
  have h1:=Nat.le_trans (hf x) (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_max_left D D')))
  have h2:=Nat.le_trans (hg x) (Nat.mul_le_mul_left C' (Nat.pow_le_pow_right (by omega) (Nat.le_max_right D D')))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

theorem poly_mul {f g : Bits→Nat} (hf:PolyBound f) (hg:PolyBound g) :
    PolyBound (fun x=>f x*g x) := by
  obtain ⟨C,D,hf⟩:=hf
  obtain ⟨C',D',hg⟩:=hg
  refine ⟨C*C',D+D',?_⟩
  intro x
  have h:=Nat.mul_le_mul (hf x) (hg x)
  rw [Nat.pow_add]
  calc
    f x*g x≤(C*(x.length+2)^D)*(C'*(x.length+2)^D'):=h
    _=C*C'*((x.length+2)^D*(x.length+2)^D'):=by ac_rfl

theorem poly_sq {f : Bits→Nat} (h:PolyBound f) : PolyBound (fun x=>f x^2) := by
  simpa only [Nat.pow_two] using poly_mul h h

theorem poly_routine (r : Routine) : PolyBound (fun x=>(value r x).length) := by
  refine ⟨r.coeff,r.degree,fun x=>?_⟩
  exact Nat.le_trans (value_length r x) (firstTime_spec r x).1

theorem poly_budget (C D : Nat) : PolyBound (budget C D) := ⟨C,D,fun _=>Nat.le_refl _⟩

theorem code_poly (P : Problem)
    (h:PolyBound (fun x=>literalBudget P.g P.h P.R x (P.pairs x))) :
    PolyBound (fun x=>(markedCode .decision (code P x)).length) := by
  let B:=fun x=>1+(x.length+DynamicVerifier.Q+39)*literalBudget P.g P.h P.R x (P.pairs x)
  have hl:PolyBound (fun x=>x.length):=poly_mono poly_length (fun _=>by omega)
  have hB:PolyBound B:=poly_add (poly_const 1)
    (poly_mul (poly_add (poly_add hl (poly_const DynamicVerifier.Q)) (poly_const 39)) h)
  have hc:PolyBound (fun x=>B x+2+972*B x*(B x+24)):=
    poly_add (poly_add hB (poly_const 2))
      (poly_mul (poly_mul (poly_const 972) hB) (poly_add hB (poly_const 24)))
  exact poly_mono hc (fun x=>compiled_literal_bound P.g P.h P.R x (P.pairs x) P.default)

theorem time_poly (P : Problem) (i C D : Nat) : PolyBound (timeName P i C D) :=
  poly_mono (poly_budget C D) (fun _=>boundedTime_le _ _ _)

theorem trace_poly (P : Problem) (i C D : Nat)
    (h:PolyBound (fun x=>literalBudget P.g P.h P.R x (P.pairs x))) :
    PolyBound (fun x=>(traceName P i C D x).length) := by
  have hF:PolyBound (fun x=>(mark (value (P.g i) x)).length):=by
    simpa [mark] using poly_add (poly_routine (P.g i)) (poly_const 1)
  have hB:PolyBound (fun x=>(markedCode .decision (code P x)).length+
      (mark (value (P.g i) x)).length+budget C D x+4):=
    poly_add (poly_add (poly_add (code_poly P h) hF) (poly_budget C D)) (poly_const 4)
  exact poly_mono (poly_mul (poly_const 21) (poly_sq hB))
    (fun x=>trace_size _ _ _ (source_code_legal _ _ _ _ _ _))

theorem clock_poly (P : Problem) (i C D : Nat) :
    PolyBound (fun x=>(clockName P i C D x).length) := by
  have h:PolyBound (fun x=>(degree x+1)*(budget C D x+1)+1):=
    poly_add (poly_mul (poly_add poly_length (poly_const 1)) (poly_add (poly_budget C D) (poly_const 1))) (poly_const 1)
  exact poly_mono h (fun x=>clockAt_size _ _ _ _)

theorem unary_time_poly (P : Problem) (i C D : Nat) :
    PolyBound (fun x=>(List.replicate (timeName P i C D x) true).length) := by
  simpa using time_poly P i C D

theorem negative_cert_poly (P : Problem) (i C D : Nat)
    (h:PolyBound (fun x=>literalBudget P.g P.h P.R x (P.pairs x))) :
    PolyBound (fun x=>(ATG.PaperII.SourceNecessity.certificate (timeName P i C D x)
      (traceName P i C D x) (clockName P i C D x)).length) := by
  have hb:PolyBound (fun x=>2*timeName P i C D x+2*(traceName P i C D x).length+
      (clockName P i C D x).length+4):=
    poly_add (poly_add (poly_add (poly_mul (poly_const 2) (time_poly P i C D))
      (poly_mul (poly_const 2) (trace_poly P i C D h))) (clock_poly P i C D)) (poly_const 4)
  exact poly_mono hb (fun x=>by rw [ATG.PaperII.SourceNecessity.certificate_length])

#print axioms poly_mono
#print axioms poly_const
#print axioms poly_length
#print axioms poly_add
#print axioms poly_mul
#print axioms poly_sq
#print axioms poly_routine
#print axioms poly_budget
#print axioms code_poly
#print axioms time_poly
#print axioms trace_poly
#print axioms clock_poly
#print axioms unary_time_poly
#print axioms negative_cert_poly
end ATG.PaperII.SourceSizeEnvelope
