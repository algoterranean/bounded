import FullPA2517
namespace ATG.PAResearch.L2517
open ATG.TwoSorted PNP.Meta.PA

abbrev Word := List Bool
def Canonical (w : Word) : Prop := w=[] ∨ w.getLast?=some true
def decode (w : Word) : Nat :=
  match w with
  | [] => 0
  | b::w => 2*decode w+b.toNat

theorem decode_mod (b : Bool) (w : Word) :
    decode (b::w)%2=b.toNat := by cases b <;> simp [decode] <;> omega

theorem decode_div (b : Bool) (w : Word) :
    decode (b::w)/2=decode w := by cases b <;> simp [decode] <;> omega

theorem decode_bit (w : Word) (i : Nat) :
    (decode w).testBit i=(w[i]?).getD false := by
  induction w generalizing i with
  | nil => simp [decode]
  | cons b w ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero,decode_mod]
      cases b <;> rfl
    | succ i => rw [Nat.testBit_succ,decode_div,ih]; rfl

theorem canonical_tail (b : Bool) (w : Word) (h : Canonical (b::w)) :
    Canonical w := by
  cases w with
  | nil => exact Or.inl rfl
  | cons x w => simpa [Canonical] using h

theorem decode_bound (w : Word) : decode w<2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [List.length_cons,Nat.pow_succ,decode]
    cases b <;> simp <;> omega

theorem decode_canon_lower (w : Word) (h : Canonical w) (hne : w≠[]) :
    2^(w.length-1)≤decode w := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases w with
    | nil =>
      have hb : b=true := by simpa [Canonical] using h
      subst b
      decide
    | cons c w =>
      have hc := canonical_tail _ _ h
      have hlo := ih hc (by simp)
      simp only [List.length_cons,Nat.add_sub_cancel] at hlo ⊢
      rw [Nat.pow_succ]
      change 2^w.length*2 ≤ 2*decode (c::w)+b.toNat
      omega

theorem decode_len (w : Word) (h : Canonical w) :
    lenNum (decode w)=w.length := by
  cases w with
  | nil => rfl
  | cons b w =>
    have hlo := decode_canon_lower (b::w) h (by simp)
    have hhi := decode_bound (b::w)
    have hp := Nat.two_pow_pos ((b::w).length-1)
    have hn : decode (b::w)≠0 := by omega
    have he : (decode (b::w)).log2=(b::w).length-1 :=
      (Nat.log2_eq_iff hn).mpr ⟨hlo,by simpa using hhi⟩
    simp [lenNum,hn,he]

theorem canonical_decode_inj (w v : Word) (hw : Canonical w) (hv : Canonical v)
    (he : decode w=decode v) : w=v := by
  have hl : w.length=v.length := by rw [←decode_len w hw,←decode_len v hv,he]
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons b w ih =>
    cases v with
    | nil => simp at hl
    | cons c v =>
      have hb := congrArg (fun x=>x%2) he
      change decode (b::w)%2=decode (c::v)%2 at hb
      rw [decode_mod,decode_mod] at hb
      have hbc : b=c := by cases b <;> cases c <;> simp_all
      have ht := congrArg (fun x=>x/2) he
      change decode (b::w)/2=decode (c::v)/2 at ht
      rw [decode_div,decode_div] at ht
      simp only [List.length_cons] at hl
      rw [hbc,ih _ (canonical_tail _ _ hw) (canonical_tail _ _ hv) ht (by omega)]

theorem decode_surj (z : Nat) : ∃ w : Word, Canonical w ∧ decode w=z := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases hz : z=0
    · exact ⟨[],Or.inl rfl,by simp [decode,hz]⟩
    · have hlt : z/2<z := by omega
      obtain ⟨w,hw,he⟩ := ih (z/2) hlt
      let b:=decide (z%2=1)
      refine ⟨b::w,?_,?_⟩
      · cases w with
        | nil =>
          have hq : z/2=0 := by simpa [decode] using he.symm
          have hz1 : z=1 := by omega
          simp [Canonical,b,hz1]
        | cons a w => simpa [Canonical] using hw
      · change 2*decode w+b.toNat=z
        rw [he]
        by_cases hbit : z%2=1
        · simp [b,hbit]; omega
        · simp [b,hbit]; omega

def canonicalModel : Model where
  Num := Nat
  Str := {w:Word // Canonical w}
  zero:=0
  one:=1
  add:=Nat.add
  mul:=Nat.mul
  le:=Nat.le
  length:=fun w=>w.val.length
  bit:=fun i w=>(w.val[i]?).getD false=true

def canEmbedding : InitialEmbedding canonicalModel numericStrings where
  num:=id
  str:=fun w=>decode w.val
  num_injective:=fun {_ _} h=>h
  str_injective:=fun {w v} h=>Subtype.ext (canonical_decode_inj w.val v.val w.property v.property h)
  map_zero:=rfl
  map_one:=rfl
  map_add:=fun _ _=>rfl
  map_mul:=fun _ _=>rfl
  map_length:=fun w=> (decode_len w.val w.property).symm
  map_le:=fun _ _=>Iff.rfl
  map_bit:=fun i w=>by change ((w.val[(show Nat from i)]?).getD false=true ↔ (decode w.val).testBit i=true); rw [decode_bit]
  num_initial:=fun _ y _=>⟨y,rfl⟩

theorem sImage_push (s : SEnv canonicalModel) (w : canonicalModel.Str) :
    canEmbedding.sImage (push w s)=push (decode w.val) (canEmbedding.sImage s) := by
  funext i
  cases i <;> rfl

theorem full_canonical (p : FullFormula) (n : NEnv canonicalModel) (s : SEnv canonicalModel) :
    FullFormula.Holds canonicalModel n s p ↔
      FullFormula.Holds numericStrings (canEmbedding.nImage n) (canEmbedding.sImage s) p := by
  induction p generalizing n s with
  | bounded f => exact canEmbedding.bounded_absoluteness f n s
  | falsum => rfl
  | truth => rfl
  | and p q ih jh => simp [FullFormula.Holds,ih,jh]
  | or p q ih jh => simp [FullFormula.Holds,ih,jh]
  | implies p q ih jh => simp [FullFormula.Holds,ih,jh]
  | not p ih => simp [FullFormula.Holds,ih]
  | allN p ih =>
    change (∀ x : Nat, FullFormula.Holds canonicalModel (push x n) s p) ↔
      (∀ x : Nat, FullFormula.Holds numericStrings (push x (canEmbedding.nImage n)) (canEmbedding.sImage s) p)
    constructor <;> intro h x
    · exact (ih _ _).mp (h x)
    · exact (ih _ _).mpr (h x)
  | someN p ih =>
    change (∃ x : Nat, FullFormula.Holds canonicalModel (push x n) s p) ↔
      (∃ x : Nat, FullFormula.Holds numericStrings (push x (canEmbedding.nImage n)) (canEmbedding.sImage s) p)
    constructor <;> rintro ⟨x,h⟩
    · exact ⟨x,(ih _ _).mp h⟩
    · exact ⟨x,(ih _ _).mpr h⟩
  | allS p ih =>
    change (∀ w : {w:Word // Canonical w}, FullFormula.Holds canonicalModel n (push w s) p) ↔
      (∀ z : Nat, FullFormula.Holds numericStrings (canEmbedding.nImage n) (push z (canEmbedding.sImage s)) p)
    constructor
    · intro h z
      obtain ⟨w,hw,rfl⟩:=decode_surj z
      simpa [sImage_push] using (ih n (push ⟨w,hw⟩ s)).mp (h ⟨w,hw⟩)
    · intro h w
      apply (ih _ _).mpr
      rw [sImage_push]
      exact h (decode w.val)
  | someS p ih =>
    change (∃ w : {w:Word // Canonical w}, FullFormula.Holds canonicalModel n (push w s) p) ↔
      (∃ z : Nat, FullFormula.Holds numericStrings (canEmbedding.nImage n) (push z (canEmbedding.sImage s)) p)
    constructor
    · rintro ⟨w,h⟩
      refine ⟨decode w.val,?_⟩
      simpa [sImage_push] using (ih n (push w s)).mp h
    · rintro ⟨z,h⟩
      obtain ⟨w,hw,rfl⟩:=decode_surj z
      refine ⟨⟨w,hw⟩,(ih _ _).mpr ?_⟩
      rwa [sImage_push]

def zeroMap : TS := fun _=>.zero
def arithSentence (p : FullFormula) : DFormula := fullD zeroMap zeroMap p
theorem arithSentence_exact (p : FullFormula) (ρ : Nat→Nat) :
    (arithSentence p).evalE ρ ↔
      FullFormula.Holds canonicalModel (fun _=>canonicalModel.zero) (fun _=>⟨[],Or.inl rfl⟩) p := by
  rw [arithSentence,fullD_exact,full_canonical]
  rfl

#print axioms decode_bit
#print axioms decode_len
#print axioms decode_surj
#print axioms full_canonical
#print axioms arithSentence_exact
end ATG.PAResearch.L2517
