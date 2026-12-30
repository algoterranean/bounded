import PayloadUnique2601
namespace ATG.PAResearch.R2601
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P

-- Actual physical encoding: k ones, zero delimiter, k little-endian payload bits.
-- The trailing marker is not a body bit. b is the end of body (marker address).
def payStart (u k:A.α):A.α:=A.succ (A.add u k)
def payEnd (u k:A.α):A.α:=A.add (payStart A u k) k

def Header (w u k:A.α):Prop :=
  (∀i,ltP A i k→(M).bit (A.add u i) w) ∧ ¬(M).bit (A.add u k) w

def Minimal (w u k:A.α):Prop :=
  k=A.zero∨∃j,k=A.succ j∧(M).bit (A.add (payStart A u k) j) w

def NatShape (w b u k:A.α):Prop :=
  Header A P w u k ∧ leP A (payEnd A u k) b ∧ Minimal A P w u k

def NatField (w b u x r:A.α):Prop :=
  ∃k,NatShape A P w b u k∧r=payEnd A u k∧divRel E Q x k A.zero∧
    ∀i,ltP A i k→((M).bit i x↔(M).bit (A.add (payStart A u k) i) w)

theorem header_unique (w u k l:A.α)(h:Header A P w u k)(h':Header A P w u l):k=l:=by
  rcases trichotomy A C0 k l with hlt|he|hgt
  · exact False.elim (h.2 (h'.1 k hlt))
  · exact he
  · exact False.elim (h'.2 (h.1 l hgt))

theorem field_total_on_shape (w b u k:A.α)(h:NatShape A P w b u k):
    ∃x,NatField A P w b u x (payEnd A u k):=by
  let f:=bitD (.var 2) (.add (.var 1) (.var 0))
  let ρ:A.Env:=fun i=>if i=0 then payStart A u k else w
  obtain ⟨x,hx,hbits⟩:=actual_payload_comprehension A P f k ρ
  refine ⟨x,k,h,rfl,hx,?_⟩
  intro i hi
  have hh:=hbits i hi
  rw [bitD_internal E H Q] at hh
  exact hh

theorem nat_field_unique (w b u x y r s:A.α)(h:NatField A P w b u x r)
    (h':NatField A P w b u y s):x=y∧r=s:=by
  obtain ⟨k,hk,hr,hx,hbits⟩:=h
  obtain ⟨l,hl,hs,hy,hbits'⟩:=h'
  have he:=header_unique A P w u k l hk.1 hl.1
  subst l
  exact ⟨actual_payload_unique A P x y k hx hy
    (fun i hi=>(hbits i hi).trans (hbits' i hi).symm),hr.trans hs.symm⟩

theorem nat_field_length (w b u x r:A.α)(h:NatField A P w b u x r):
    NatShape A P w b u ((M).length x) ∧ r=payEnd A u ((M).length x):=by
  obtain ⟨k,hk,hr,hx,hbits⟩:=h
  have hmin:k=A.zero∨∃j,k=A.succ j∧(M).bit j x:=by
    rcases hk.2.2 with e|⟨j,e,hb⟩
    · exact Or.inl e
    · exact Or.inr ⟨j,e,(hbits j (by rw [e];exact lt_self_succ A C0 _)).mpr hb⟩
  rw [payload_minimal_length A P x k hx hmin]
  exact ⟨hk,hr⟩

include P in
theorem field_cursor_advance (w b u x r:A.α)(h:NatField A P w b u x r):
    ltP A u r ∧ leP A r b:=by
  obtain ⟨k,hk,rfl,hx,hbits⟩:=h
  constructor
  · unfold payEnd payStart
    have h:ltP A u (A.succ (A.add u k)):=⟨k,(C0).addS _ _⟩
    exact lt_le_trans A C0 _ _ _ h (add_ge_left A _ _)
  · exact hk.2.1

-- The actual field graph is a saved PURE arithmetic DFormula, not an
-- external recursive parse over ordinary Nat. Free w0,b1,u2,x3,r4.
-- After existential k: k0,w1,b2,u3,x4,r5.
def payStartT (u k:PATerm):PATerm:=.succ (.add u k)
def payEndT (u k:PATerm):PATerm:=.add (payStartT u k) k

def natHeaderD : DFormula :=
  dand (dallBelow (.var 0) (bitD (.var 2) (.add (.var 4) (.var 0))))
    (.neg (bitD (.var 1) (.add (.var 3) (.var 0))))

def natMinimalD : DFormula :=
  dor (.eq (.var 0) .zero)
    (.ex (dand (.eq (.var 1) (.succ (.var 0)))
      (bitD (.var 2) (.add (payStartT (.var 4) (.var 1)) (.var 0)))))

def natFieldBody : DFormula :=
  dand (dand natHeaderD (dle (payEndT (.var 3) (.var 0)) (.var 2)))
    (dand natMinimalD
      (dand (.eq (.var 5) (payEndT (.var 3) (.var 0)))
        (dand (divAt (.var 4) (.var 0) .zero)
          (dallBelow (.var 0)
            (payloadIffD (bitD (.var 5) (.var 0))
              (bitD (.var 2) (.add (payStartT (.var 4) (.var 1)) (.var 0))))))))

def natFieldD : DFormula := .ex natFieldBody

def natEnv (w b u x r:A.α):A.Env
  | 0=>w | 1=>b | 2=>u | 3=>x | _=>r

theorem headerD_eval (w b u x r k:A.α):
    feval E (push k (natEnv A w b u x r)) natHeaderD↔Header A P w u k:=by
  unfold natHeaderD Header
  rw [Arithmetic.dand_eval,Arithmetic.dallBelow_eval E H]
  change (_∧¬feval E _ (bitD _ _))↔_
  simp only [bitD_internal E H Q]
  rfl

theorem minimalD_eval (w b u x r k:A.α):
    feval E (push k (natEnv A w b u x r)) natMinimalD↔Minimal A P w u k:=by
  unfold natMinimalD Minimal
  rw [Arithmetic.dor_eval]
  change (_∨∃j,feval E _ (dand _ _))↔_
  simp only [Arithmetic.dand_eval,bitD_internal E H Q]
  rfl

theorem natFieldD_eval (w b u x r:A.α):
    feval E (natEnv A w b u x r) natFieldD↔NatField A P w b u x r := by
  unfold natFieldD natFieldBody NatField NatShape
  change (∃k,feval E (push k (natEnv A w b u x r)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,headerD_eval A P,minimalD_eval A P,
    Arithmetic.dle_eval E H,divAt_eval A P,Arithmetic.dallBelow_eval E H]
  have he(k i:A.α): feval E (push i (push k (natEnv A w b u x r)))
    (payloadIffD (bitD (.var 5) (.var 0))
        (bitD (.var 2) (.add (payStartT (.var 4) (.var 1)) (.var 0)))) ↔
        ((M).bit i x↔(M).bit (A.add (payStart A u k) i) w):=by
    unfold payloadIffD
    rw [Arithmetic.dand_eval]
    change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧
      (feval E _ (bitD _ _)→feval E _ (bitD _ _)))↔_
    rw [bitD_internal E H Q,bitD_internal E H Q]
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  simp only [he]
  constructor
  · rintro ⟨k,⟨h1,h2⟩,h3,h4,h5,h6⟩
    exact ⟨k,⟨h1,h2,h3⟩,h4,h5,h6⟩
  · rintro ⟨k,⟨h1,h2,h3⟩,h4,h5,h6⟩
    exact ⟨k,⟨h1,h2⟩,h3,h4,h5,h6⟩

#print axioms field_total_on_shape
#print axioms nat_field_unique
#print axioms nat_field_length
#print axioms field_cursor_advance
#print axioms natFieldD_eval

theorem body_reads_paid (w b u x r:A.α)(h:NatField A P w b u x r):
    ∃k,ltP A (A.add u k) b∧
      (∀i,ltP A i k→ltP A (A.add u i) b ∧ ltP A (A.add (payStart A u k) i) b) := by
  obtain ⟨k,hk,rfl,hx,hbits⟩:=h
  have hEnd:=hk.2.1
  have hd:ltP A (A.add u k) (payEnd A u k):=
    lt_le_trans A C0 _ _ _ (lt_self_succ A C0 _) (add_ge_left A _ _)
  have hd':ltP A (A.add u k) b:=lt_le_trans A C0 _ _ _ hd hEnd
  refine ⟨k,hd',?_⟩
  intro i hi
  exact ⟨lt_trans A C0 _ _ _ (add_lt_mono_left A C0 i k u hi) hd',
    lt_le_trans A C0 _ _ _ (add_lt_mono_left A C0 i k (payStart A u k) hi) hEnd⟩

#print axioms body_reads_paid
end ATG.PAResearch.R2601
