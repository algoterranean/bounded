import RowGrid2965
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

include P in
theorem numMono2965(a b:Nat)(h:a≤b):leP A (num M a) (num M b):=by
  induction b with
  | zero=>have he:a=0:=by omega
          rw [he];exact le_refl A C _
  | succ b ih=>
    rcases Nat.eq_or_lt_of_le h with he|hlt
    · rw [he];exact le_refl A C _
    · have hm:=ih (by omega : a≤b)
      have hstep:leP A (num M b) (num M (b+1)):=add_ge_left A _ _
      exact le_trans A C _ _ _ hm hstep

include P in
theorem numTwo2965:num M 2=twoA A:=by
  change A.add (A.add A.zero (oneA A)) (oneA A)=twoA A
  rw [zero_add A C,add_one A C];rfl

noncomputable def rankSize2965(q b:A.α):A.α:=A.mul (A.add q (num M 2)) b
noncomputable def cellBase2965(q n T:A.α):A.α:=
  A.add (A.add (A.add q (num M 2)) (A.add n (num M 2)))
    (A.mul (num M 5) (A.succ T))
noncomputable def width2965(q n T:A.α):A.α:=A.add (rowSizeI M q n T) A.zero

include P in
theorem widthExact2965(q n T:A.α):
    width2965 A P q n T=A.add (cellBase2965 A P q n T) (A.mul (num M 10) (A.succ T)):=by
  unfold width2965 rowSizeI cellBase2965 sc
  change A.add (A.add (A.add (A.add (A.add q (num M 2)) (A.add n (num M 2)))
    (A.mul (num M 5) (A.add T (oneA A)))) (A.mul (num M 10) (A.add T (oneA A)))) A.zero = _
  rw [(C).add0,add_one A C]

include P in
theorem physicalAddr2965(q b n T i p:A.α):
    cellAtI M q b n T i A.zero p=
    rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (A.add (cellBase2965 A P q n T) (prependBit A p A.zero)):=by
  unfold cellAtI rowAddr2965 rowBaseI rankSize2965 width2965 cellBase2965 prependBit sc
  change A.add (A.add (A.mul (A.add q (num M 2)) b)
    (A.mul i (A.add (rowSizeI M q n T) A.zero)))
    (A.add (A.add (A.add (A.add q (num M 2)) (A.add n (num M 2))) (A.mul (num M 5) (A.add T (oneA A))))
      (A.mul (num M 2) (A.add (A.mul A.zero (A.add T (oneA A))) p)))=_
  rw [zero_mul A C,zero_add A C,add_one A C,numTwo2965 A P]
  simp only [(C).add0]

include P in
theorem physicalAddrLow2965(q b n T i p:A.α):
    sc M (cellAtI M q b n T i A.zero p)=
    rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i
      (A.add (cellBase2965 A P q n T) (prependBit A p (oneA A))):=by
  rw [physicalAddr2965 A P]
  unfold sc rowAddr2965 prependBit
  change A.add (A.add (A.add (rankSize2965 A P q b) (A.mul i (width2965 A P q n T)))
      (A.add (cellBase2965 A P q n T) (A.add (A.mul (twoA A) p) A.zero))) (oneA A)=_
  simp only [(C).add0,add_assoc A C]

include P in
theorem tapeOffsetBound2965(T p r:A.α)(hp:leP A p T)(hr:r=A.zero∨r=oneA A):
    ltP A (prependBit A p r) (A.mul (num M 10) (A.succ T)):=by
  have hm:=mul_mono_left A C _ _ (twoA A) hp
  have hrlt:ltP A r (twoA A):=by
    rcases hr with rfl|rfl
    · exact succ_pos A C _
    · exact lt_self_succ A C _
  have hs:=add_lt_mono_left A C _ _ (A.mul (twoA A) p) hrlt
  have hm':leP A (A.add (A.mul (twoA A) p) (twoA A))
      (A.add (A.mul (twoA A) T) (twoA A)):=by
    have h:=add_mono_left A C _ _ (twoA A) hm
    rw [add_comm A C (twoA A) (A.mul (twoA A) p),add_comm A C (twoA A) (A.mul (twoA A) T)] at h
    exact h
  have hupper:=mul_mono_left A C _ _ (A.succ T) (numMono2965 A P 2 10 (by decide))
  rw [mul_comm A C (A.succ T) (num M 2),mul_comm A C (A.succ T) (num M 10),numTwo2965 A P,(C).mulS] at hupper
  exact lt_le_trans A C _ _ _ hs (le_trans A C _ _ _ hm' hupper)

-- Literal local bit formula: off=cellBase+u and u is a physical
-- assignment-tape bit after row (carry cursor) processed true bits.
-- Environment [off,row,n,x,cellBase,parameters].
def liftedTapeMap2965:TS
  | 0=>.var 0
  | 1=>.var 3
  | 2=>.var 2
  | _=>.var 4
def tapeLocalD2965:DFormula:=
  .ex (dand (.eq (.var 1) (.add (.var 5) (.var 0))) (substF liftedTapeMap2965 tapeBitsD2949))
def carryParams2965(n x B:A.α)(ρ:A.Env):A.Env:=
  Arithmetic.push n (Arithmetic.push x (Arithmetic.push B ρ))

include P in
theorem tapeLocalExact2965(n x B i off:A.α)(ρ:A.Env):
    feval E (Arithmetic.push off (Arithmetic.push i (carryParams2965 A n x B ρ))) tapeLocalD2965↔
      ∃u,off=A.add B u∧tapeBitSpec2949 A P x n i u:=by
  let ξ:=Arithmetic.push off (Arithmetic.push i (carryParams2965 A n x B ρ))
  unfold tapeLocalD2965
  change (∃u,feval E (Arithmetic.push u ξ) (dand _ _))↔_
  apply exists_congr
  intro u
  rw [Arithmetic.dand_eval,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (Arithmetic.push u ξ) liftedTapeMap2965=
      Arithmetic.push u (Arithmetic.push n (Arithmetic.push i (fun _=>x))):=by
    funext j;rcases j with _|_|_|j <;> rfl
  rw [he,tapeBitsExact2949 A P]
  rfl

-- A real single packed W with historical rank header and row stride.
-- g may supply control bits (state/input/one-hot heads) provided its
-- positive support is before the tape area. Every tape0 row is linked.
include P in
theorem linkedCarryGridFull2965(q b n T x:A.α)(g h:DFormula)(ρ:A.Env)
    (hg:∀i off,feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g→
      ltP A off (cellBase2965 A P q n T)):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      (∀a,ltP A a (rankSize2965 A P q b)→
        ((M).bit a W↔feval E (Arithmetic.push a (carryParams2965 A n x (cellBase2965 A P q n T) ρ)) h))∧
      (∀i off,leP A i T→ltP A off (cellBase2965 A P q n T)→
        ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) i off) W↔
          feval E (Arithmetic.push off (Arithmetic.push i
            (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g))∧
      ∀i,leP A i T→linkedTape2957 A P q b n T i x i W:=by
  let B:=cellBase2965 A P q n T
  let base:=rankSize2965 A P q b
  let L:=width2965 A P q n T
  let ξ:=carryParams2965 A n x B ρ
  obtain ⟨W,hlen,hheader,hrows⟩:=markedRowGrid2965 A P (dor g tapeLocalD2965) h
    base (A.succ T) L ξ
  refine ⟨W,hlen,hheader,?_,?_⟩
  · intro i off hi hoff
    have hi':ltP A i (A.succ T):=(lt_succ_le A C _ _).mpr hi
    have hoff':ltP A off L:=by
      change ltP A off (width2965 A P q n T)
      rw [widthExact2965 A P]
      exact lt_le_trans A C _ _ _ hoff (add_ge_left A _ _)
    rw [hrows i off hi' hoff',Arithmetic.dor_eval,tapeLocalExact2965 A P]
    constructor
    · rintro (hcontrol|⟨u,he,_⟩)
      · exact hcontrol
      · exact False.elim (lt_not_le A C _ _ hoff (he.symm ▸ add_ge_left A B u))
    · exact Or.inl
  intro i hi p hp
  have hi':ltP A i (A.succ T):=(lt_succ_le A C _ _).mpr hi
  have hit(r:A.α)(hr:r=A.zero∨r=oneA A):
      ((M).bit (rowAddr2965 A base L i (A.add B (prependBit A p r))) W↔
        tapeBitSpec2949 A P x n i (prependBit A p r)):=by
    let off:=A.add B (prependBit A p r)
    have hlt:ltP A off L:=by
      change ltP A off (width2965 A P q n T)
      rw [widthExact2965 A P]
      exact add_lt_mono_left A C _ _ B (tapeOffsetBound2965 A P T p r hp hr)
    rw [hrows i off hi' hlt,Arithmetic.dor_eval,tapeLocalExact2965 A P]
    constructor
    · rintro (hc|⟨u,he,hu⟩)
      · exact False.elim (lt_not_le A C _ _ (hg i off hc) (add_ge_left A B _))
      · have heq:prependBit A p r=u:=add_cancel_left A C _ _ _ he
        exact heq.symm ▸ hu
    · intro hu
      exact Or.inr ⟨prependBit A p r,rfl,hu⟩
  exact ⟨(physicalAddr2965 A P q b n T i p).symm ▸ hit A.zero (Or.inl rfl),
    (physicalAddrLow2965 A P q b n T i p).symm ▸ hit (oneA A) (Or.inr rfl)⟩


include P in
theorem linkedCarryGrid2965(q b n T x:A.α)(g h:DFormula)(ρ:A.Env)
    (hg:∀i off,feval E (Arithmetic.push off (Arithmetic.push i
        (carryParams2965 A n x (cellBase2965 A P q n T) ρ))) g→
      ltP A off (cellBase2965 A P q n T)):
    ∃W,(M).length W=A.succ (A.add (rankSize2965 A P q b)
      (A.mul (A.succ T) (width2965 A P q n T)))∧
      ∀i,leP A i T→linkedTape2957 A P q b n T i x i W:=by
  obtain ⟨W,hlen,_,_,hrows⟩:=linkedCarryGridFull2965 A P q b n T x g h ρ hg
  exact ⟨W,hlen,hrows⟩

#print axioms linkedCarryGridFull2965
#print axioms widthExact2965
#print axioms physicalAddr2965
#print axioms physicalAddrLow2965
#print axioms tapeOffsetBound2965
#print axioms tapeLocalExact2965
#print axioms linkedCarryGrid2965
end ATG.PAResearch.L2781
