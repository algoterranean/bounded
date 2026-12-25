import PaperIIIV0MoreArith
import PaperIIIBitGuard

namespace ATGPaperIIIBitGuardModel
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIBitGuard ATGPaperIIIModEntail
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith

def widthM (M : Model) (y : M.Num) := suc M (M.add y y)
def addrM (M : Model) (y i v : M.Num) := M.add (M.mul i (suc M (widthM M y))) v
def areaM (M : Model) (y h : M.Num) := M.mul (suc M h) (suc M (widthM M y))

structure BLSem (M : Model) (y h : M.Num) (Z : M.Str) : Prop where
  len : M.length Z=suc M (areaM M y h)
  marker : M.bit (areaM M y h) Z
  start : M.bit (addrM M y M.zero M.one) Z
  rows : ∀ i, M.le i h → ∃ v, M.le v (widthM M y) ∧
    ∀ z, M.le z (widthM M y) → (M.bit (addrM M y i z) Z ↔ z=v)
  step : ∀ i, strict M i h → ∀ a, M.le a (widthM M y) → ∀ b, M.le b (widthM M y) →
    M.bit (addrM M y i a) Z → M.bit (addrM M y (suc M i) b) Z → M.le a y ∧ b=M.add a a
  last : ∀ v, M.le v (widthM M y) → M.bit (addrM M y h v) Z → strict M y v

theorem bl_semantics (M : Model) (y h : M.Num) (Z : M.Str) :
    Eval M (pairEnv y h) (fun _=>Z) blFormula ↔ BLSem M y h Z := by
  simp only [blFormula,blAddr,width,all,existsN,free,len,eq,le,lt,bit,
    PaperI.NativeFormula.and,imp,iff,add,mul,zero,one,succ,Eval,evalTerm,push,pairEnv,
    Nat.one_ne_zero,if_true,if_false]
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    refine ⟨h1,h2,h3,?_,?_,h6⟩
    · intro i hi
      obtain ⟨v,hv,H⟩ := h4 i hi
      exact ⟨v,hv,fun z hz=>⟨(H z hz).1,(H z hz).2⟩⟩
    · intro i hi a ha b hb hA hB
      exact h5 i hi.1 hi a ha b hb ⟨hA,hB⟩
  · intro H
    refine ⟨H.len,H.marker,H.start,?_,?_,H.last⟩
    · intro i hi
      obtain ⟨v,hv,he⟩ := H.rows i hi
      exact ⟨v,hv,fun z hz=>⟨(he z hz).mp,(he z hz).mpr⟩⟩
    · intro i _ hi a ha b hb he
      exact H.step i hi a ha b hb he.1 he.2

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem one_le_width (y : M.Num) : M.le M.one (widthM M y) := by
  unfold widthM suc
  rw [add_comm F HV s]
  exact F.B8 _ _

theorem row_zero_one (y h : M.Num) (Z : M.Str) (H : BLSem M y h Z)
    (a : M.Num) (ha : M.le a (widthM M y)) (hA : M.bit (addrM M y M.zero a) Z) : a=M.one := by
  obtain ⟨v,hv,hev⟩ := H.rows M.zero (F.B9 _)
  exact ((hev a ha).mp hA).trans (((hev M.one (one_le_width F HV s y)).mp H.start).symm)

theorem row_agree (y z h k : M.Num) (Z W : M.Str) (H : BLSem M y h Z) (K : BLSem M z k W)
    (i : M.Num) (hi : M.le i h) (hik : M.le i k) :
    ∀ a, M.le a (widthM M y) → ∀ b, M.le b (widthM M z) →
      M.bit (addrM M y i a) Z → M.bit (addrM M z i b) W → a=b := by
  let p := (all (width (free 1)) fun a=>all (width (free 2)) fun b=>
    imp (and (bit (blAddr (free 1) (free 0) a) 0)
             (bit (blAddr (free 2) (free 0) b) 1)) (eq a b)) 0
  let ns := pairEnv y z
  let ss : SEnv M := fun j=>if j=0 then Z else W
  have he (t : M.Num) : Eval M (push t ns) ss p ↔
      ∀ a, M.le a (widthM M y) → ∀ b, M.le b (widthM M z) →
        M.bit (addrM M y t a) Z → M.bit (addrM M z t b) W → a=b := by
    simp only [p,ns,ss,blAddr,width,all,free,eq,bit,PaperI.NativeFormula.and,imp,
      add,mul,one,succ,Eval,evalTerm,push,pairEnv,Nat.one_ne_zero,if_true,if_false,
      widthM,addrM,suc]
    constructor
    · intro H a ha b hb hA hB
      exact H a ha b hb ⟨hA,hB⟩
    · intro H a ha b hb hbits
      exact H a ha b hb hbits.1 hbits.2
  apply (he i).mp
  apply bounded_induction F HV p ns ss i
  · apply (he M.zero).mpr
    intro a ha b hb hA hB
    exact (row_zero_one F HV s y h Z H a ha hA).trans (row_zero_one F HV s z k W K b hb hB).symm
  · intro t ht IH
    have hh := strict_le_trans F HV s _ _ _ ht hi
    have hk := strict_le_trans F HV s _ _ _ ht hik
    obtain ⟨a,ha,heA⟩ := H.rows t hh.1
    obtain ⟨b,hb,heB⟩ := K.rows t hk.1
    have hA := (heA a ha).mpr rfl
    have hB := (heB b hb).mpr rfl
    have hab := (he t).mp IH a ha b hb hA hB
    apply (he (suc M t)).mpr
    intro c hc d hd hC hD
    have hc' := (H.step t hh a ha c hc hA hC).2
    have hd' := (K.step t hk b hb d hd hB hD).2
    rw [hc',hd',hab]

theorem bitlength_mono (y z h k : M.Num) (Z W : M.Str)
    (H : BLSem M y h Z) (K : BLSem M z k W) (hyz : M.le y z) : M.le h k := by
  rcases F.B10 h k with hh|hk
  · exact hh
  · by_cases he : h=k
    · exact he ▸ le_refl F h
    · have hkh : strict M k h := ⟨hk,Ne.symm he⟩
      obtain ⟨a,ha,ha'⟩ := H.rows k hk
      obtain ⟨b,hb,hb'⟩ := K.rows k (le_refl F _)
      obtain ⟨c,hc,hc'⟩ := H.rows (suc M k) (suc_le_of_strict F _ _ hkh)
      have hA := (ha' a ha).mpr rfl
      have hB := (hb' b hb).mpr rfl
      have hC := (hc' c hc).mpr rfl
      have hab := row_agree F HV s y z h k Z W H K k hk (le_refl F _) a ha b hb hA hB
      have hby := (H.step k hkh a ha c hc hA hC).1
      have hz := K.last b hb hB
      have hbz : M.le b z := le_trans F HV s _ _ _ (hab ▸ hby) hyz
      exact False.elim (hz.2 (F.B7 _ _ hz.1 hbz))

theorem bitlength_unique (y h k : M.Num) (Z W : M.Str)
    (H : BLSem M y h Z) (K : BLSem M y k W) : h=k :=
  F.B7 _ _ (bitlength_mono F HV s y y h k Z W H K (le_refl F _))
    (bitlength_mono F HV s y y k h W Z K H (le_refl F _))

theorem bitlength_positive (y h : M.Num) (Z : M.Str)
    (H : BLSem M y h Z) (hy : strict M M.zero y) : strict M M.zero h := by
  refine ⟨F.B9 _,?_⟩
  intro he
  subst h
  have hlast := H.last M.one (one_le_width F HV s y) H.start
  have h1 := suc_le_of_strict F _ _ hy
  unfold suc at h1
  rw [zero_add F HV s] at h1
  exact hlast.2 (F.B7 _ _ hlast.1 h1)

omit F HV s in
theorem blAt_semantics (M : Model) (y h z : Nat) (n : NEnv M) (s : SEnv M) :
    Eval M n s (blAt y h z) ↔ BLSem M (n y) (n h) (s z) := by
  rw [blAt,eval_subBound]
  rw [formula_local blFormula bl_scoped (n':=pairEnv (n y) (n h)) (s':=fun _=>s z)]
  · exact bl_semantics _ _ _ _
  · intro i hi; by_cases h : i=0 <;> simp [subNEnv,pairEnv,h,evalTerm]
  · intro i hi; rfl

def powM (M : Model) (a : M.Num) : Nat→M.Num
  | 0=>M.one
  | e+1=>M.mul (powM M a e) a

omit F HV s in
theorem powTerm_model (M : Model) (a : NTerm) (e : Nat) (n : NEnv M) (s : SEnv M) :
    evalTerm M n s (powTerm a e)=powM M (evalTerm M n s a) e := by
  induction e with
  | zero=>rfl
  | succ e ih=>simp [powTerm,powM,evalTerm,ih]

theorem one_mul (a : M.Num) : M.mul M.one a=a := by
  rw [mul_comm F HV s]
  have he : suc M M.zero=M.one := zero_add F HV s M.one
  rw [← he]
  rw [F.B6,F.B5,zero_add F HV s]

theorem mul_pos (a b : M.Num) (ha : strict M M.zero a) (hb : strict M M.zero b) :
    strict M M.zero (M.mul a b) := by
  have ha1 := suc_le_of_strict F _ _ ha
  unfold suc at ha1
  rw [zero_add F HV s] at ha1
  have hh := mul_mono F HV s M.one a b ha1
  rw [one_mul F HV s] at hh
  exact strict_le_trans F HV s _ _ _ hb hh

theorem mul_strict (a b c : M.Num) (h : strict M a b) (hc : strict M M.zero c) :
    strict M (M.mul a c) (M.mul b c) := by
  obtain ⟨d,hd⟩ := (le_difference F HV s _ _).mp h.1
  have hd0 : strict M M.zero d := ⟨F.B9 _,fun he=>h.2 (by rw [← hd,← he,F.B3])⟩
  rw [← hd,add_mul F HV s]
  have hh := add_strict_left F HV s M.zero (M.mul d c) (M.mul a c) (mul_pos F HV s d c hd0 hc)
  rw [F.B3] at hh
  exact hh

theorem pow_mono (a b : M.Num) (e : Nat) (h : M.le a b) :
    M.le (powM M a e) (powM M b e) := by
  induction e with
  | zero=>exact le_refl F _
  | succ e ih=>
    exact le_trans F HV s _ _ _ (mul_mono F HV s _ _ a ih) (mul_mono_left F HV s _ _ _ h)

theorem pow_positive (a : M.Num) (e : Nat) (h : strict M M.zero a) :
    strict M M.zero (powM M a e) := by
  induction e with
  | zero=>
    refine ⟨F.B9 _,?_⟩
    have he : suc M M.zero=M.one := zero_add F HV s M.one
    exact fun h=>F.B1 M.zero (he.trans h.symm)
  | succ e ih=>exact mul_pos F HV s _ _ ih h

theorem pow_strict (a b : M.Num) (e : Nat) (h : strict M a b) :
    strict M (powM M a (e+1)) (powM M b (e+1)) := by
  have hpos := le_strict_trans F HV s _ _ _ (F.B9 a) h
  change strict M (M.mul (powM M a e) a) (M.mul (powM M b e) b)
  apply le_strict_trans F HV s _ (M.mul (powM M b e) a) _
  · exact mul_mono F HV s _ _ _ (pow_mono F HV s a b e h.1)
  · rw [mul_comm F HV s (powM M b e) a,mul_comm F HV s (powM M b e) b]
    exact mul_strict F HV s a b _ (h) (pow_positive F HV s b e hpos)

theorem pow_add (a : M.Num) (e d : Nat) :
    powM M a (e+d)=M.mul (powM M a e) (powM M a d) := by
  induction d with
  | zero=>
    change powM M a e=M.mul (powM M a e) M.one
    rw [mul_comm F HV s,one_mul F HV s]
  | succ d ih=>
    change M.mul (powM M a (e+d)) a=M.mul (powM M a e) (M.mul (powM M a d) a)
    rw [ih,mul_assoc F HV s]

theorem pow_mul (a : M.Num) (e d : Nat) :
    powM M a (e*d)=powM M (powM M a e) d := by
  induction d with
  | zero=>rfl
  | succ d ih=>
    rw [Nat.mul_succ,pow_add F HV s,ih]
    rfl

theorem pow_exponent_mono (a : M.Num) (e d : Nat) (ha : M.le M.one a) (hed : e≤d) :
    M.le (powM M a e) (powM M a d) := by
  induction d with
  | zero=>
    have hh : e=0 := by omega
    subst e
    exact le_refl F _
  | succ d ih=>
    by_cases hh : e=d+1
    · subst e; exact le_refl F _
    · have hh' := ih (by omega)
      have ht := mul_mono_left F HV s M.one a (powM M a d) ha
      rw [mul_comm F HV s (powM M a d) M.one,one_mul F HV s] at ht
      exact le_trans F HV s _ _ _ hh' ht

theorem pow_cancel_le (a b : M.Num) (d : Nat) (hd : 0<d)
    (h : M.le (powM M a d) (powM M b d)) : M.le a b := by
  rcases F.B10 a b with ha|hb
  · exact ha
  · by_cases he : a=b
    · subst b; exact le_refl F _
    · obtain ⟨e,he'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
      subst d
      have hs := pow_strict F HV s b a e ⟨hb,Ne.symm he⟩
      exact False.elim (hs.2 (F.B7 _ _ hs.1 h))

theorem rational_power_guard (a b : M.Num) (p d q e : Nat) (hd : 0<d)
    (hcross : p*e≤q*d) (hb : M.le M.one b) (h : M.le (powM M a d) (powM M b p)) :
    M.le (powM M a e) (powM M b q) := by
  have hi := pow_mono F HV s _ _ e h
  rw [← pow_mul F HV s,← pow_mul F HV s] at hi
  have hh := le_trans F HV s _ _ _ hi (pow_exponent_mono F HV s b _ _ hb hcross)
  rw [Nat.mul_comm d e,pow_mul F HV s,pow_mul F HV s] at hh
  exact pow_cancel_le F HV s _ _ d hd hh

omit F HV s in
theorem guardPred_monotone (M : Model) (HV : Satisfies M V0.Axiom) (p d q e : Nat)
    (hd : 0<d) (hcross : p*e≤q*d) (n : NEnv M) :
    guardPred M p d n → guardPred M q e n := by
  rintro ⟨A,B,h⟩
  let s : SEnv M := fun i=>if i=0 then A else B
  let F := basic_facts M HV s
  change M.le (n 0) (n 1) ∧ strict M M.zero (n 1) ∧
    M.le (evalTerm M n s (powTerm (.var 2) d)) (evalTerm M n s (powTerm (.var 3) p)) ∧
    Eval M n s (blAt 0 2 0) ∧ Eval M n s (blAt 1 3 1) at h
  obtain ⟨hr,hx,hp,hA,hB⟩ := h
  have hB' := (blAt_semantics M 1 3 1 n s).mp hB
  have hb := bitlength_positive F HV s (n 1) (n 3) B hB' hx
  have hb' := suc_le_of_strict F _ _ hb
  unfold suc at hb'
  rw [zero_add F HV s] at hb'
  rw [powTerm_model,powTerm_model] at hp
  refine ⟨A,B,hr,hx,?_,hA,hB⟩
  change M.le (evalTerm M n s (powTerm (.var 2) e)) (evalTerm M n s (powTerm (.var 3) q))
  rw [powTerm_model,powTerm_model]
  exact rational_power_guard F HV s (n 2) (n 3) p d q e hd hcross hb' hp

omit F HV s in
theorem H_order (M : Model) (HV : Satisfies M V0.Axiom) (m p d q e : Nat)
    (hd : 0<d) (hcross : p*e≤q*d)
    (high : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H m q e)) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H m p d) := by
  apply (H_semantics M m p d).mpr
  have hh := (H_semantics M m q e).mp high
  intro n hg s
  exact hh n (guardPred_monotone M HV p d q e hd hcross n hg) s

end ATGPaperIIIBitGuardModel

#print axioms ATGPaperIIIBitGuardModel.bl_semantics
#print axioms ATGPaperIIIBitGuardModel.one_le_width
#print axioms ATGPaperIIIBitGuardModel.row_zero_one
#print axioms ATGPaperIIIBitGuardModel.row_agree
#print axioms ATGPaperIIIBitGuardModel.bitlength_mono
#print axioms ATGPaperIIIBitGuardModel.bitlength_unique
#print axioms ATGPaperIIIBitGuardModel.bitlength_positive
#print axioms ATGPaperIIIBitGuardModel.blAt_semantics
#print axioms ATGPaperIIIBitGuardModel.powTerm_model
#print axioms ATGPaperIIIBitGuardModel.one_mul
#print axioms ATGPaperIIIBitGuardModel.mul_pos
#print axioms ATGPaperIIIBitGuardModel.mul_strict
#print axioms ATGPaperIIIBitGuardModel.pow_mono
#print axioms ATGPaperIIIBitGuardModel.pow_positive
#print axioms ATGPaperIIIBitGuardModel.pow_strict
#print axioms ATGPaperIIIBitGuardModel.pow_add
#print axioms ATGPaperIIIBitGuardModel.pow_mul
#print axioms ATGPaperIIIBitGuardModel.pow_exponent_mono
#print axioms ATGPaperIIIBitGuardModel.pow_cancel_le
#print axioms ATGPaperIIIBitGuardModel.rational_power_guard
#print axioms ATGPaperIIIBitGuardModel.guardPred_monotone
#print axioms ATGPaperIIIBitGuardModel.H_order
