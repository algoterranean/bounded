import PaperIVSeries1082BinaryFormula

namespace ATG.PaperIVSeries1082
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1080.Candidate ATG.PaperIVSeries1081.Candidate
open ATG.PaperIVSeries1081 (row_divmod)
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
noncomputable section
set_option maxHeartbeats 3000000

def matVal (q : Nat) (M : Matrix (Fin q) (Fin q) F₂) (a b : Nat) : F₂ :=
  if ha:a<q then if hb:b<q then M ⟨a,ha⟩ ⟨b,hb⟩ else 0 else 0

def baseMat (q : Nat) (E X : List Bool) (i : Nat) := (bulkMatrix q E)^binPrefix X i
def leftSq (q : Nat) (E : List Bool) := matrixOf q (fun a k=>a=0∧left E k)
def rightSq (q : Nat) (E : List Bool) := matrixOf q (fun k z=>z=0∧right E q k)

def factorL (q l : Nat) (E X : List Bool) (i r : Nat) : Matrix (Fin q) (Fin q) F₂ :=
  if i=l then if r=1 then leftSq q E else leftSq q E*baseMat q E X l
  else if r=1 then baseMat q E X i else baseMat q E X i*baseMat q E X i

def factorR (q l : Nat) (E X : List Bool) (i r : Nat) : Matrix (Fin q) (Fin q) F₂ :=
  if i=l then if r=1 then baseMat q E X l else rightSq q E
  else if r=1 then baseMat q E X i else bulkMatrix q E

def cellVal (q l : Nat) (E X : List Bool) (i r a b k : Nat) : F₂ :=
  if r=0 then matVal q (baseMat q E X i) a b
  else ∑ j∈Finset.range k,matVal q (factorL q l E X i r) a j*
    matVal q (factorR q l E X i r) j b

def binPack (q l : Nat) (E X : List Bool) : List Bool :=
  mark (List.ofFn fun z : Fin ((3*l+3)*sqArea q)=>
    let r:=z.val/sqArea q
    let a:=(z.val%sqArea q)/(q+1)/q
    let b:=(z.val%sqArea q)/(q+1)%q
    let k:=z.val%(q+1)
    decide (cellVal q l E X (r/3) (r%3) a b k=1))

theorem binPack_length (q l : Nat) (E X : List Bool) :
    (binPack q l E X).length=(3*l+3)*sqArea q+1 := by
  simp [binPack,mark]

theorem binPack_mark (q l : Nat) (E X : List Bool) :
    bitAt (binPack q l E X) ((3*l+3)*sqArea q) := by
  simp [binPack,mark,bitAt,List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem row_bound (q a b k : Nat) (ha:a<q) (hb:b<q) (hk:k≤q) :
    (a*q+b)*(q+1)+k<sqArea q := by
  have h:=Nat.mul_le_mul_right q (by omega : a+1≤q)
  rw [Nat.add_mul,one_mul] at h
  have h2:=Nat.mul_le_mul_right (q+1) (by omega : a*q+b+1≤q*q)
  rw [Nat.add_mul,one_mul] at h2
  unfold sqArea;omega

theorem binPack_read (q l : Nat) (E X : List Bool) (i r a b k : Nat)
    (hi:i≤l) (hr:r<3) (ha:a<q) (hb:b<q) (hk:k≤q) :
    pbit (binPack q l E X) q (3*i+r) a b k↔cellVal q l E X i r a b k=1 := by
  have hq : 0<q:=by omega
  have hsq : 0<sqArea q:=by unfold sqArea;positivity
  have hsmall := row_bound q a b k ha hb hk
  have hbig:=Nat.mul_le_mul_right (sqArea q) (by omega : 3*i+r+1≤3*l+3)
  rw [Nat.add_mul,one_mul] at hbig
  have haddr:slot q (3*i+r) a b k<(3*l+3)*sqArea q:=by unfold slot;omega
  unfold pbit binPack bitAt mark
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [List.length_ofFn];exact haddr),
    List.getElem?_ofFn]
  simp only [haddr,dif_pos,Option.getD_some,decide_eq_true_eq]
  have haddrEq : slot q (3*i+r) a b k=(3*i+r)*sqArea q+((a*q+b)*(q+1)+k):=by unfold slot;omega
  rw [haddrEq,(row_divmod (3*i+r) (sqArea q) _ hsq hsmall).1,
    (row_divmod (3*i+r) (sqArea q) _ hsq hsmall).2,
    (row_divmod (a*q+b) (q+1) k (by omega) (by omega)).1,
    (row_divmod a q b hq hb).1,(row_divmod a q b hq hb).2]
  have hmod : ((3*i+r)*sqArea q+((a*q+b)*(q+1)+k))%(q+1)=k := by
    unfold sqArea
    rw [←mul_assoc,←Nat.add_assoc,←Nat.add_mul, (row_divmod _ _ _ (by omega) (by omega)).2]
  rw [hmod,show 3*i+r=i*3+r by omega,(row_divmod i 3 r (by decide) hr).1,
    (row_divmod i 3 r (by decide) hr).2]

theorem matVal_in (q : Nat) (M : Matrix (Fin q) (Fin q) F₂) (a b : Fin q) :
    matVal q M a.val b.val=M a b := by simp [matVal,a.isLt,b.isLt]

theorem cellProduct (q l : Nat) (E X : List Bool) (i r a b : Nat)
    (hr:r≠0) (ha:a<q) (hb:b<q) :
    cellVal q l E X i r a b q =
      (factorL q l E X i r*factorR q l E X i r) ⟨a,ha⟩ ⟨b,hb⟩ := by
  unfold cellVal
  rw [if_neg hr,Matrix.mul_apply]
  rw [←Fin.sum_univ_eq_sum_range (fun k:Nat=>matVal q (factorL q l E X i r) a k*
    matVal q (factorR q l E X i r) k b) q]
  apply Finset.sum_congr rfl
  intro k _
  simp [matVal,ha,hb,k.isLt]

theorem packed_A (q l : Nat) (E X : List Bool) (i : Nat) (hi:i≤l) (a b : Fin q) :
    A (binPack q l E X) q i a.val b.val↔baseMat q E X i a b=1 := by
  unfold A output
  rw [show 3*i=3*i+0 by omega,binPack_read _ _ _ _ _ _ _ _ _ hi (by decide) a.isLt b.isLt (le_refl _)]
  simp [cellVal,matVal,a.isLt,b.isLt]

theorem packed_product (q l : Nat) (E X : List Bool) (i r : Nat)
    (hi:i≤l) (hr:r<3) (hr0:r≠0) (a b : Fin q) :
    output (binPack q l E X) q (3*i+r) a.val b.val↔
      (factorL q l E X i r*factorR q l E X i r) a b=1 := by
  unfold output
  rw [binPack_read _ _ _ _ _ _ _ _ _ hi hr a.isLt b.isLt (le_refl _),
    cellProduct _ _ _ _ _ _ _ _ hr0 a.isLt b.isLt]

theorem packed_localMul (q l : Nat) (E X : List Bool) (i r : Nat)
    (hi:i≤l) (hr:r<3) (hr0:r≠0) (U V : Nat→Nat→Prop)
    (hu:∀ a<q,∀ k<q,U a k↔matVal q (factorL q l E X i r) a k=1)
    (hv:∀ k<q,∀ b<q,V k b↔matVal q (factorR q l E X i r) k b=1) :
    localMul q (3*i+r) (binPack q l E X) U V := by
  intro a ha b hb
  constructor
  · rw [binPack_read _ _ _ _ _ _ _ _ _ hi hr ha hb (Nat.zero_le _)]
    simp [cellVal,hr0]
  · intro k hk
    rw [binPack_read _ _ _ _ _ _ _ _ _ hi hr ha hb (by omega),
      binPack_read _ _ _ _ _ _ _ _ _ hi hr ha hb (by omega),hu a ha k hk,hv k hk b hb]
    rw [←fieldBit_eq_one (Xor _ _),fieldBit_xor,fieldBit_and]
    simp only [fieldBit_of_one,cellVal,hr0,if_false,Finset.sum_range_succ]

/-- Every actual packed candidate gives a polynomial-length complete
certificate, for every dense code (not just the special cycle). -/
theorem binary_pack_complete (q l b : Nat) (E X : List Bool)
    (hv : cvalid q E) (hx : X.length=l+1) (hm : bitAt X l) (hb : b≤1)
    (hout : stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) (binPrefix X l)=(b:F₂)) :
    binLocal q l b E X (binPack q l E X) := by
  have hq:=hv.1
  let W:=binPack q l E X
  refine ⟨hv,hx,hm,binPack_length _ _ _ _,binPack_mark _ _ _ _,hb,?_,?_,?_,?_,?_⟩
  · intro a ha z hz
    rw [packed_A q l E X 0 (Nat.zero_le _) ⟨a,ha⟩ ⟨z,hz⟩]
    unfold baseMat
    rw [binPrefix,pow_zero,Matrix.one_apply]
    by_cases h:a=z
    · subst z;simp
    · have he : (⟨a,ha⟩:Fin q)≠⟨z,hz⟩:=fun hh=>h (congrArg Fin.val hh)
      simp [he,h]
  · intro i hi
    have hil : i≤l:=by omega
    have hne : i≠l:=by omega
    refine ⟨?_,?_,?_⟩
    · apply packed_localMul _ _ _ _ _ 1 hil (by decide) (by decide)
      all_goals
        intro a ha k hk
        rw [packed_A q l E X i hil ⟨a,ha⟩ ⟨k,hk⟩]
        simp [factorL,factorR,hne,matVal,ha,hk]
    · apply packed_localMul _ _ _ _ _ 2 hil (by decide) (by decide)
      · intro a ha k hk
        unfold Sq
        rw [packed_product q l E X i 1 hil (by decide) (by decide) ⟨a,ha⟩ ⟨k,hk⟩]
        simp [factorL,factorR,hne,matVal,ha,hk]
      · intro k hk z hz
        simp [factorR,hne,matVal,hk,hz,bulkMatrix,fieldBit_eq_one]
    · intro a ha z hz
      rw [packed_A q l E X (i+1) (by omega) ⟨a,ha⟩ ⟨z,hz⟩]
      unfold BM Sq
      rw [packed_product q l E X i 2 hil (by decide) (by decide) ⟨a,ha⟩ ⟨z,hz⟩,
        packed_product q l E X i 1 hil (by decide) (by decide) ⟨a,ha⟩ ⟨z,hz⟩]
      simp only [factorL,factorR,hne,if_false,if_true,show (2:Nat)≠1 by decide,baseMat,binPrefix]
      by_cases h:bitAt X i
      · simp only [h,if_true,true_and,not_true_eq_false,false_and,or_false]
        rw [←pow_add,←pow_succ]
        rw [show 2*binPrefix X i+1=binPrefix X i+binPrefix X i+1 by omega]
      · simp only [h,if_false,false_and,not_false_eq_true,true_and,false_or,Nat.add_zero]
        rw [←pow_add]
        rw [show 2*binPrefix X i=binPrefix X i+binPrefix X i by omega]
  · apply packed_localMul _ _ _ _ _ 1 (le_refl _) (by decide) (by decide)
    · intro a ha k hk
      simp [factorL,matVal,ha,hk,leftSq,matrixOf,fieldBit_eq_one]
    · intro a ha k hk
      rw [packed_A q l E X l (le_refl _) ⟨a,ha⟩ ⟨k,hk⟩]
      simp [factorR,matVal,ha,hk]
  · apply packed_localMul _ _ _ _ _ 2 (le_refl _) (by decide) (by decide)
    · intro a ha k hk
      rw [packed_product q l E X l 1 (le_refl _) (by decide) (by decide) ⟨a,ha⟩ ⟨k,hk⟩]
      simp [factorL,factorR,matVal,ha,hk]
    · intro a ha k hk
      simp [factorR,matVal,ha,hk,rightSq,matrixOf,fieldBit_eq_one]
  · let z : Fin q:=⟨0,hq⟩
    rw [packed_product q l E X l 2 (le_refl _) (by decide) (by decide) z z]
    simp only [factorL,factorR,if_true,show (2:Nat)≠1 by decide,if_false]
    have hleft (j : Fin q) : (leftSq q E*baseMat q E X l) z j =
        (leftMatrix q E*(bulkMatrix q E)^binPrefix X l) 0 j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      change fieldBit (0=0∧left E k.val)*_ = fieldBit (left E k.val)*_
      simp [baseMat]
    have he : (leftSq q E*baseMat q E X l*rightSq q E) z z=
        stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) (binPrefix X l) := by
      unfold stationary
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [hleft j]
      congr 1
      change fieldBit (0=0∧right E q j.val)=_
      simp [rightMatrix]
    rw [he,hout]
    have hh:b=0∨b=1:=by omega
    rcases hh with rfl|rfl <;> decide

theorem literal_binary_pack_complete (q l b : Nat) (E X : List Bool)
    (hv : cvalid q E) (hx : X.length=l+1) (hm : bitAt X l) (hb : b≤1)
    (hout : stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) (binPrefix X l)=(b:F₂)) :
    Eval PaperI.NativeFormula.listModel (numEnv q l b) (binStrEnv E X (binPack q l E X)) binTraceF := by
  exact (binary_trace_exact _ _ _ _ _ _).mpr (binary_pack_complete _ _ _ _ _ hv hx hm hb hout)

end
end ATG.PaperIVSeries1082
