import GuardedActualProofEnumeration

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula ATGPaperIIINativeScanFormula
noncomputable section

def numeralCode : Nat→Nat
  | 0=>godelTerm .zero
  | n+1=>tag2 3 (numeralCode n) (godelTerm .one)

theorem numeralCode_exact (n : Nat) : numeralCode n=godelTerm (natTerm n) := by
  induction n <;> simp_all [numeralCode,natTerm,godelTerm]

theorem numeralCode_prim : Primrec numeralCode := by
  let f : Unit→Nat→Nat := fun _ n=>numeralCode n
  have h:=Primrec.nat_rec (Primrec.const (godelTerm NTerm.zero) : Primrec (fun _ : Unit=>godelTerm NTerm.zero))
    ((tag2_prim 3).comp (Primrec.snd.comp Primrec.snd) (Primrec.const (godelTerm NTerm.one))).to₂
  apply (h.comp (Primrec.const ()) Primrec.id).of_eq
  intro n
  induction n <;> simp_all [numeralCode]

theorem natPow_prim : Primrec₂ (fun a b : Nat=>a^b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem log2_prim : Primrec Nat.log2 := by
  have h : PrimrecRel (fun (a b : Nat)=>2^b≤a) :=
    Primrec.nat_le.comp (natPow_prim.comp (Primrec.const 2) Primrec.snd) Primrec.fst
  apply (Primrec.nat_findGreatest Primrec.id h).of_eq
  intro a
  by_cases ha : a=0
  · subst a; rfl
  · have hh:2^(a.log2)≤a ∧ a<2^(a.log2+1):=(Nat.log2_eq_iff ha).mp rfl
    apply Nat.le_antisymm
    · by_contra hnot
      have hgt : a.log2+1≤Nat.findGreatest (fun b=>2^b≤a) a := Nat.lt_of_not_ge hnot
      have hg := Nat.findGreatest_spec (P:=fun b=>2^b≤a) (Nat.log2_le_self a) hh.1
      exact (Nat.not_le_of_lt hh.2) ((Nat.pow_le_pow_right (by decide : 0<2) hgt).trans hg)
    · exact Nat.le_findGreatest (Nat.log2_le_self a) hh.1

theorem width_prim : Primrec PaperI.Native.width :=
  Primrec.succ.comp (log2_prim.comp Primrec.succ)

theorem beBits_prim : Primrec₂ beBits := by
  let f : Unit→Nat×Nat→List Bool := fun _ p=>beBits p.1 p.2
  let child : Nat×Nat→Nat×Nat := fun p=>(p.1-1,if 2^(p.1-1)≤p.2 then p.2-2^(p.1-1) else p.2)
  let next : Nat×Nat→List (Nat×Nat) := fun p=>if p.1=0 then [] else [child p]
  let step : (Nat×Nat)×List (List Bool)→Option (List Bool) := fun z=>
    some (if z.1.1=0 then [] else decide (2^(z.1.1-1)≤z.1.2)::z.2.getD 0 [])
  have hc : Primrec child := by
    have hd : Primrec (fun p : Nat×Nat=>p.1-1) := Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
    have hp := natPow_prim.comp (Primrec.const 2) hd
    exact hd.pair (Primrec.ite (Primrec.nat_le.comp hp Primrec.snd)
      (Primrec.nat_sub.comp Primrec.snd hp) Primrec.snd)
  have hn : Primrec next := Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (Primrec.const []) (Primrec.list_cons.comp hc (Primrec.const []))
  have hs : Primrec step := by
    have hp : Primrec (fun z : (Nat×Nat)×List (List Bool)=>2^(z.1.1-1)) := natPow_prim.comp (Primrec.const 2) (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))
    exact Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
      (Primrec.const []) (Primrec.list_cons.comp (Primrec.nat_le.comp hp (Primrec.snd.comp Primrec.fst)).decide
        ((Primrec.list_getD []).comp Primrec.snd (Primrec.const 0))))
  have h : Primrec₂ f := by
    apply Primrec.nat_omega_rec f (m:=fun _ p=>p.1) (l:=fun _ p=>next p) (g:=fun _ z=>step z)
    · exact (Primrec.fst.comp Primrec.snd).to₂
    · exact (hn.comp Primrec.snd).to₂
    · exact (hs.comp Primrec.snd).to₂
    · intro u p p' hmem
      simp [next] at hmem
      obtain ⟨hn,hp⟩:=hmem
      subst p'
      simp [child];omega
    · intro u p
      rcases p with ⟨b,x⟩
      cases b <;> simp [f,next,step,child,beBits]
  exact h.comp (Primrec.const ()) (Primrec.fst.pair Primrec.snd)

theorem listCodec_bits_flat (b k : Nat) (L : List (List Bool)) (h : L.length=k) :
    (listCodec (bitsCodec b) k).encode L=L.flatten := by
  induction L generalizing k with
  | nil=>subst k;rfl
  | cons a as ih =>
    cases k with
    | zero=>simp at h
    | succ k=>
      simp only [List.length_cons,Nat.succ.injEq] at h
      change a++(listCodec (bitsCodec b) k).encode as=a++as.flatten
      rw [ih k h]

theorem rankRaw_flat (m : Nat) :
    rankRaw m=(List.range (q m+2)).flatMap (beBits (PaperI.Native.width (q m))) := by
  unfold rankRaw
  rw [listCodec_bits_flat _ _ _ (by simp [rankRows])]
  unfold rankRows
  induction List.range (q m+2) with
  | nil=>rfl
  | cons a as ih=>simp [ih]

theorem rankRaw_prim : Primrec rankRaw := by
  have hq : Primrec q := Primrec.nat_mul.comp (Primrec.const 24) Primrec.id
  have hw := width_prim.comp hq
  have hr := Primrec.list_range.comp (Primrec.nat_add.comp hq (Primrec.const 2))
  apply (Primrec.list_flatMap hr (beBits_prim.comp (hw.comp Primrec.fst) Primrec.snd).to₂).of_eq
  exact fun m=>(rankRaw_flat m).symm

theorem rankSize_prim : Primrec rankSize := by
  have hq : Primrec q := Primrec.nat_mul.comp (Primrec.const 24) Primrec.id
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp hq (Primrec.const 2)) (width_prim.comp hq)

theorem trueIndices_prim : Primrec trueIndices := by
  let hp : List Bool→Nat→Prop := fun w j=>w.getD j false=true
  have h : PrimrecRel hp := Primrec.eq.comp (Primrec.list_getD false) (Primrec.const true)
  have ht : Primrec (fun w : List Bool=>(List.range w.length).filterMap (fun j=>if w.getD j false then some j else none)) :=
    Primrec.listFilterMap (Primrec.list_range.comp Primrec.list_length)
      (Primrec.ite h (Primrec.option_some.comp Primrec.snd) (Primrec.const none))
  apply ht.of_eq
  intro w
  unfold trueIndices
  induction List.range w.length with
  | nil=>rfl
  | cons a as ih=>
    rw [List.filterMap_cons,List.filter_cons]
    cases h:w.getD a false <;> simp only [h,Bool.false_eq_true,if_false,if_true,Option.toList, List.nil_append,ih] <;> rfl

def fixedOneCode (L : List Nat) (u : Nat) : Nat :=
  L.foldr (fun j a=>tag2 8 (tag2 2 u (numeralCode j)) a) (godelBound .falsum)

theorem fixedOneCode_prim : Primrec₂ fixedOneCode := by
  exact Primrec.list_foldr Primrec.fst (Primrec.const (godelBound .falsum))
    ((tag2_prim 8).comp ((tag2_prim 2).comp (Primrec.snd.comp Primrec.fst)
      (numeralCode_prim.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)).to₂

theorem fixedOneCode_exact (L : List Nat) (u : E) (d : Nat) :
    fixedOneCode L (godelTerm (u d))=godelBound (fixedOne L u d) := by
  induction L <;> simp_all [fixedOneCode,fixedOne,godelBound,PaperI.NativeFormula.or,eq,numeral,numeralCode_exact]

#print axioms numeralCode_prim
#print axioms log2_prim
#print axioms rankRaw_prim
#print axioms rankSize_prim
#print axioms trueIndices_prim
#print axioms fixedOneCode_prim
#print axioms fixedOneCode_exact
end
end ATG.GuardedResourcePrograms
