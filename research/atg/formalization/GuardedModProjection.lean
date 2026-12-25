import GuardedPurePrograms
import PaperIIINativeOnly

/-! Standard exact projection of a guarded native modular scan. The
actual packed witness is constructed by the fixed legal scanner, and
the final residue array is read at actual chronological checkpoints.
No complete counting primitive is used in this projection. -/
namespace ATG.GuardedPureMod
open ATG.GuardedResourcePrograms ATG.GuardedGateCompiler
open ATG.CoordinateResourcePrograms ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.TwoSorted ATG.BoundedSelectorEval
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIITrace ATGPaperIIIModSyntax ATGPaperIIIModNative
open ATGPaperIIINativeScanFormula ATGPaperIIINativeOnly
noncomputable section

def checkpointN (m j a r x : Nat) :=
  rankSize m + T j*strideN m x r + 24*a

theorem guarded_packed_eq (m r x H : Nat) (X : Bits) (hm : 0<m)
    (hr : r≤x) (hH : 1+24*r≤H) :
    guardedWord (markedCode m) H (1+24*r) (mark (host X x)) =
      packedFromRaw (rawFromPrefix (concretePrefix m r X hm)) x := by
  let P := rawFromPrefix (concretePrefix m r X hm)
  have h1 := rowsFromRaw_checked P hm x hr
  have h2 : checkRows .search (some (modCode m)) (host X x) (1+24*r)
      (makeChain (step .search (some (modCode m)) (host X x))
        (initial .search (some (modCode m)) (1+24*r)) (1+24*r))=true :=
    (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  simp only [guardedWord,hH,if_true,modCode_valid m hm,unmark_mark]
  unfold ATG.GuardedPrefixTruthTable.actualWord packedFromRaw
  change packTrace .search (mq m) (host X x).length (1+24*r) (rankRows (mq m)) _ =
    packTrace .search (mq m) (host X x).length (1+24*r) (rankRows (mq m)) _
  rw [checkRows_unique h2 h1]
  rfl

theorem checkpoint_row (m r x j a : Nat) (Z : Bits)
    (hj : j≤r) (ha : a<m) :
    RowFlagN m x r Z (T j) (24*a) ↔ bitAt Z (j*m+a) := by
  unfold RowFlagN StateFlagN T base
  constructor
  · intro h
    rcases h with (h0|hstate)|hfields
    · omega
    · obtain ⟨u,hu,k,hk,v,hv,hk0,hte,hce,hbit⟩ := hstate
      have hk' : k=0 := by omega
      have hu' : u=j := by omega
      have hv' : v=a := by omega
      subst k u v
      rcases hbit with h|h
      · exact h.2
      · omega
    · rcases hfields with hinput|hleft|hright|hout <;> simp only [q,N] at * <;> omega
  · intro h
    exact Or.inl (Or.inr ⟨j,hj,0,by omega,a,ha,Or.inr rfl,by omega,by omega,Or.inl ⟨by omega,h⟩⟩)

/-- Rectangle coordinates are uniquely determined by actual finite
    stride, not selected by a semantic witness. -/
theorem rect_uniqueN {s t u c v : Nat} (hc : c<s) (hv : v<s)
    (he : t*s+c=u*s+v) : t=u ∧ c=v := by
  have hs : 0<s := by omega
  have h₁ : (t*s+c)/s=t := by
    rw [Nat.mul_comm t s,Nat.mul_add_div hs,Nat.div_eq_of_lt hc,Nat.add_zero]
  have h₂ : (u*s+v)/s=u := by
    rw [Nat.mul_comm u s,Nat.mul_add_div hs,Nat.div_eq_of_lt hv,Nat.add_zero]
  have ht : t=u := h₁.symm.trans ((congrArg (fun z:Nat=>z/s) he).trans h₂)
  subst u
  exact ⟨rfl,by omega⟩

theorem nativeLocal_checkpoint {m r x : Nat} {Z Y : Bits}
    (hY : NativeLocal m x r Z Y) (j a : Nat) (hj : j≤r) (ha : a<m) :
    bitAt Y (checkpointN m j a r x) ↔ bitAt Z (j*m+a) := by
  let s := strideN m x r
  have hc : 24*a<s := by
    dsimp [s,strideN,base,q,N]; omega
  have ht : T j≤T r := by unfold T; omega
  have hl : checkpointN m j a r x < totalN m x r := by
    unfold checkpointN totalN
    change rankSize m + T j*s + 24*a < rankSize m+(T r+1)*s
    have hh := Nat.mul_le_mul_right s ht
    rw [Nat.add_mul,one_mul]
    have hh' : T j*s+24*a < T r*s+s := Nat.add_lt_add_of_le_of_lt hh hc
    simpa only [Nat.add_assoc] using Nat.add_lt_add_left hh' (rankSize m)
  have hA := hY.2 (checkpointN m j a r x) (by omega)
  rw [hA]
  constructor
  · rintro (h|h|⟨t,htt,c,hcc,he,hrow⟩)
    · omega
    · have hm := (List.mem_filter.mp h).1
      rw [List.mem_range,rankRaw_length] at hm
      unfold checkpointN at hm
      omega
    · have he' : T j*s+24*a = t*s+c := by
        unfold checkpointN at he
        dsimp [s] at *
        omega
      obtain ⟨ht',hc'⟩ := rect_uniqueN hc hcc he'
      rw [←ht',←hc'] at hrow
      exact (checkpoint_row m r x j a Z hj ha).mp hrow
  · intro h
    exact Or.inr (Or.inr ⟨T j,ht,24*a,hc,by unfold checkpointN; omega,
      (checkpoint_row m r x j a Z hj ha).mpr h⟩)

theorem guarded_checkpoint {m r x H : Nat} {X : Bits} (hm : 0<m)
    (hr : r≤x) (hH : 1+24*r≤H) (j a : Nat) (hj : j≤r) (ha : a<m) :
    bitAt (guardedWord (markedCode m) H (1+24*r) (mark (host X x))) (checkpointN m j a r x) ↔
      bitAt (primeWord m r X) (j*m+a) := by
  rw [guarded_packed_eq m r x H X hm hr hH]
  let P := concretePrefix m r X hm
  have hz : ∀ i : Fin (r+1),∀ z<m,bitAt (ATGPaperIIIModSyntax.rowWord P) (i.val*m+z) ↔
      (P.row i).val=z := fun i z hz=>rowWord_bit P hm i z hz
  have hy := packed_NativeLocal P hz hm x hr
  unfold primeWord
  rw [dif_pos hm]
  exact nativeLocal_checkpoint hy j a hj ha

#print axioms guarded_packed_eq
#print axioms checkpoint_row
#print axioms rect_uniqueN
#print axioms nativeLocal_checkpoint
#print axioms guarded_checkpoint
end
end ATG.GuardedPureMod
