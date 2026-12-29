import RawRoster2450
import RecipeRoster2450
import NativeConflict2449

/-! Actual unfiltered physical triple roster. Every triple in the exact
bounded advice menus is present. The mixed-radix cube may contain extra
rows; these cannot create a false physical conflict because the native
checker and actual raw witness verifier examine the complete row. -/
namespace ATG.PaperII.TripleRoster2450
open ATG.AdviceNative2431 ATG.AdviceNative2431.RawRoster2450
open ATG.PaperII.RecipeRoster2450 ATG.PaperII.BatchNativeConflict2449
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut
open ATG.C2438 ATG.C2430 ATG.PaperII.FormedConcat2445
open ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMWordCompFull
open ATG.PaperII.BatchModel
open PaperI.Native Filter
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def pack3Marked : Term 3 :=
  appendT (appendT (appendT (frameT (.var 0)) (frameT (.var 1))) (frameT (.var 2)))
    (onesT (cClock 4))

def pack3 : Term 3 := lowT (ms pack3Marked one) pack3Marked

theorem pack3Marked_exact (x : Args 3) :
    evalTerm pack3Marked x = markNum (tripleWord ((x 0).bits,(x 1).bits,(x 2).bits)) := by
  have h0 : evalTerm (frameT (.var 0)) x = markNum (frameWord (x 0).bits) := frameT_exact _ _
  have h1 : evalTerm (frameT (.var 1)) x = markNum (frameWord (x 1).bits) := frameT_exact _ _
  have h2 : evalTerm (frameT (.var 2)) x = markNum (frameWord (x 2).bits) := frameT_exact _ _
  have h01:=appendT_exact _ _ x _ _ h0 h1
  have h012:=appendT_exact _ _ x _ _ h01 h2
  have h4 : evalTerm (onesT (cClock 4)) x = markNum (List.replicate 4 true) := by
    rw [onesT_exact,cClock_exact]
  have h:=appendT_exact _ _ x _ _ h012 h4
  unfold pack3Marked tripleWord
  rw [conePack_frames]
  simpa [List.append_assoc] using h

theorem pack3_bits (x : Args 3) :
    (evalTerm pack3 x).bits = tripleWord ((x 0).bits,(x 1).bits,(x 2).bits) := by
  have h:=pack3Marked_exact x
  unfold pack3
  rw [lowT_exact]
  change ((evalTerm pack3Marked x)%2^((evalTerm pack3Marked x)/2).size).bits=_
  rw [h,markClock,markLow]
  apply decode_canon_bits
  unfold tripleWord
  exact PaperI.AdviceGrant.marked_canon _

def family (r s t : FlatRecipe) : Fin 3→FlatRecipe := ![r,s,t]
def combined (r s t : FlatRecipe) : FlatRecipe :=
  combineFlat (.compose pack3) (family r s t)

def rowDigits (r s t : FlatRecipe) (m i : Nat) : Fin (combined r s t).n→Nat :=
  fun j=>i/(flatBase (combined r s t) m)^j.val%(flatBase (combined r s t) m)

def childValue (r s t : FlatRecipe) (m i : Nat) (j : Fin 3) : Nat :=
  evalFlat (family r s t j) m
    (fun k=>rowDigits r s t m i (slotEquiv (family r s t) ⟨j,k⟩))

def tripleAt (r s t : FlatRecipe) (m i : Nat) : Raw × Raw × Raw :=
  ((childValue r s t m i 0).bits,(childValue r s t m i 1).bits,(childValue r s t m i 2).bits)

def fullTriples (r s t : FlatRecipe) (m : Nat) : List (Raw×Raw×Raw) :=
  (List.range (flatCount (combined r s t) m)).map (tripleAt r s t m)

theorem combined_row_bits (r s t : FlatRecipe) (m i : Nat) :
    (evalTerm (flatRowTerm (combined r s t)) ![i,seed m]).bits =
      tripleWord (tripleAt r s t m i) := by
  rw [flatRowTerm_exact]
  change (evalFlat (combined r s t) m (rowDigits r s t m i)).bits=_
  let a : (j : Fin 3)→Fin (family r s t j).n→Seq :=
    fun j k _=>rowDigits r s t m i (slotEquiv (family r s t) ⟨j,k⟩)
  have ha : (fun k=>combineAdvice (family r s t) a k m)=rowDigits r s t m i := by
    funext k
    unfold combineAdvice a
    have hk : (slotEquiv (family r s t)) ⟨((slotEquiv (family r s t)).symm k).1,
      ((slotEquiv (family r s t)).symm k).2⟩=k := by simp
    rw [hk]
  rw [←ha]
  unfold combined
  exact (congrArg Nat.bits (combineFlat_exact (.compose pack3) (family r s t) a m)).trans (pack3_bits _)

theorem rawRoster_triples (r s t : FlatRecipe) (m : Nat) :
    RawRoster2450.rawRoster (combined r s t) m=(fullTriples r s t m).map tripleWord := by
  unfold RawRoster2450.rawRoster fullTriples
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  unfold rawRow
  rw [if_pos (List.mem_range.mp hi)]
  exact combined_row_bits r s t m i

theorem fullTriples_covers (r s t : FlatRecipe) (m : Nat)
    (a : List Nat) (b : List Nat) (d : List Nat)
    (ha : admissible m (rawFlatRecipe r).exponents a)
    (hb : admissible m (rawFlatRecipe s).exponents b)
    (hd : admissible m (rawFlatRecipe t).exponents d) :
    ((rawFlatRecipe r).eval m a,(rawFlatRecipe s).eval m b,(rawFlatRecipe t).eval m d)∈
      fullTriples r s t m := by
  let L : Fin 3→List Nat := ![a,b,d]
  let u : (j:Fin 3)→Fin (family r s t j).n→Seq :=
    fun j k _=>(L j).getD k.val 0
  have hu : ∀ j k q,u j k q≤(m+2)^((family r s t j).exp k) := by
    intro j
    fin_cases j
    · exact fun k _=>admissible_bound_at m r.n r.exp a ha k
    · exact fun k _=>admissible_bound_at m s.n s.exp b hb k
    · exact fun k _=>admissible_bound_at m t.n t.exp d hd k
  let x : Fin (combined r s t).n→Nat := fun j=>combineAdvice (family r s t) u j m
  have hx : ∀ j,x j≤(m+2)^((combined r s t).exp j) := by
    intro j
    exact (hu ((slotEquiv (family r s t)).symm j).1 ((slotEquiv (family r s t)).symm j).2 m)
  let B:=flatBase (combined r s t) m
  have hB:0<B:=Nat.zero_lt_succ _
  have hsmall:∀ j,x j<B:=by
    intro j
    apply Nat.lt_succ_of_le
    exact (hx j).trans (Nat.pow_le_pow_right (by omega)
      (Finset.single_le_sum (f:=(combined r s t).exp) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)))
  obtain ⟨i,hi,hdi⟩:=allDigits B hB x hsmall
  have hchild (j:Fin 3) : childValue r s t m i j=evalFlat (family r s t j) m (fun k=>u j k m) := by
    unfold childValue
    congr 1
    funext k
    change i/B^((slotEquiv (family r s t) ⟨j,k⟩).val)%B=u j k m
    rw [hdi]
    unfold x combineAdvice
    rw [Equiv.symm_apply_apply]
  apply List.mem_map.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  unfold tripleAt
  rw [hchild 0,hchild 1,hchild 2]
  rfl

theorem raw_triples_subset (r s t : FlatRecipe) (m : Nat) :
    triples (rawFlatRecipe r) (rawFlatRecipe s) (rawFlatRecipe t) m ⊆ fullTriples r s t m := by
  intro row h
  unfold triples at h
  obtain ⟨F,hF,h⟩:=List.mem_flatMap.mp h
  obtain ⟨C,hC,h⟩:=List.mem_flatMap.mp h
  obtain ⟨W,hW,rfl⟩:=List.mem_map.mp h
  unfold images at hF hC hW
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hF
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hC
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hW
  exact fullTriples_covers r s t m a b d ((menu_iff _ _ _).mp ha)
    ((menu_iff _ _ _).mp hb) ((menu_iff _ _ _).mp hd)

/-- Physical selection input WRep for the actual native conflict scan.
The list includes every admissible raw triple and may contain extra
actual (not invented) evaluations in the mixed-radix cube. -/
theorem native_selectionInput (r s t : FlatRecipe) :
    ∃ f : Word→Word, WRep f ∧ ∀ m,
      f (List.replicate m true)=selectionInput m (fullTriples r s t m) := by
  obtain ⟨f,hf,he⟩:=native_raw_roster (combined r s t)
  refine ⟨fun w=>pairRaw w (f w),PCMPairFull.pair _ _ PCMIdentity.identity_rep hf,fun m=>?_⟩
  change pairRaw (List.replicate m true) (f (List.replicate m true))=_
  rw [he,rawRoster_triples]
  rfl

#print axioms pack3_bits
#print axioms combined_row_bits
#print axioms rawRoster_triples
#print axioms fullTriples_covers
#print axioms raw_triples_subset
#print axioms native_selectionInput
end
end ATG.PaperII.TripleRoster2450
