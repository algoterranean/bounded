import NativeRoster2450
import FormedRoster

/-! Literal formed and native serialization of unfiltered raw word
rosters. Used only in the conflict scan, not as the BRCP query generator.
This roster intentionally preserves all malformed row outputs. -/
namespace ATG.AdviceNative2431.RawRoster2450
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVCut
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration
open ATG.C2438 ATG.C2430 G2436 ATG.PaperII.FormedConcat2445 ATG.PaperII
open ATG.PaperII.NativeRoster2450 ATG.PaperII.PCMKernelClosure
open ATG.PaperII.PCMWordCompFull ATG.PaperII.ForwardActual2442 ATG.PaperII.ForwardStages2442
open ATG.PaperII.BatchRuntime2443
open PaperI.Native
open PCMEnum (Routine)
open PCMClocked (searchValue)
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def rawRowTerm (r : FlatRecipe) : Term 2 :=
  chooseT (leT (succ (.var 0)) (flatCountTerm r)) (flatRowTerm r) one

def rawRow (r : FlatRecipe) (m i : Nat) : Nat :=
  if i<flatCount r m then evalTerm (flatRowTerm r) ![i,seed m] else 1

theorem rawRow_exact (r : FlatRecipe) (m i : Nat) :
    evalTerm (rawRowTerm r) ![i,seed m] = rawRow r m i := by
  unfold rawRowTerm rawRow
  rw [chooseT_value]
  have he:evalTerm (leT (succ (.var 0)) (flatCountTerm r)) ![i,seed m]=(if i<flatCount r m then 1 else 0):=by
    change evalCode leCode _=_
    rw [eval_vec2,le_exact,flatCountTerm_exact]
    rfl
  rw [he]
  change (if (if i<flatCount r m then 1 else 0)=0 then 1 else _) = _
  split <;> simp_all
theorem rawRow_size (r:FlatRecipe):∃ d,∀ m i,(rawRow r m i).size≤(m+2)^d:=by
  obtain ⟨d,hd⟩:=G2436.term_size_bound (flatRowTerm r)
  let e:Nat := (flatDegree r+1)*r.n+1
  refine ⟨e*d+1,fun m i=>?_⟩
  unfold rawRow
  by_cases hi:i<flatCount r m
  · rw [if_pos hi]
    have hb:2≤(m+2)^e:=by
      unfold e
      rw [Nat.pow_succ]
      have hp:=Nat.pow_pos (show 0<m+2 by omega) (n:=(flatDegree r+1)*r.n)
      exact (by omega : 2≤m+2).trans (Nat.le_mul_of_pos_left _ hp)
    have hm : (seed m).size≤(m+2)^e:=by
      rw [seed_size_exact]
      unfold e
      rw [Nat.pow_succ]
      have hp:=Nat.pow_pos (show 0<m+2 by omega) (n:=(flatDegree r+1)*r.n)
      exact (by omega : m≤m+2).trans (Nat.le_mul_of_pos_left _ hp)
    have hidx:i.size≤(m+2)^e:=
      (size_self_le i).trans ((Nat.le_of_lt hi).trans
        ((flatRow_count_bound r m).trans (Nat.pow_le_pow_right (by omega) (by unfold e;omega))))
    have he := hd ((m+2)^e) hb ![i,seed m] (fun j=>by fin_cases j <;> assumption)
    rw [←Nat.pow_mul] at he
    exact he.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · simp [hi];exact Nat.one_le_pow _ _ (by omega)

def rawRoster (r:FlatRecipe)(m:Nat):List Word:=
  (List.range (flatCount r m)).map (fun i=>(rawRow r m i).bits)

def fullRawRosterTerm (r:FlatRecipe)(d:Nat):Term 1:=
  let frames:=concatTerm (.compose (frameT (rawRowTerm r))) (rosterCountClock r) (rowBoundClock d)
  appendT frames (onesT (addClock (rosterCountClock r) one))

theorem fullRawRosterTerm_exact (r:FlatRecipe)(d m:Nat)
    (hb:∀ i,(rawRow r m i).size≤(m+2)^d):
    evalTerm (fullRawRosterTerm r d) (fun _=>seed m)=markNum (ConePack.encode (rawRoster r m)):=by
  unfold fullRawRosterTerm
  have hframe:∀ j,evalCode (.compose (frameT (rawRowTerm r))) (push j (fun _ : Fin 1=>seed m)) =
      markNum (frameWord (rawRow r m j).bits):=by
    intro j
    change evalTerm (frameT (rawRowTerm r)) _=_
    rw [frameT_exact]
    have he:push j (fun _ : Fin 1=>seed m)=![j,seed m]:=by funext i;fin_cases i <;> rfl
    rw [he,rawRow_exact r]
  have hsize:∀ j,(frameWord (rawRow r m j).bits).length≤
      (evalTerm (rowBoundClock d) (fun _=>seed m)).size:=by
    intro j
    rw [rowBoundClock_exact]
    simp [frameWord]
    rw [Nat.size_eq_bits_len]
    have h:=hb j;omega
  have hh:=concatTerm_exact (.compose (frameT (rawRowTerm r))) (rosterCountClock r)
    (rowBoundClock d) (fun _=>seed m) (fun j=>frameWord (rawRow r m j).bits) hframe hsize
  rw [rosterCountClock_exact,frameStream_exact] at hh
  have ht:=onesT_exact (addClock (rosterCountClock r) one) (fun _=>seed m)
  rw [addClock_exact,rosterCountClock_exact] at ht
  change _=markNum (List.replicate (flatCount r m+(1:Nat).size) true) at ht
  rw [Nat.size_one] at ht
  rw [conePack_frames]
  apply appendT_exact
  · simpa [rawRoster,List.map_map,Function.comp_def] using hh
  · simpa [rawRoster] using ht

/-- Remove the *extra* A2438 marker; ConePack itself already ends in
a true delimiter. No trailing delimiter of the real roster is lost. -/
def rawRosterTerm (r:FlatRecipe)(d:Nat):Term 1:=
  let a:=fullRawRosterTerm r d
  lowT (ms a one) a

theorem rawRosterTerm_bits (r:FlatRecipe)(d m:Nat)
    (hb:∀ i,(rawRow r m i).size≤(m+2)^d):
    (evalTerm (rawRosterTerm r d) (fun _=>seed m)).bits=ConePack.encode (rawRoster r m):=by
  have hh:=fullRawRosterTerm_exact r d m hb
  unfold rawRosterTerm
  rw [lowT_exact]
  change ((evalTerm (fullRawRosterTerm r d) _) %
    2^((evalTerm (fullRawRosterTerm r d) _)/2).size).bits=_
  rw [hh,markClock,markLow]
  apply decode_canon_bits
  cases h:rawRoster r m with
  | nil=>exact PaperI.AdviceGrant.marked_canon []
  | cons w ws=>exact PaperI.AdviceGrant.marked_canon (List.replicate w.length true++[false]++w++ConePack.encode ws)

theorem flat_formed_rawRoster (r:FlatRecipe):
    ∃ c:Code 1,∀ m,(evalCode c (fun _=>seed m)).bits=ConePack.encode (rawRoster r m):=by
  obtain ⟨d,hd⟩:=rawRow_size r
  exact ⟨.compose (rawRosterTerm r d),fun m=>rawRosterTerm_bits r d m (hd m)⟩

theorem native_raw_roster (r : FlatRecipe) :
    ∃ f : Word→Word, WRep f ∧ ∀ m,
      f (List.replicate m true)=ConePack.encode (rawRoster r m) := by
  obtain ⟨c,hc⟩:=flat_formed_rawRoster r
  obtain ⟨f,hf,he⟩:=nativeCodeRealizer_actual c
  refine ⟨fun w=>f (seedAdapter w),wordComp f seedAdapter hf seedAdapter_rep,fun m=>?_⟩
  change f (seedAdapter (List.replicate m true))=_
  rw [seedAdapter_exact,he,hc]

#print axioms rawRow_exact
#print axioms rawRow_size
#print axioms fullRawRosterTerm_exact
#print axioms rawRosterTerm_bits
#print axioms flat_formed_rawRoster
#print axioms native_raw_roster
end
end ATG.AdviceNative2431.RawRoster2450
