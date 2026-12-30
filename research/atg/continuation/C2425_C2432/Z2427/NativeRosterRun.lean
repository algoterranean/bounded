import NativeRoster
namespace ATG.PaperII.BatchModel.NativeRoster
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.BatchModel (Raw)

theorem end_step (L : List Raw) (F : Raw) (T : Nat) (hp : F ∈ prefixes L) :
    PaperI.Native.step .decision (some (code L)) F (cfg T (loc L F) (F.length+1)) =
      cfg T (if F ∈ L then q L else q L+1) (F.length+1) := by
  have hs:=loc_live L _ hp
  have hz : loc L F ≠ 0 := by simp [loc]
  rw [PaperI.Native.step]
  change (if loc L F < q L then applyRow .decision F _ (actualRule .decision (code L) F _) else _) = _
  rw [if_pos hs,actual_row L F _ _ _ hs,row,if_neg hz,loc_get _ _ hp]
  have hi : inputSymbol F (F.length+1)=3 := by simp [inputSymbol,show ¬ F.length+1≤F.length by omega]
  rw [hi]
  simp only [if_true]
  rw [act_exact]
  simp [moveInput,moveHead]

theorem fail_step (L : List Raw) (F : Raw) (T i : Nat)
    (hi : i < F.length) (hp : F.take i ∈ prefixes L)
    (hn : F.take (i+1) ∉ prefixes L) :
    PaperI.Native.step .decision (some (code L)) F (cfg T (loc L (F.take i)) (i+1)) =
      cfg T (q L+1) (i+1) := by
  have hs:=loc_live L _ hp
  have hnon : loc L (F.take i) ≠ 0 := by simp [loc]
  rw [PaperI.Native.step]
  change (if loc L (F.take i) < q L then applyRow .decision F _ (actualRule .decision (code L) F _) else _) = _
  rw [if_pos hs,actual_row L F _ _ _ hs]
  have hinput : inputSymbol F (i+1) = bitNat F[i]+1 := by
    simp [inputSymbol,show i+1≤F.length by omega,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  have hnext : F.take i ++ [F[i]] = F.take (i+1) := by
    rw [List.take_succ_eq_append_getElem hi]
  rw [row,if_neg hnon,loc_get L _ hp,hinput]
  cases hb : F[i] <;> simp [bitNat,hb,←hnext] at * <;> rw [if_neg hn,act_exact] <;> simp [moveInput,moveHead,Nat.min_eq_right (by omega : i+1≤F.length+1)]

/-- Physical chronological path uses no work beyond initially allocated
blank tapes. Every prefix that occurs takes one actual native tick. -/
def iter (f : Config → Config) (c : Config) : Nat → Config
  | 0 => c
  | k+1 => f (iter f c k)

theorem prefix_run (L : List Raw) (F : Raw) (T i : Nat) (hi : i≤F.length)
    (hpre : ∀ j ≤ i, F.take j ∈ prefixes L) :
    iter (PaperI.Native.step .decision (some (code L)) F) (initial .decision (some (code L)) T) (i+1) =
      cfg T (loc L (F.take i)) (i+1) := by
  induction i with
  | zero =>
    simp only [iter,initial_cfg,List.take_zero, Nat.reduceAdd]
    exact start_step L F T
  | succ i ih =>
    have hh := ih (by omega) (fun j hj => hpre j (by omega))
    change PaperI.Native.step .decision (some (code L)) F
      (iter _ _ (i+1)) = _
    rw [hh]
    exact match_step L F T i (by omega) (hpre i (by omega)) (hpre (i+1) (by omega))

theorem all_prefix_run (L : List Raw) (F : Raw) (T : Nat)
    (hpre : ∀ j ≤ F.length, F.take j ∈ prefixes L) :
    iter (PaperI.Native.step .decision (some (code L)) F) (initial .decision (some (code L)) T)
      (F.length+2) = cfg T (if F ∈ L then q L else q L+1) (F.length+1) := by
  have h := prefix_run L F T F.length (by omega) hpre
  rw [List.take_length] at h
  change PaperI.Native.step .decision (some (code L)) F (iter _ _ (F.length+1)) = _
  rw [h]
  exact end_step L F T (by simpa using hpre F.length (by omega))

theorem yes_run (L : List Raw) (F : Raw) (T : Nat) (h : F∈L) :
    iter (PaperI.Native.step .decision (some (code L)) F) (initial .decision (some (code L)) T)
      (F.length+2) = cfg T (q L) (F.length+1) := by
  rw [all_prefix_run _ _ _ (fun j hj => prefix_mem L F h j hj),if_pos h]

theorem iter_shift (f : Config → Config) (c : Config) (i : Nat) :
    iter f (f c) i = iter f c (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [iter,ih]

theorem chain_iter (f : Config → Config) (c : Config) (T i : Nat) (hi : i≤T) :
    (makeChain f c T).getD i c = iter f c i := by
  rw [makeChain_getD_at _ _ _ _ _ hi]
  induction i generalizing c with
  | zero => rfl
  | succ i ih =>
    change (makeChain f (f c) i).getD i c = _
    rw [makeChain_getD_at _ _ _ _ _ (Nat.le_refl _),ih (f c) (by omega),iter_shift]

/-- A full first-terminal native history, not a supplied terminal bit.
Exact runtime on a member of the positive roster is n+2. -/
theorem yes_history (L : List Raw) (F : Raw) (h : F∈L) :
    let T := F.length+2
    let M := some (code L)
    let Z := makeChain (PaperI.Native.step .decision M F) (initial .decision M T) T
    firstTerminalRows .decision (code L) F T Z ∧
      (Z.getD T (initial .decision M T)).state=(code L).q := by
  dsimp only
  have ht:=yes_run L F (F.length+2) h
  refine ⟨⟨⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩,by omega,?_,?_⟩,?_⟩
  · intro i hi
    rw [chain_iter _ _ _ _ (by omega)]
    cases i with
    | zero => rw [iter,initial_cfg]; simp [cfg,code,q]
    | succ j =>
      rw [prefix_run L F _ j (by omega) (fun k hk => prefix_mem L F h k (by omega))]
      exact loc_live L _ (prefix_mem L F h j (by omega))
  · left
    rw [chain_iter _ _ _ _ (Nat.le_refl _),ht]
    rfl
  · rw [chain_iter _ _ _ _ (Nat.le_refl _),ht]
    rfl

theorem prefix_size (L : List Raw) : (prefixes L).length =
    1+(L.map (fun F=>F.length+1)).sum := by
  induction L with
  | nil => rfl
  | cons F L ih =>
    simp [prefixes] at *
    omega

theorem code_literal_size (L : List Raw) :
    let B := 2+(L.map (fun F=>F.length+1)).sum
    (markedCode .decision (code L)).length ≤ B+2+ B*972*(B+24) := by
  intro B
  rw [serialize_length _ _ (code_legal L)]
  simp only [decision_scans,code]
  change q L+2+q L*972*(width (q L)+22) ≤ _
  have h : q L=B := by
    unfold q B
    rw [prefix_size]
    omega
  rw [h]
  have hw : width B ≤ B+2 := by unfold width; have := Nat.log2_le_self (B+1); omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem least_missing (L : List Raw) (F : Raw) (n : Nat)
    (h : ∃ j ≤ n, F.take j ∉ prefixes L) :
    ∃ i, i<n ∧ (∀ j ≤ i, F.take j ∈ prefixes L) ∧ F.take (i+1) ∉ prefixes L := by
  induction n with
  | zero =>
    obtain ⟨j,hj,hn⟩:=h
    have he : j=0 := by omega
    subst j
    simp [prefixes] at hn
  | succ n ih =>
    by_cases hex : ∃ j ≤ n, F.take j ∉ prefixes L
    · obtain ⟨i,hi,ha,hb⟩:=ih hex
      exact ⟨i,by omega,ha,hb⟩
    · obtain ⟨j,hj,hn⟩:=h
      have he : j=n+1 := by
        by_contra hne
        exact hex ⟨j,by omega,hn⟩
      exact ⟨n,by omega,fun k hk => by
        by_contra hh; exact hex ⟨k,hk,hh⟩,by simpa [he] using hn⟩

theorem no_history (L : List Raw) (F : Raw) (h : F∉L) :
    ∃ T, T≤F.length+2 ∧
      let M := some (code L)
      let Z := makeChain (PaperI.Native.step .decision M F) (initial .decision M T) T
      firstTerminalRows .decision (code L) F T Z ∧
        (Z.getD T (initial .decision M T)).state=(code L).q+1 := by
  by_cases hpre : ∀ j ≤ F.length, F.take j ∈ prefixes L
  · refine ⟨F.length+2,by omega,?_⟩
    dsimp only
    have ht:=all_prefix_run L F (F.length+2) hpre
    rw [if_neg h] at ht
    refine ⟨⟨⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩,by omega,?_,?_⟩,?_⟩
    · intro i hi
      rw [chain_iter _ _ _ _ (by omega)]
      cases i with
      | zero => rw [iter,initial_cfg]; simp [cfg,code,q]
      | succ j =>
        rw [prefix_run L F _ j (by omega) (fun k hk => hpre k (by omega))]
        exact loc_live L _ (hpre j (by omega))
    · right
      rw [chain_iter _ _ _ _ (Nat.le_refl _),ht]
      rfl
    · rw [chain_iter _ _ _ _ (Nat.le_refl _),ht]
      rfl
  · have hex : ∃ j ≤ F.length, F.take j ∉ prefixes L := by
      by_contra hno
      exact hpre (fun j hj => by by_contra hbad; exact hno ⟨j,hj,hbad⟩)
    obtain ⟨i,hi,ha,hb⟩:=least_missing L F F.length hex
    refine ⟨i+2,by omega,?_⟩
    dsimp only
    have ht : iter (PaperI.Native.step .decision (some (code L)) F)
        (initial .decision (some (code L)) (i+2)) (i+2) = cfg (i+2) (q L+1) (i+1) := by
      change PaperI.Native.step .decision (some (code L)) F (iter _ _ (i+1)) = _
      rw [prefix_run L F _ i (by omega) ha]
      exact fail_step L F _ i hi (ha i (by omega)) hb
    refine ⟨⟨⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩,by omega,?_,?_⟩,?_⟩
    · intro t ht0
      rw [chain_iter _ _ _ _ (by omega)]
      cases t with
      | zero => rw [iter,initial_cfg]; simp [cfg,code,q]
      | succ j =>
        rw [prefix_run L F _ j (by omega) (fun k hk => ha k (by omega))]
        exact loc_live L _ (ha j (by omega))
    · right
      rw [chain_iter _ _ _ _ (Nat.le_refl _),ht]
      rfl
    · rw [chain_iter _ _ _ _ (Nat.le_refl _),ht]
      rfl

#print axioms least_missing
#print axioms no_history
#print axioms chain_iter
#print axioms yes_history
#print axioms code_literal_size
#print axioms end_step
#print axioms fail_step
#print axioms prefix_run
#print axioms all_prefix_run
#print axioms yes_run
end ATG.PaperII.BatchModel.NativeRoster
