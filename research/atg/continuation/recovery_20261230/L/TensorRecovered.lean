import IntegerATARecovered
/- Recreated after scratch loss from retained context; not original bytes. -/
namespace ATG.PAResearch.Recovery

def flip (w : TypeWord) : TypeWord := w.map (!·)

theorem ones_flip (w : TypeWord) : ones (flip w)=zeros w := by
  induction w with
  | nil=>rfl
  | cons b w ih=>simp [flip,ones,zeros] at *; rw [ih]

theorem flip_allTypes (n : Nat) : ((allTypes n).map flip).Perm (allTypes n) := by
  induction n with
  | zero=>simp [allTypes,flip]
  | succ n ih=>
    simp only [allTypes,List.map_append,List.map_map]
    have h0 : ((allTypes n).map (flip ∘ (false::·))) =
      ((allTypes n).map flip).map (true::·) := by
      rw [List.map_map]; rfl
    have h1 : ((allTypes n).map (flip ∘ (true::·))) =
      ((allTypes n).map flip).map (false::·) := by
      rw [List.map_map]; rfl
    rw [h0,h1]
    exact List.Perm.trans (List.Perm.append (ih.map _) (ih.map _)) List.perm_append_comm

def retained3 (k : Nat) : List TypeWord :=
  (allTypes (5*k)).filter (fun w=>zeros w<k)

theorem retained_both_equal (k : Nat) : (retained3 k).length=(retained k).length := by
  have h: (((allTypes (5*k)).map flip).filter (fun w=>ones w<k)).length =
      ((allTypes (5*k)).filter (fun w=>ones w<k)).length :=
    ((flip_allTypes _).filter _).length_eq
  rw [List.filter_map,List.length_map] at h
  simpa [retained,retained3,Function.comp_def,ones_flip] using h

def rank2 (k : Nat) : Nat := 2^(5*k)*(retained k).length
def rank3 (k : Nat) : Nat := 2^(5*k)*(retained3 k).length

theorem two_site_strict_gap (k : Nat) (hk:0<k) :
    rank2 k<4^(5*k) ∧ rank3 k<4^(5*k) := by
  have h := Nat.mul_lt_mul_of_pos_left (retained_strict k hk)
    (show 0<2^(5*k) from Nat.pow_pos (by decide))
  have h' : 2^(5*k)*2^(5*k)=4^(5*k) := by rw [←Nat.mul_pow]
  rw [h'] at h
  exact ⟨h,by simpa [rank3,retained_both_equal,rank2] using h⟩

def quad : List Nat := [0,1,2,3]
def coords : Nat→List (List Nat)
  | 0=>[[]]
  | n+1=>quad.flatMap fun q=>(coords n).map (q::·)

def sector (w : List Nat) : TypeWord := w.map (fun x=>x<2)

def diagEntry (a b : Nat) : List Nat→Nat
  | []=>1
  | q::w=>(if q<2 then a else b)*diagEntry a b w

theorem diagEntry_sector (a b : Nat) (w : List Nat) :
    diagEntry a b w=diagonalCoeff a b (sector w) := by
  induction w with
  | nil=>rfl
  | cons q w ih=>simp [diagEntry,sector,diagonalCoeff,ih]

theorem coords_count (n : Nat) : (coords n).length=4^n := by
  induction n with
  | zero=>decide
  | succ n ih=>simp [coords,quad,ih,Nat.pow_succ]; omega

def diagTensor (a b n : Nat) : List Nat := (coords n).map (diagEntry a b)
theorem diagTensor_count (a b n : Nat) :
    (diagTensor a b n).length=4^n := by simp [diagTensor,coords_count]

theorem diagonalCoeff_bound (a b : Nat) (w : TypeWord) :
    diagonalCoeff a b w ≤ (max a b)^w.length := by
  induction w with
  | nil=>exact Nat.le_refl _
  | cons bit w ih=>
    rw [diagonalCoeff,List.length_cons,Nat.pow_succ,Nat.mul_comm ((max a b)^w.length)]
    apply Nat.mul_le_mul _ ih
    cases bit <;> simp <;> omega

theorem coords_word_length (n : Nat) (w : List Nat) (h:w∈coords n) : w.length=n := by
  induction n generalizing w with
  | zero=>simpa [coords] using h
  | succ n ih=>
    simp only [coords,List.mem_flatMap,List.mem_map] at h
    obtain ⟨q,_,v,hv,rfl⟩:=h
    simp [ih _ hv]

theorem diagTensor_entry_bound (a b n : Nat) (v : Nat) (h:v∈diagTensor a b n) :
    v ≤ (max a b)^n := by
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp h
  rw [diagEntry_sector]
  have hh:=diagonalCoeff_bound a b (sector w)
  simpa [sector,coords_word_length _ _ hw] using hh

def trunc2 (k : Nat) (w : List Nat) : Nat :=
  if ones (sector w)<k then diagEntry (2^14) (3^14) w else 0

def trunc3 (k : Nat) (w : List Nat) : Nat :=
  if zeros (sector w)<k then diagEntry (2^14) (3^14) w else 0

theorem trunc2_cong (k : Nat) (w : List Nat) :
    trunc2 k w % (2^(14*k)) = diagEntry (2^14) (3^14) w % (2^(14*k)) := by
  unfold trunc2
  split
  · rfl
  · rename_i h
    rw [diagEntry_sector,Nat.zero_mod]
    exact (Nat.mod_eq_zero_of_dvd (discarded_div_two _ _ (by omega))).symm

theorem trunc3_cong (k : Nat) (w : List Nat) :
    trunc3 k w % (3^(14*k)) = diagEntry (2^14) (3^14) w % (3^(14*k)) := by
  unfold trunc3
  split
  · rfl
  · rename_i h
    rw [diagEntry_sector,Nat.zero_mod]
    exact (Nat.mod_eq_zero_of_dvd (discarded_div_three _ _ (by omega))).symm

#print axioms retained_both_equal
#print axioms two_site_strict_gap
#print axioms diagTensor_count
#print axioms diagTensor_entry_bound
#print axioms trunc2_cong
#print axioms trunc3_cong
end ATG.PAResearch.Recovery
