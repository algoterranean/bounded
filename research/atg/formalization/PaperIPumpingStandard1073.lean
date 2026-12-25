import PaperIPumpingContext1072
import PaperIPumpingCut1072

namespace ATG.PaperIPumpingStandard1073
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContext1072 ATG.PaperIPumpingCut1072
open ATG.GrammarClosed ATG.GrammarTreeBundle ATG.GrammarRecords ATG.GrammarBundle
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings ATG.MonotoneTV0
open ATGPaperIIIV0Arith

theorem repeatWord_length (v : List Bool) (k : Nat) :
    (repeatWord v k).length=k*v.length := by
  induction k with
  | zero=>simp [repeatWord]
  | succ k ih=>simp [repeatWord,ih,Nat.succ_mul,Nat.add_comm]

theorem segment_bit (a b c : List Bool) (i : Nat) (hi : i<b.length) :
    rawBit (a.length+i) (a++b++c) ↔ rawBit i b := by
  simp only [rawBit,List.append_assoc]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left hi]

theorem repeatWord_bit (v : List Bool) (k j i : Nat) (hj : j<k) (hi : i<v.length) :
    rawBit (j*v.length+i) (repeatWord v k) ↔ rawBit i v := by
  induction k generalizing j with
  | zero=>omega
  | succ k ih=>
    cases j with
    | zero=>simp [repeatWord,rawBit,List.getElem?_append_left hi]
    | succ j=>
      simp only [repeatWord,rawBit,Nat.succ_mul]
      rw [List.getElem?_append_right (by omega)]
      have he : j*v.length+v.length+i-v.length=j*v.length+i := by omega
      rw [he]
      exact ih j (by omega)

theorem canon_mark (l : List Bool) : Canon (l++[true]) := by
  right; simp

theorem take_mark (l : List Bool) : (l++[true]).take l.length=l := by simp

theorem take_bit (F : List Bool) (n i : Nat) (hi : i<n) :
    rawBit i (F.take n) ↔ rawBit i F := by simp [rawBit,List.getElem?_take_of_lt hi]

theorem repeated_raw (F : stdCanonical.Str) (n : Nat) (u v x y z : List Bool)
    (hn : n≤F.val.length) (he : F.val.take n=u++v++x++y++z) (k : Nat) :
    let V:=repeatWord v k
    let Y:=repeatWord y k
    let W:=u++V++x++Y++z
    Repeat stdCanonical W.length k u.length v.length x.length y.length z.length
      F ⟨W++[true],canon_mark W⟩ := by
  dsimp only
  let V := repeatWord v k
  let Y := repeatWord y k
  let W := u++V++x++Y++z
  have hs : u.length+v.length+x.length+y.length+z.length=n := by
    simpa [List.length_take,Nat.min_eq_left hn,Nat.add_assoc] using congrArg List.length he.symm
  have hv : V.length=k*v.length := repeatWord_length _ _
  have hy : Y.length=k*y.length := repeatWord_length _ _
  have hwl : W.length=u.length+V.length+x.length+Y.length+z.length := by simp [W,Nat.add_assoc]
  change W.length=u.length+k*v.length+x.length+k*y.length+z.length ∧ _
  refine ⟨by rw [hwl,hv,hy],?_,?_,?_,?_,?_⟩
  · intro i hi
    change Nat at i
    change rawBit i (W++[true]) ↔ rawBit i F.val
    have hi' : i<u.length := Nat.lt_iff_le_and_ne.mpr hi
    rw [← take_bit F.val n i (by omega),he]
    simpa [W,List.append_assoc,Nat.add_assoc] using
      ((segment_bit [] u (V++x++Y++z++[true]) i hi').trans
        (segment_bit [] u (v++x++y++z) i hi').symm)
  · intro j hj i hi
    change Nat at j i
    change rawBit (u.length+j*v.length+i) (W++[true]) ↔ rawBit (u.length+i) F.val
    have hj' : j<k := Nat.lt_iff_le_and_ne.mpr hj
    have hi' : i<v.length := Nat.lt_iff_le_and_ne.mpr hi
    have hI : j*v.length+i<V.length := by
      rw [hv]
      have hmul := Nat.mul_le_mul_right v.length (show j+1≤k by omega)
      rw [Nat.succ_mul] at hmul
      omega
    rw [← take_bit F.val n (u.length+i) (by omega),he]
    simpa [W,List.append_assoc,Nat.add_assoc] using
      ((segment_bit u V (x++Y++z++[true]) (j*v.length+i) hI).trans
        ((repeatWord_bit v k j i hj' hi').trans (segment_bit u v (x++y++z) i hi').symm))
  · intro i hi
    change Nat at i
    change rawBit (u.length+k*v.length+i) (W++[true]) ↔ rawBit (u.length+v.length+i) F.val
    have hi' : i<x.length := Nat.lt_iff_le_and_ne.mpr hi
    rw [← take_bit F.val n (u.length+v.length+i) (by omega),he,← hv]
    simpa [W,List.append_assoc,Nat.add_assoc] using
      ((segment_bit (u++V) x (Y++z++[true]) i hi').trans
        (segment_bit (u++v) x (y++z) i hi').symm)
  · intro j hj i hi
    change Nat at j i
    change rawBit (u.length+k*v.length+x.length+j*y.length+i) (W++[true]) ↔
      rawBit (u.length+v.length+x.length+i) F.val
    have hj' : j<k := Nat.lt_iff_le_and_ne.mpr hj
    have hi' : i<y.length := Nat.lt_iff_le_and_ne.mpr hi
    have hI : j*y.length+i<Y.length := by
      rw [hy]
      have hmul := Nat.mul_le_mul_right y.length (show j+1≤k by omega)
      rw [Nat.succ_mul] at hmul
      omega
    rw [← take_bit F.val n (u.length+v.length+x.length+i) (by omega),he,←hv]
    simpa [W,List.append_assoc,Nat.add_assoc] using
      ((segment_bit (u++V++x) Y (z++[true]) (j*y.length+i) hI).trans
        ((repeatWord_bit y k j i hj' hi').trans (segment_bit (u++v++x) y z i hi').symm))
  · intro i hi
    change Nat at i
    change rawBit (u.length+k*v.length+x.length+k*y.length+i) (W++[true]) ↔
      rawBit (u.length+v.length+x.length+y.length+i) F.val
    have hi' : i<z.length := Nat.lt_iff_le_and_ne.mpr hi
    rw [← take_bit F.val n (u.length+v.length+x.length+y.length+i) (by omega),he,← hv,← hy]
    simpa [W,List.append_assoc,Nat.add_assoc] using
      ((segment_bit (u++V++x++Y) z [true] i hi').trans
        (segment_bit (u++v++x++y) z [] i hi').symm)

noncomputable section
theorem standard_full_prop : PumpProp stdCanonical true := by
  intro q w m e z D G W T B hv
  change Nat at q w m e z
  let empty : stdCanonical.Str := ⟨[],Or.inl rfl⟩
  have hg := (grammar_invariant stdCanonical q w m e z stdCanonical.zero D G W T B empty empty).mpr hv
  have hg' := (std_eval grammar q w m e z stdCanonical.zero D G W T B empty empty).mp hg
  obtain ⟨rs,hd,hR⟩ := grammar_decode hg'
  obtain ⟨hq,hr⟩ := ATG.GrammarLowerStandard.decodeGrammar_valid _ _ _ _ hd
  let p : Nat := 2^(q+1)
  have hp : 0<p := Nat.pow_pos (by decide)
  refine ⟨p,show 1≤p by omega,?_⟩
  intro n F P h
  change Nat at n
  obtain ⟨hpn,hm,ht⟩ := h
  have hpn' : p≤n := hpn
  have hn : 0<n := by omega
  have hlen : F.val.length=n+1 := hm.1
  have ht' := (std_eval tree q w m e z n D G W T B P F).mp ht
  have hder := tree_nonempty_sound hn (by omega) hR ht'
  have htlen : (F.val.take n).length=n := by simp [List.length_take,Nat.min_eq_left (by omega : n≤F.val.length)]
  obtain ⟨u,v,x,y,z',he,hpos,hbound,hpump⟩ :=
    full_standard_pumping hr hder (by rw [htlen]; exact hpn')
  have hs := congrArg List.length he
  rw [htlen] at hs
  simp only [List.length_append] at hs
  refine ⟨u.length,v.length,x.length,y.length,z'.length,?_,?_⟩
  · change u.length+v.length+x.length+y.length+z'.length=n ∧
      (0≤v.length+y.length ∧ 0≠v.length+y.length) ∧ v.length+x.length+y.length≤p
    exact ⟨by omega,⟨by omega,by omega⟩,hbound⟩
  · intro k _
    change Nat at k
    let L := u++repeatWord v k++x++repeatWord y k++z'
    let F' : stdCanonical.Str := ⟨L++[true],canon_mark L⟩
    let n' := L.length
    have hmark : Marked stdCanonical n' F' := by
      constructor
      · change (L++[true]).length=L.length+1
        simp
      · change rawBit L.length (L++[true])
        simp [rawBit,List.getElem?_append_right]
    have hrep : Repeat stdCanonical n' k u.length v.length x.length y.length z'.length F F' :=
      repeated_raw F n u v x y z' (by omega) he k
    have hd' : Derive rs 0 (F'.val.take n') := by
      change Derive rs 0 ((L++[true]).take L.length)
      rw [take_mark]
      exact hpump k
    obtain ⟨P',hcanon,_,hP⟩ := tree_complete
      (q:=q) (w:=w) (m:=m) (e:=e) (z:=z)
      (D:=D.val) (G:=G.val) (W:=W.val) hr (by simp [F',n']) hR hd'
    exact ⟨n',F',⟨P',hcanon⟩,hmark,hrep,
      (std_eval tree q w m e z n' D G W T B ⟨P',hcanon⟩ F').mpr hP⟩

theorem standard_full (ns : NEnv stdCanonical) (ss : SEnv stdCanonical) :
    Holds stdCanonical ns ss Full := (Pump_semantics _ _ _ true).mpr standard_full_prop

theorem standard_once (ns : NEnv stdCanonical) (ss : SEnv stdCanonical) :
    Holds stdCanonical ns ss Once := full_implies_once _ _ _ (standard_full ns ss)

theorem Once_independent_TV0 : ¬Provable TV0Axiom Once ∧ ¬Provable TV0Axiom (.not Once) :=
  ⟨Once_nonproof_TV0,countermodel_nonproof stdCanonical std_satisfies_TV0
    (fun _=>stdCanonical.zero) (fun _=>⟨[],Or.inl rfl⟩)
    (fun h=>h (standard_once _ _))⟩

theorem Full_independent_TV0 : ¬Provable TV0Axiom Full ∧ ¬Provable TV0Axiom (.not Full) :=
  ⟨Full_nonproof_TV0,countermodel_nonproof stdCanonical std_satisfies_TV0
    (fun _=>stdCanonical.zero) (fun _=>⟨[],Or.inl rfl⟩)
    (fun h=>h (standard_full _ _))⟩

end
#print axioms standard_full_prop
#print axioms standard_full
#print axioms standard_once
#print axioms Once_independent_TV0
#print axioms Full_independent_TV0
#print axioms repeatWord_length
#print axioms segment_bit
#print axioms repeatWord_bit
#print axioms canon_mark
#print axioms take_mark
#print axioms take_bit
#print axioms repeated_raw
end ATG.PaperIPumpingStandard1073
