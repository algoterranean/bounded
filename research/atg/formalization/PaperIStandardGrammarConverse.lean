import PaperIOrdinaryUDecStandard

/-! Converse local grammar: exact recovered six-token CNF word
suffices for the old-language literal/clause coverage conditions. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.StandardGrammarConverse
open ATG.TwoSorted ATG.StandardV0 ATG.PaperII
open PaperI.Native PaperI.NativeFormula PaperI.StandardLiteralPartition PaperI.StandardTokenRecovery
open PaperI.StandardCNFRecovery PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixStandard
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
abbrev SM:=stdCanonical
noncomputable section

theorem tokenMatch_left (Q : Nat   →   Nat   →   Prop) (k : Nat) (xs ys : List Nat)
    (h:TokenMatch Q k (xs++ys)) : TokenMatch Q k xs := by
  intro j hj
  have hh:=h j (by simp;omega)
  simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left hj] using hh

theorem tokenMatch_right (Q : Nat   →   Nat   →   Prop) (k : Nat) (xs ys : List Nat)
    (h:TokenMatch Q k (xs++ys)) : TokenMatch Q (k+xs.length) ys := by
  intro j hj
  have hh:=h (xs.length+j) (by simp;omega)
  have he:(xs++ys).getD (xs.length+j) 0=ys.getD j 0 := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : xs.length  ≤  xs.length+j)]
  rw [he] at hh
  simpa [Nat.add_assoc] using hh

theorem tokenMatch_literal (Q : Nat   →   Nat   →   Prop) (k : Nat) (l : Literal)
    (h:TokenMatch Q k (literalTokens l)) : LitAtStd Q k l := by
  unfold literalTokens at h
  have h1 := tokenMatch_left Q k ([signCode l.positive]++List.replicate (l.zeroBasedName+1) 4) [5] h
  have hsign := tokenMatch_left Q k [signCode l.positive] _ h1
  have hstroke := tokenMatch_right Q k [signCode l.positive] _ h1
  have hend := tokenMatch_right Q k _ [5] h
  refine ⟨?_,?_,?_⟩
  · simpa using hsign 0 (by simp)
  · have he:=hend 0 (by decide)
    simp at he
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he
  · intro off hlo hhi
    have he:=hstroke (off-1) (by simp;omega)
    have hget : (List.replicate (l.zeroBasedName+1) 4).getD (off-1) 0=4 := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,show off-1  <  l.zeroBasedName+1 by omega]
    rw [hget] at he
    have hh:k+[signCode l.positive].length+(off-1)=k+off := by simp;omega
    rwa [hh] at he

theorem inside_cover (Q : Nat   →   Nat   →   Prop) (k : Nat) (ls : List Literal)
    (h:TokenMatch Q k (insideTokens ls)) (j : Nat) (hj:k   ≤   j) (he:j  <  k+(insideTokens ls).length) :
    ∃ i l,LitAtStd Q i l   ∧   k   ≤   i   ∧   i   ≤   j   ∧   j   <   i+litSpan l   ∧   i+litSpan l   ≤   k+(insideTokens ls).length := by
  induction ls generalizing k with
  | nil=>simp [insideTokens] at he;omega
  | cons l ls ih=>
    have hx : insideTokens (l::ls)=literalTokens l++insideTokens ls := by simp [insideTokens]
    rw [hx] at h he ⊢
    have hleft:=tokenMatch_left Q k _ _ h
    have hright:=tokenMatch_right Q k _ _ h
    by_cases hpos:j  <  k+(literalTokens l).length
    · exact ⟨k,l,tokenMatch_literal Q k l hleft,le_rfl,hj,by rw [←literalTokens_length];exact hpos,
        by rw [←literalTokens_length,List.length_append];omega⟩
    · obtain ⟨i,l',hl,hki,hij,hje,hi⟩:=ih _ hright (by omega) (by simp only [List.length_append] at he;omega)
      exact ⟨i,l',hl,by omega,hij,hje,by simp only [List.length_append];omega⟩

theorem clause_grammar_of_match (Q : Nat   →   Nat   →   Prop) (c : List Literal)
    (hb:BlockOK SM SM.zero (clauseTokens c).length Q) (h:TokenMatch Q 0 (clauseTokens c)) :
    ClauseGrammarI SM (clauseTokens c).length Q := by
  let W:=insideTokens c
  let e:=W.length+1
  have hlen:(clauseTokens c).length=e+1 := by simp [clauseTokens,W,e]
  have ho : Q 0 0 := by
    have hh:=h 0 (by rw [hlen];omega)
    simpa [clauseTokens] using hh
  have hc : Q e 1 := by
    have hh:=h e (by rw [hlen];omega)
    have hl:([0]++W).length=e := by simp [e]
    have he : (clauseTokens c).getD e 0=1 := by
      unfold clauseTokens
      change ([0]++W++[1]).getD e 0=1
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : ([0]++W).length  ≤  e),hl,Nat.sub_self]
      rfl
    rwa [Nat.zero_add,he] at hh
  refine ⟨hb,e,hlen.symm,ho,hc,?_⟩
  intro j code hcode
  let j' : Nat:=j
  have hj : j'  <  e+1 := by
    have hh:= (hb.1 j code hcode).2
    change j'  ≤  0+(clauseTokens c).length   ∧   j'  ≠  0+(clauseTokens c).length at hh
    rw [hlen] at hh;omega
  by_cases h0:j'=0
  · have hh : Q j SM.zero := by change Q j' 0;rw [h0];exact ho
    exact Or.inl ⟨h0,hb.2.2 _ _ _ hcode hh⟩
  · by_cases he:j'=e
    · have hh : Q j SM.one := by change Q j' 1;rw [he];exact hc
      exact Or.inr (Or.inl ⟨he,hb.2.2 _ _ _ hcode hh⟩)
    · have hleft:=tokenMatch_left Q 0 ([0]++W) [1] h
      have hmid:=tokenMatch_right Q 0 [0] W hleft
      have hmid' : TokenMatch Q 1 (insideTokens c) := by simpa using hmid
      obtain ⟨i,l,hl,hi,hij,hje,hend⟩:=inside_cover Q 1 c hmid' j' (by omega) (by dsimp [e,W] at *;omega)
      have hn2 : (show Nat from nv SM 2)=2 := std_nvI 2
      refine Or.inr (Or.inr ⟨i,l.zeroBasedName,bitNat l.positive,literal_to_raw _ _ _ hl,?_,hij,?_,?_⟩)
      · change 0  ≤  i  ∧  0  ≠  i;omega
      · change j'  ≤  i+(l.zeroBasedName+(show Nat from nv SM 2))
        rw [hn2];unfold litSpan at hje;omega
      · change i+(l.zeroBasedName+(show Nat from nv SM 2))  ≤  e   ∧   i+(l.zeroBasedName+(show Nat from nv SM 2))  ≠  e
        rw [hn2];unfold litSpan at hend;dsimp [e,W] at *;omega

theorem window_block (R : Nat → Nat → Prop) (N k L : Nat)
    (hb:BlockOK SM SM.zero N R) (hbound:k+L ≤ N) :
    BlockOK SM SM.zero L (RawWindowCode SM R k L) := by
  refine ⟨?_,?_,?_⟩
  · intro j c hj
    exact ⟨Nat.zero_le _,by simpa [SM,stdCanonical] using hj.1⟩
  · intro j hj0 hj
    let j' : Nat:=j
    have hj' : j' < L := by
      change j' ≤ 0+L ∧ j' ≠ 0+L at hj
      omega
    have hN:k+j' < N := by omega
    have ht : strict SM (k+j') (SM.add SM.zero N) := by change k+j'≤0+N ∧ k+j'≠0+N;omega
    obtain ⟨c,hc⟩:=hb.2.1 (k+j') (Nat.zero_le _) ht
    exact ⟨c,⟨⟨hj'.le,hj'.ne⟩,hc⟩⟩
  · intro j a b ha hb'
    exact hb.2.2 _ _ _ ha.2 hb'.2

theorem cnf_cover (R : Nat → Nat → Prop) (N k : Nat) (f : CNF)
    (hb:BlockOK SM SM.zero N R) (h:TokenMatch R k (cnfTokens f))
    (hbound:k+(cnfTokens f).length ≤ N) (j : Nat) (hj:k ≤ j) (he:j < k+(cnfTokens f).length) :
    ∃ i L,0 < L ∧ i ≤ j ∧ j < i+L ∧ i+L ≤ N ∧ ClauseGrammarI SM L (RawWindowCode SM R i L) := by
  induction f generalizing k with
  | nil=>simp [cnfTokens] at he;omega
  | cons c f ih=>
    have hx:cnfTokens (c::f)=clauseTokens c++cnfTokens f := by simp [cnfTokens]
    rw [hx] at h hbound he
    simp only [List.length_append] at hbound he
    have hleft:=tokenMatch_left R k _ _ h
    have hright:=tokenMatch_right R k _ _ h
    by_cases hpos:j < k+(clauseTokens c).length
    · let L:=(clauseTokens c).length
      have hL:0 < L := by simp [L,clauseTokens]
      have hLE:k+L ≤ N := by dsimp [L];omega
      have hblk:=window_block R N k L hb hLE
      have hm : TokenMatch (RawWindowCode SM R k L) 0 (clauseTokens c) := by
        intro j hj
        change (0+j ≤ L ∧ 0+j ≠ L) ∧ R (k+(0+j)) ((clauseTokens c).getD j 0)
        simp only [Nat.zero_add]
        exact ⟨⟨hj.le,hj.ne⟩,hleft j hj⟩
      exact ⟨k,L,hL,hj,hpos,hLE,clause_grammar_of_match _ _ hblk hm⟩
    · exact ih _ hright (by omega) (by omega) (by omega)

theorem tokens_in_range (f : CNF) : ∀ x∈cnfTokens f,x ≤ 5 := by
  intro x hx
  obtain ⟨c,hc,hx⟩ := List.mem_flatten.mp (show x∈(f.map clauseTokens).flatten from hx)
  obtain ⟨ls,_,rfl⟩:=List.mem_map.mp hc
  change x∈([0]++insideTokens ls)++[1] at hx
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hx with hx|hx
    · have h:x=0:=List.mem_singleton.mp hx;subst x;decide
    · obtain ⟨w,hw,hx⟩:=List.mem_flatten.mp (show x∈(ls.map literalTokens).flatten from hx)
      obtain ⟨l,_,rfl⟩:=List.mem_map.mp hw
      change x∈([signCode l.positive]++List.replicate (l.zeroBasedName+1) 4)++[5] at hx
      rcases List.mem_append.mp hx with hx|hx
      · rcases List.mem_append.mp hx with hx|hx
        · have h:x=signCode l.positive:=List.mem_singleton.mp hx;subst x;cases l.positive  <;> decide
        · have h:x=4:=List.eq_of_mem_replicate hx;subst x;decide
      · have h:x=5:=List.mem_singleton.mp hx;subst x;decide
  · have h:x=1:=List.mem_singleton.mp hx;subst x;decide

theorem encoded_raw_valid (V : SM.Str) (f : CNF) (he:V.val=encodeCNF f) : PaperI.ActualDecisionSyntax.RawValidI SM V := by
  let xs:=cnfTokens f
  let N:=xs.length
  have hrange := tokens_in_range f
  have hxs:xs=PaperI.PrefixRecord.cnfTokens f:=rfl
  have hraw:V.val=mark (PaperI.PrefixRecord.renderTokens xs) := by
    rw [he,hxs,mark,PaperI.PrefixRecord.render_cnf]
  have hrlen:(PaperI.PrefixRecord.renderTokens xs).length=3*N := PaperI.PrefixRecord.render_length _ hrange
  let R := GlobalRawCode SM V N
  have hmatch : TokenMatch R 0 xs := by
    intro j hj
    have hc : xs.getD j 0 ≤ 5:=hrange _ (getD_mem hj)
    have h5 : (show Nat from nv SM 5)=5 := std_nvI 5
    refine ⟨?_,?_,?_⟩
    · change 0+j ≤ N ∧ 0+j ≠ N;omega
    · change xs.getD j 0 ≤ (show Nat from nv SM 5);rwa [h5]
    · intro off hoff
      let o : Nat:=off
      have h2 : (show Nat from nv SM 2)=2 := std_nvI 2
      have h3 : (show Nat from nv SM 3)=3 := std_nvI 3
      change o ≤ (show Nat from nv SM 2) at hoff
      rw [h2] at hoff
      change (bitAt V.val ((show Nat from nv SM 3)*(0+j)+o) ↔ MCodeBit SM (xs.getD j 0) o)
      rw [h3,Nat.zero_add,hraw,token_bit_std _ _ hc (by omega)]
      have hpos : 3*j+o < (PaperI.PrefixRecord.renderTokens xs).length := by rw [hrlen];omega
      unfold bitAt
      rw [mark_getD_data hpos]
      have hh:=PaperI.PrefixRecord.render_coordinate xs hrange hj (show o < 3 by omega)
      have hget:xs.getD j 6=xs.getD j 0 := by simp [List.getD_eq_getElem?_getD,hj]
      rwa [hget] at hh
  let s : SEnv SM:=fun _=>V
  let BF:=basic_facts SM std_satisfies_V0 s
  have hb : BlockOK SM SM.zero N R := by
    refine ⟨?_,?_,?_⟩
    · intro j c h
      refine ⟨Nat.zero_le _,?_⟩
      have hj:=h.1
      let j' : Nat:=j
      change j'≤N ∧ j'≠N at hj
      change j'≤0+N ∧ j'≠0+N
      simpa using hj
    · intro j _ hj
      let j' : Nat:=j
      have hj' : j' < N := by
        change j' ≤ 0+N ∧ j' ≠ 0+N at hj;omega
      exact ⟨xs.getD j' 0,by simpa using hmatch j' hj'⟩
    · intro j a b ha hb
      exact rawCode_uniqueI BF std_satisfies_V0 s V j a b ha.2.1 hb.2.1 ha.2.2 hb.2.2
  have h3 : (show Nat from nv SM 3)=3 := std_nvI 3
  refine ⟨N,?_,?_,hb,?_⟩
  · change V.val.length=(show Nat from nv SM 3)*N+1
    rw [h3,hraw];simp [mark,hrlen]
  · change bitAt V.val ((show Nat from nv SM 3)*N)
    rw [h3,hraw,←hrlen]
    simp [mark,bitAt,List.getD_eq_getElem?_getD,List.getElem?_append_right]
  · intro j hj
    let j' : Nat:=j
    have hj':j' < N := by change j' ≤ N ∧ j' ≠ N at hj;omega
    obtain ⟨i,L,hL,hi,hjL,hN,hc⟩:=cnf_cover R N 0 f hb hmatch (by simp [N,xs]) j' (Nat.zero_le _) (by simpa [N,xs] using hj')
    exact ⟨i,L,⟨Nat.zero_le _,hL.ne⟩,hi,⟨hjL.le,hjL.ne⟩,hN,hc⟩

#print axioms tokenMatch_left
#print axioms tokenMatch_right
#print axioms tokenMatch_literal
#print axioms inside_cover
#print axioms clause_grammar_of_match
#print axioms window_block
#print axioms cnf_cover
#print axioms tokens_in_range
#print axioms encoded_raw_valid
end
end PaperI.StandardGrammarConverse
