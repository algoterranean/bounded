import GrammarParseFormula

namespace ATG.GrammarParseCorrect
open ATG.TwoSorted ATG.GrammarRecords ATG.GrammarCYK ATG.GrammarArbitraryCYK
open ATG.GrammarParseNodes ATG.GrammarParsePacked ATG.GrammarParseFormula
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.MonotoneTV0

theorem Encodes.bit_value {q n N : Nat} {f : Nat→Node} {P : List Bool}
    (h : Encodes q n N f P) {j k v : Nat} (hj : j<N) (hk : k≤6) (hv : v≤cap q n N) :
    pbit P j k v ↔ v=ATG.GrammarParsePacked.field (f j) k := (h j hj k hk).2 v hv

theorem PackedCheck.sound {q n N : Nat} {P F T B : List Bool} {rs : List Rule}
    (h : PackedCheck q n N P F T B) (hR : RuleRelation q rs T B) :
    ∃ f : Nat→Node,TreeLocal q n N rs F f := by
  obtain ⟨hn,hN,hs,⟨h0,h1,h2,h3⟩,hr⟩ := h
  obtain ⟨f,hf⟩ := hs.decodes
  have hNp : 0<N := by omega
  have hcap (j : Nat) (hj : j<N) : j≤cap q n N := by unfold cap; omega
  have hbit (j k v : Nat) (hj : j<N) (hk : k≤6) (hv : v≤cap q n N) :=
    Encodes.bit_value hf hj hk hv
  have hlabel (j : Nat) (hj : j<N) : (f j).label<q := by
    obtain ⟨a,ha,i,hi,k,hk,p,hp,l,hl,r,hr',b,hb,hA,hI,hK,hP,hL,hR,hB,ha',hrest⟩ := hr j hj
    have he := (hbit j 0 a hj (by omega) ha).mp hA
    change a=(f j).label at he
    omega
  refine ⟨f,hn,hN,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · exact ((hbit 0 0 0 hNp (by omega) (by unfold cap; omega)).mp h0).symm
  · exact ((hbit 0 1 0 hNp (by omega) (by unfold cap; omega)).mp h1).symm
  · exact ((hbit 0 2 n hNp (by omega) (by unfold cap; omega)).mp h2).symm
  · exact ((hbit 0 3 0 hNp (by omega) (by unfold cap; omega)).mp h3).symm
  · intro j hj
    obtain ⟨a,ha,i,hi,k,hk,p,hp,l,hl,r,hr',b,hb,hA,hI,hK,hP,hL,hR',hB,ha',hik,hkn,hrows,hpar⟩ := hr j hj
    have haE : a=(f j).label := (hbit j 0 a hj (by omega) ha).mp hA
    have hiE : i=(f j).lo := (hbit j 1 i hj (by omega) hi).mp hI
    have hkE : k=(f j).hi := (hbit j 2 k hj (by omega) hk).mp hK
    have hpE : p=(f j).parent := (hbit j 3 p hj (by omega) hp).mp hP
    have hlE : l=(f j).left := (hbit j 4 l hj (by omega) hl).mp hL
    have hrE : r=(f j).right := (hbit j 5 r hj (by omega) hr').mp hR'
    have hbE : b=(if (f j).branch then 1 else 0) := (hbit j 6 b hj (by omega) hb).mp hB
    subst a i k p l r
    unfold RowOK
    refine ⟨ha',hik,hkn,?_⟩
    rcases hrows with ⟨hb0,hspan,hterm⟩|⟨hb1,hjl,hlN,hjr,hrN,hlr,hlP,hrP,hlI,hrK,s,hs,aL,haL,aR,haR,hlS,hrS,hlA,hrA,hBinary⟩
    · have hb' : (f j).branch=false := by
        rw [hb0] at hbE
        cases he : (f j).branch <;> simp [he] at hbE ⊢
      simp only [hb',Bool.false_eq_true,if_false]
      refine ⟨hspan,?_⟩
      rcases hterm with ⟨ht,hT⟩|⟨ht,hT⟩
      · change F[(f j).lo]?.getD false=true at ht
        rw [ht]
        exact (hR.1 _ ha' true).mp hT
      · have ht' : F[(f j).lo]?.getD false=false := by
          cases hbit' : F[(f j).lo]?.getD false
          · rfl
          · exact False.elim (ht hbit')
        rw [ht']
        exact (hR.1 _ ha' false).mp hT
    · have hb' : (f j).branch=true := by
        rw [hb1] at hbE
        cases he : (f j).branch <;> simp [he] at hbE ⊢
      simp only [hb',if_true]
      have hp1 : j=(f (f j).left).parent := (hbit _ 3 j hlN (by omega) (hcap j hj)).mp hlP
      have hp2 : j=(f (f j).right).parent := (hbit _ 3 j hrN (by omega) (hcap j hj)).mp hrP
      have hlo' : (f j).lo=(f (f j).left).lo := (hbit _ 1 _ hlN (by omega) hi).mp hlI
      have hhi' : (f j).hi=(f (f j).right).hi := (hbit _ 2 _ hrN (by omega) hk).mp hrK
      have hs1 : s=(f (f j).left).hi := (hbit _ 2 s hlN (by omega) hs).mp hlS
      have hs2 : s=(f (f j).right).lo := (hbit _ 1 s hrN (by omega) hs).mp hrS
      have haL' : aL=(f (f j).left).label := (hbit _ 0 aL hlN (by omega) haL).mp hlA
      have haR' : aR=(f (f j).right).label := (hbit _ 0 aR hrN (by omega) haR).mp hrA
      rw [haL',haR'] at hBinary
      exact ⟨hjl,hlN,hjr,hrN,hlr,hp1.symm,hp2.symm,hlo'.symm,hs1.symm.trans hs2,
        hhi'.symm,(hR.2 _ ha' _ (hlabel _ hlN) _ (hlabel _ hrN)).mp hBinary⟩
  · intro j hj hj'
    obtain ⟨a,ha,i,hi,k,hk,p,hp,l,hl,r,hr',b,hb,hA,hI,hK,hP,hL,hR',hB,ha',hik,hkn,hrows,hpar⟩ := hr j hj
    have hpE : p=(f j).parent := (hbit j 3 p hj (by omega) hp).mp hP
    subst p
    rcases hpar with he|⟨hpj,hflag,hchild⟩
    · omega
    have hpN : (f j).parent<N := by omega
    have hb' := (hbit _ 6 1 hpN (by omega) (by unfold cap; omega)).mp hflag
    have hbranch : (f (f j).parent).branch=true := by
      change 1=(if (f (f j).parent).branch then 1 else 0) at hb'
      cases hh : (f (f j).parent).branch <;> simp [hh] at hb' ⊢
    refine ⟨by omega,hpj,hbranch,?_⟩
    rcases hchild with hl|hr
    · exact Or.inl ((hbit _ 4 j hpN (by omega) (hcap j hj)).mp hl).symm
    · exact Or.inr ((hbit _ 5 j hpN (by omega) (hcap j hj)).mp hr).symm

theorem PackedCheck.complete {q n N : Nat} {P F T B : List Bool} {rs : List Rule} {f : Nat→Node}
    (h : TreeLocal q n N rs F f) (hf : Encodes q n N f P)
    (hR : RuleRelation q rs T B) :
    PackedCheck q n N P F T B := by
  obtain ⟨hn,hN,ha,hlo,hhi,hp,hrows,hparents⟩ := h
  have hNp : 0<N := by omega
  have hcap (j : Nat) (hj : j<N) : j≤cap q n N := by unfold cap; omega
  have hfield (j k : Nat) (hj : j<N) (hk : k≤6) :
      pbit P j k (ATG.GrammarParsePacked.field (f j) k) := (hf j hj k hk).2 _ (hf j hj k hk).1 |>.mpr rfl
  have hlabel (j : Nat) (hj : j<N) : (f j).label<q := (hrows j hj).1
  refine ⟨hn,hN,hf.shape,⟨?_ ,?_ ,?_ ,?_⟩,?_⟩
  · simpa [ATG.GrammarParsePacked.field,ha] using hfield 0 0 hNp (by omega)
  · simpa [ATG.GrammarParsePacked.field,hlo] using hfield 0 1 hNp (by omega)
  · simpa [ATG.GrammarParsePacked.field,hhi] using hfield 0 2 hNp (by omega)
  · simpa [ATG.GrammarParsePacked.field,hp] using hfield 0 3 hNp (by omega)
  · intro j hj
    have hrow := hrows j hj
    unfold RowOK at hrow
    dsimp only at hrow
    obtain ⟨ha',hik,hkn,hrest⟩ := hrow
    refine ⟨(f j).label,(hf j hj 0 (by omega)).1,(f j).lo,(hf j hj 1 (by omega)).1,
      (f j).hi,(hf j hj 2 (by omega)).1,(f j).parent,(hf j hj 3 (by omega)).1,
      (f j).left,(hf j hj 4 (by omega)).1,(f j).right,(hf j hj 5 (by omega)).1,
      ATG.GrammarParsePacked.field (f j) 6,(hf j hj 6 (by omega)).1,hfield j 0 hj (by omega),hfield j 1 hj (by omega),
      hfield j 2 hj (by omega),hfield j 3 hj (by omega),hfield j 4 hj (by omega),
      hfield j 5 hj (by omega),hfield j 6 hj (by omega),ha',hik,hkn,?_ ,?_⟩
    · by_cases hbranch : (f j).branch=true
      · simp only [if_pos hbranch] at hrest
        obtain ⟨hl,hlN,hr,hrN,hlr,hlP,hrP,hlI,hs,hrK,hBinary⟩ := hrest
        refine Or.inr ⟨by simp [ATG.GrammarParsePacked.field,hbranch],hl,hlN,hr,hrN,hlr,?_ ,?_ ,?_ ,?_ ,
          (f (f j).left).hi,(hf _ hlN 2 (by omega)).1,
          (f (f j).left).label,(hf _ hlN 0 (by omega)).1,
          (f (f j).right).label,(hf _ hrN 0 (by omega)).1,
          hfield _ 2 hlN (by omega),?_ ,hfield _ 0 hlN (by omega),
          hfield _ 0 hrN (by omega),(hR.2 _ ha' _ (hlabel _ hlN) _ (hlabel _ hrN)).mpr hBinary⟩
        · simpa [ATG.GrammarParsePacked.field,hlP] using hfield (f j).left 3 hlN (by omega)
        · simpa [ATG.GrammarParsePacked.field,hrP] using hfield (f j).right 3 hrN (by omega)
        · simpa [ATG.GrammarParsePacked.field,hlI] using hfield (f j).left 1 hlN (by omega)
        · simpa [ATG.GrammarParsePacked.field,hrK] using hfield (f j).right 2 hrN (by omega)
        · rw [hs]; exact hfield _ 1 hrN (by omega)
      · simp only [if_neg hbranch] at hrest
        obtain ⟨hspan,hterminal⟩ := hrest
        refine Or.inl ⟨by simp [ATG.GrammarParsePacked.field,hbranch],hspan,?_⟩
        cases ht : F[(f j).lo]?.getD false
        · exact Or.inr ⟨by simp [rawBit,ht],(hR.1 _ ha' false).mpr (ht ▸ hterminal)⟩
        · exact Or.inl ⟨by simp [rawBit,ht],(hR.1 _ ha' true).mpr (ht ▸ hterminal)⟩
    · by_cases he : j=0
      · exact Or.inl he
      · obtain ⟨hbase,hp,hflag,hchild⟩ := hparents j hj (by omega)
        have hpN : (f j).parent<N := by omega
        refine Or.inr ⟨hp,by simpa [ATG.GrammarParsePacked.field,hflag] using hfield (f j).parent 6 hpN (by omega),?_⟩
        rcases hchild with hl|hr
        · exact Or.inl (by simpa [ATG.GrammarParsePacked.field,hl] using hfield (f j).parent 4 hpN (by omega))
        · exact Or.inr (by simpa [ATG.GrammarParsePacked.field,hr] using hfield (f j).parent 5 hpN (by omega))

theorem parse_sound {q n N : Nat} {rs : List Rule} {P F T B : List Bool}
    (hF : n≤F.length) (hR : RuleRelation q rs T B)
    (h : Eval stdModel (numEnv q n N) (ATG.GrammarParseFormula.strEnv P F T B) parseMatrix) :
    Derive rs 0 (F.take n) := by
  obtain ⟨f,hf⟩ := PackedCheck.sound ((parseMatrix_standard _ _ _ _ _ _ _).mp h) hR
  exact treeLocal_derives hf hF

theorem parse_complete {q n : Nat} {rs : List Rule} {F T B : List Bool}
    (hv : ∀ r∈rs,ValidRule q r) (hF : n≤F.length) (hR : RuleRelation q rs T B)
    (hd : Derive rs 0 (F.take n)) :
    ∃ N : Nat,∃ P : List Bool,N+1=2*n ∧ Canon P ∧
      P.length≤ idx N 6 (cap q n N)+1 ∧ Eval stdModel (numEnv q n N) (ATG.GrammarParseFormula.strEnv P F T B) parseMatrix := by
  obtain ⟨N,f,P,h,hP,hl,hf⟩ := full_packed_tree hv hF hd
  exact ⟨N,P,h.2.1,hP,hl,(parseMatrix_standard _ _ _ _ _ _ _).mpr (PackedCheck.complete h hf hR)⟩

#print axioms Encodes.bit_value
#print axioms PackedCheck.sound
#print axioms PackedCheck.complete
#print axioms parse_sound
#print axioms parse_complete
end ATG.GrammarParseCorrect
