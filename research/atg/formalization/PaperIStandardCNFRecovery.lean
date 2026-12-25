import PaperIStandardTokenRecovery

/-! Decode the consecutive clause partition into an actual finite CNF.
The recovered clauses are exactly all valid grammar windows. The six
token codes recover the original marked raw word bit for bit. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.StandardCNFRecovery
open ATG.TwoSorted ATG.StandardV0
open ATG.PaperII PaperI.Native PaperI.NativeFormula
open PaperI.StandardRawPartition PaperI.StandardLiteralPartition PaperI.StandardTokenRecovery
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixStandard
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
abbrev SModel := stdCanonical
noncomputable section

structure ClauseData (R : Nat  →  Nat  →  Prop) (k L : Nat) (c : List Literal) : Prop where
  grammar : ClauseGrammarI SModel L (RawWindowCode SModel R k L)
  length_eq : (clauseTokens c).length=L
  tokens : TokenMatch R k (clauseTokens c)
  lits : ∀ l,(∃ i,LitAtStd (RawWindowCode SModel R k L) i l)  ↔  l∈c

inductive CNFData (R : Nat  →  Nat  →  Prop) : Nat  →  Nat  →  CNF  →  Prop
  | done (k : Nat) : CNFData R k k []
  | next (k N L : Nat) (c : List Literal) (f : CNF) :
      0  <  L  →  ClauseData R k L c  →  CNFData R (k+L) N f  →  CNFData R k N (c::f)

theorem decode_partition {R : Nat  →  Nat  →  Prop} {k N : Nat} (hp:Partition R k N) :
    ∃ f,CNFData R k N f := by
  induction hp with
  | done k=>exact ⟨[],.done _⟩
  | next k N L hL hc hp ih=>
    obtain ⟨c,hlen,ht,hlits⟩:=clause_tokens_and_members (RawWindowCode SModel R k L) L hc
    obtain ⟨f,hf⟩:=ih
    have ht' : TokenMatch R k (clauseTokens c) := by
      intro j hj
      have h:=ht j hj
      have hh : R (k+(0+j)) ((clauseTokens c).getD j 0) := h.2
      simpa using hh
    exact ⟨c::f,.next k N L c f hL ⟨hc,hlen,ht',hlits⟩ hf⟩

theorem cnf_data_tokens {R : Nat  →  Nat  →  Prop} {k N : Nat} {f : CNF} (hp:CNFData R k N f) :
    k+(cnfTokens f).length=N  ∧  TokenMatch R k (cnfTokens f) := by
  induction hp with
  | done k=>exact ⟨by simp [cnfTokens],fun j h=>by simp [cnfTokens] at h⟩
  | next k N L c f hL hc hp ih=>
    have h : cnfTokens (c::f)=clauseTokens c++cnfTokens f := by simp [cnfTokens]
    rw [h]
    constructor
    · rw [List.length_append,hc.length_eq];omega
    · exact tokenMatch_append R k _ _ hc.tokens (by rw [hc.length_eq];exact ih.2)

theorem clause_data_member_window {R : Nat  →  Nat  →  Prop} {k N : Nat} {f : CNF}
    (hp:CNFData R k N f) (c : List Literal) (hc:c∈f) :
    ∃ i L, k  ≤  i  ∧  i+L  ≤  N  ∧  ClauseData R i L c := by
  induction hp with
  | done k=>simp at hc
  | next k N L c' f hL hd hp ih=>
    rcases List.mem_cons.mp hc with rfl|hc
    · have hlen: k+L+(cnfTokens f).length=N := (cnf_data_tokens hp).1
      exact ⟨k,L,le_rfl,by omega,hd⟩
    · obtain ⟨i,L',hi,hN,hd'⟩:=ih hc
      exact ⟨i,L',by omega,hN,hd'⟩

theorem window_start_inside (R : Nat  →  Nat  →  Prop) (k L i J : Nat)
    (hk:ClauseGrammarI SModel L (RawWindowCode SModel R k L))
    (hi:ClauseGrammarI SModel J (RawWindowCode SModel R i J)) (hki:k  ≤  i) (hiL:i  <  k+L) :
    i=k := by
  let s : SEnv SModel:=fun _=>⟨[],Or.inl rfl⟩
  let BF:=basic_facts SModel std_satisfies_V0 s
  obtain ⟨_,_,hopen,_,_,_,_⟩:=clause_delimitersI BF std_satisfies_V0 s J _ hi
  obtain ⟨_,_,_,_,_,hu,_⟩:=clause_delimitersI BF std_satisfies_V0 s L _ hk
  let off:=i-k
  have he:k+off=i := by dsimp [off];omega
  have hR : R i 0 := by
    have hh:=hopen.2
    change R (i+0) 0 at hh
    simpa using hh
  have hQ : RawWindowCode SModel R k L off SModel.zero := by
    change (off  ≤  L  ∧  off  ≠  L)  ∧  R (k+off) 0
    exact ⟨⟨by dsimp [off];omega,by dsimp [off];omega⟩,by rwa [he]⟩
  have hz : off=0 := hu off hQ
  dsimp [off] at hz;omega

theorem cnf_data_window_member {R : Nat  →  Nat  →  Prop} {k N : Nat} {f : CNF}
    (hp:CNFData R k N f) (i J : Nat) (hi:k  ≤  i) (hiN:i  <  N)
    (hc:ClauseGrammarI SModel J (RawWindowCode SModel R i J)) :
    ∃ c∈f,ClauseData R i J c := by
  induction hp with
  | done k=>omega
  | next k N L a f hL hd hp ih=>
    by_cases h:i  <  k+L
    · have he:=window_start_inside R k L i J hd.grammar hc hi h
      subst i
      let s : SEnv SModel:=fun _=>⟨[],Or.inl rfl⟩
      let BF:=basic_facts SModel std_satisfies_V0 s
      have hlen : L=J := window_length_uniqueI BF std_satisfies_V0 s R k L J hd.grammar hc
      subst J
      exact ⟨a,by simp,hd⟩
    · obtain ⟨c,hcf,hd'⟩:=ih (by omega) hiN
      exact ⟨c,by simp [hcf],hd'⟩

theorem token_bit_std (code off : Nat) (hc:code  ≤  5) (ho:off  <  3) :
    MCodeBit SModel code off  ↔  bitAt (PaperI.PrefixRecord.tokenWord code) off := by
  have h2 : (show Nat from nv SModel 2)=2 := std_nvI 2
  have h3 : (show Nat from nv SModel 3)=3 := std_nvI 3
  have h4 : (show Nat from nv SModel 4)=4 := std_nvI 4
  have h5 : (show Nat from nv SModel 5)=5 := std_nvI 5
  unfold MCodeBit
  change ((off=0 ∧ (code=(show Nat from nv SModel 4) ∨ code=(show Nat from nv SModel 5))) ∨ 
    (off=1 ∧ (code=(show Nat from nv SModel 2) ∨ code=(show Nat from nv SModel 3))) ∨ 
    (off=(show Nat from nv SModel 2) ∧ (code=1 ∨ code=(show Nat from nv SModel 3) ∨ code=(show Nat from nv SModel 5)))) ↔ _
  rw [h2,h3,h4,h5]
  exact PaperI.PrefixRecord.token_bit_exact code off hc (by omega)

theorem recover_raw_word (V : SModel.Str) (N : Nat) (f : CNF)
    (hl : V.val.length=3*N+1) (hm : bitAt V.val (3*N))
    (hN:(cnfTokens f).length=N)
    (ht:TokenMatch (GlobalRawCode SModel V N) 0 (cnfTokens f)) :
    V.val=encodeCNF f := by
  let xs:=cnfTokens f
  have he : xs=PaperI.PrefixRecord.cnfTokens f := rfl
  have hrange : ∀ x∈xs,x ≤ 5 := by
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
          · have h:x=signCode l.positive:=List.mem_singleton.mp hx;subst x;cases l.positive <;> decide
          · have h:x=4:=List.eq_of_mem_replicate hx;subst x;decide
        · have h:x=5:=List.mem_singleton.mp hx;subst x;decide
    · have h:x=1:=List.mem_singleton.mp hx;subst x;decide
  have hrender:(PaperI.PrefixRecord.renderTokens xs).length=3*N := by
    rw [PaperI.PrefixRecord.render_length _ hrange,hN]
  have hraw : encodeCNF f=mark (PaperI.PrefixRecord.renderTokens xs) := by
    rw [he,mark,PaperI.PrefixRecord.render_cnf]
  rw [hraw]
  apply PaperI.NativeFormula.bits_eq_of_getD (by simp [hl,mark,hrender])
  intro j hj
  by_cases h:j < 3*N
  · let t:=j/3
    let off:=j%3
    have ho:off < 3 := Nat.mod_lt _ (by decide)
    have htN:t < N := by dsimp [t];omega
    have hdiv:3*t+off=j := by dsimp [t,off];omega
    have htkn:t < xs.length := by rw [hN];exact htN
    have hc := ht t htkn
    simp only [Nat.zero_add] at hc
    have hcode : xs.getD t 0 ≤ 5 := hrange _ (getD_mem htkn)
    have hb := hc.2.2 off (by
      have h2 : (show Nat from nv SModel 2)=2 := std_nvI 2
      change off ≤ (show Nat from nv SModel 2);rw [h2];omega)
    have h3 : (show Nat from nv SModel 3)=3 := std_nvI 3
    change (bitAt V.val ((show Nat from nv SModel 3)*t+off)  ↔  MCodeBit SModel (xs.getD t 0) off) at hb
    rw [h3,hdiv,token_bit_std _ _ hcode ho] at hb
    have hx := PaperI.PrefixRecord.render_coordinate xs hrange htkn ho
    have hget : xs.getD t 6=xs.getD t 0 := by simp [List.getD_eq_getElem?_getD,htkn]
    rw [hget,hdiv] at hx
    rw [mark_getD_data (by omega : j < (PaperI.PrefixRecord.renderTokens xs).length)]
    have hiff:=hb.trans hx.symm
    exact Bool.eq_iff_iff.mpr hiff
  · have he':j=3*N := by omega
    subst j
    have hm' : V.val.getD (3*N) false=true := hm
    rw [hm']
    have hh : (mark (PaperI.PrefixRecord.renderTokens xs)).getD (3*N) false=true := by
      rw [←hrender,mark]
      simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]
    exact hh.symm

#print axioms decode_partition
#print axioms cnf_data_tokens
#print axioms clause_data_member_window
#print axioms window_start_inside
#print axioms cnf_data_window_member
#print axioms token_bit_std
#print axioms recover_raw_word
end
end PaperI.StandardCNFRecovery
