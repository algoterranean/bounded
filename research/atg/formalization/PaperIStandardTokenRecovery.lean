import PaperIStandardLiteralPartition

/-! The finite literal partition determines all six-token codes of
the actual standard raw word and exactly all of its literal occurrences. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.StandardTokenRecovery
open ATG.TwoSorted ATG.StandardV0 ATG.PaperII
open PaperI.Native PaperI.StandardLiteralPartition
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixStandard
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
abbrev SModel := stdCanonical
noncomputable section

def literalTokens (l : Literal) : List Nat :=
  [signCode l.positive] ++ List.replicate (l.zeroBasedName+1) 4 ++ [5]
def insideTokens (ls : List Literal) : List Nat := (ls.map literalTokens).flatten
def clauseTokens (ls : List Literal) : List Nat := [0] ++ insideTokens ls ++ [1]
def cnfTokens (f : CNF) : List Nat := (f.map clauseTokens).flatten

def TokenMatch (Q : Nat  →  Nat  →  Prop) (base : Nat) (xs : List Nat) : Prop :=
  ∀ j : Nat, j  <  xs.length  →  Q (base+j) (xs.getD j 0)

theorem literalTokens_length (l : Literal) : (literalTokens l).length=litSpan l := by
  simp [literalTokens,litSpan]

theorem tokenMatch_append (Q : Nat  →  Nat  →  Prop) (base : Nat) (a b : List Nat)
    (ha:TokenMatch Q base a) (hb:TokenMatch Q (base+a.length) b) :
    TokenMatch Q base (a++b) := by
  intro j hj
  by_cases h:j  <  a.length
  · have he:(a++b).getD j 0=a.getD j 0 := by simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
    rw [he];exact ha _ h
  · have hlen:j-a.length  <  b.length := by simp only [List.length_append] at hj;omega
    have he:(a++b).getD j 0=b.getD (j-a.length) 0 := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : a.length  ≤  j)]
    rw [he,show base+j=base+a.length+(j-a.length) by omega]
    exact hb _ hlen

theorem tokenMatch_single (Q : Nat  →  Nat  →  Prop) (i c : Nat) (h:Q i c) :
    TokenMatch Q i [c] := by
  intro j hj
  have he:j=0:=by simpa using hj
  subst j;simpa using h

theorem literal_token_match (Q : Nat  →  Nat  →  Prop) (i : Nat) (l : Literal) (hl:LitAtStd Q i l) :
    TokenMatch Q i (literalTokens l) := by
  unfold literalTokens
  apply tokenMatch_append
  · apply tokenMatch_append
    · exact tokenMatch_single Q i _ hl.1
    · intro j hj
      have hj' : j  <  l.zeroBasedName+1 := by simpa using hj
      have he : (List.replicate (l.zeroBasedName+1) 4).getD j 0=4 := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj']
      rw [he,show i+[signCode l.positive].length+j=i+(j+1) by simp;omega]
      exact hl.2.2 (j+1) (by omega) (by omega)
  · apply tokenMatch_single
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hl.2.1

theorem literal_partition_tokens {Q : Nat  →  Nat  →  Prop} {k e : Nat} {ls : List Literal}
    (hp:LiteralPartition Q k e ls) :
    k+(insideTokens ls).length=e  ∧  TokenMatch Q k (insideTokens ls) := by
  induction hp with
  | done k=>exact ⟨by simp [insideTokens],fun j hj=>by simp [insideTokens] at hj⟩
  | next k e l ls hl hle hp ih=>
    have he : insideTokens (l::ls)=literalTokens l++insideTokens ls := by simp [insideTokens]
    rw [he]
    constructor
    · rw [List.length_append,literalTokens_length];omega
    · exact tokenMatch_append Q k _ _ (literal_token_match Q k l hl)
        (by rw [literalTokens_length];exact ih.2)

theorem lit_unique_at (Q : Nat  →  Nat  →  Prop) (hu:Unique Q) (i : Nat) (a b : Literal)
    (ha:LitAtStd Q i a) (hb:LitAtStd Q i b) : a=b := by
  have hs:=hu i (signCode a.positive) (signCode b.positive) ha.1 hb.1
  have hp:a.positive=b.positive := by
    cases ha':a.positive   <;> cases hb':b.positive   <;> simp [signCode,ha',hb'] at hs ⊢
  have hn:a.zeroBasedName=b.zeroBasedName := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have he:=hb.2.2 (a.zeroBasedName+2) (by omega) (by omega)
      have hbad:=hu _ 5 4 ha.2.1 (by simpa [Nat.add_assoc] using he)
      omega
    · have he:=ha.2.2 (b.zeroBasedName+2) (by omega) (by omega)
      have hbad:=hu _ 5 4 hb.2.1 (by simpa [Nat.add_assoc] using he)
      omega
  cases a;cases b;simp_all

theorem literal_partition_members {Q : Nat  →  Nat  →  Prop} {k e : Nat} {ls : List Literal}
    (hp:LiteralPartition Q k e ls) (hu:Unique Q) (l : Literal) :
    (∃ i,k  ≤  i  ∧  i  <  e  ∧  LitAtStd Q i l)  ↔  l∈ls := by
  induction hp with
  | done k=>simp;omega
  | next k e a ls ha hle hp ih=>
    constructor
    · rintro ⟨i,hki,hie,hi⟩
      by_cases hb:i  <  k+litSpan a
      · have he:i=k := by
          by_contra hn
          obtain ⟨c,hc,hc'⟩:=literal_interior_code Q k i a ha (by omega) hb
          have hbad:=hu i (signCode l.positive) c hi.1 hc
          have hs : signCode l.positive=2  ∨  signCode l.positive=3 := by cases l.positive  <;> decide
          omega
        subst i
        exact List.mem_cons.mpr (Or.inl (lit_unique_at Q hu k l a hi ha))
      · exact List.mem_cons.mpr (Or.inr (ih.mp ⟨i,by omega,hie,hi⟩))
    · intro h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨k,le_rfl,by unfold litSpan at hle;omega,ha⟩
      · obtain ⟨i,hi,he,hl⟩:=ih.mpr h
        exact ⟨i,by unfold litSpan at hi;omega,he,hl⟩

theorem clause_tokens_and_members (Q : Nat  →  Nat  →  Prop) (L : Nat)
    (hc:ClauseGrammarI SModel L Q) :
    ∃ ls,(clauseTokens ls).length=L  ∧  TokenMatch Q 0 (clauseTokens ls)  ∧  
      (∀ l,(∃ i,LitAtStd Q i l)  ↔  l∈ls) := by
  obtain ⟨e,ls,he,hp⟩:=clause_literal_partition Q L hc
  obtain ⟨e',he',hv⟩:=clause_view Q L hc
  have hh:e'=e:=by omega
  subst e'
  obtain ⟨hlen,ht⟩:=literal_partition_tokens hp
  have hlen' : ([0]++insideTokens ls).length=e := by simp;omega
  refine ⟨ls,by simp [clauseTokens];omega,?_,?_⟩
  · unfold clauseTokens
    apply tokenMatch_append
    · exact tokenMatch_append Q 0 _ _ (tokenMatch_single Q _ _ hv.2.1) (by simpa using ht)
    · rw [hlen'];simpa using tokenMatch_single Q e 1 hv.2.2.1
  · intro l
    constructor
    · rintro ⟨i,hi⟩
      let s : SEnv SModel:=fun _=>⟨[],Or.inl rfl⟩
      let BF:=basic_facts SModel std_satisfies_V0 s
      have hraw := literal_to_raw Q i l hi
      have hfit:=lit_inside_clauseI BF std_satisfies_V0 s Q L e i l.zeroBasedName (bitNat l.positive)
        hc.1 he hv.2.1 hv.2.2.1 hraw
      have h2 : (show Nat from nv SModel 2)=2 := std_nvI 2
      have hi1 : 1  ≤  i := by
        have hi':0  ≤  i  ∧  0  ≠  i:=hfit.1
        omega
      have hi2 : i  <  e := by
        have hfit' : i+(l.zeroBasedName+(show Nat from nv SModel 2))  ≤  e   ∧   i+(l.zeroBasedName+(show Nat from nv SModel 2))  ≠  e := hfit.2
        rw [h2] at hfit';omega
      exact (literal_partition_members hp hv.2.2.2.1 l).mp ⟨i,hi1,hi2,hi⟩
    · intro hl
      obtain ⟨i,_,_,hi⟩:=(literal_partition_members hp hv.2.2.2.1 l).mpr hl
      exact ⟨i,hi⟩

#print axioms literalTokens_length
#print axioms tokenMatch_append
#print axioms tokenMatch_single
#print axioms literal_token_match
#print axioms literal_partition_tokens
#print axioms lit_unique_at
#print axioms literal_partition_members
#print axioms clause_tokens_and_members
end
end PaperI.StandardTokenRecovery
