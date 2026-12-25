import PaperIStandardRawPartition

/-! Exact consecutive literal partition of every standard clause window,
with zero-based name and genuine sign/stroke/terminator tokens. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.StandardLiteralPartition
open ATG.TwoSorted ATG.StandardV0
open ATG.PaperII
open PaperI.Native PaperI.PrefixStandard PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixVerifier
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
abbrev M := stdCanonical
noncomputable section

def litSpan (l : Literal) : Nat := l.zeroBasedName+3
def signCode (b : Bool) : Nat := if b then 2 else 3

def LitAtStd (Q : Nat → Nat → Prop) (i : Nat) (l : Literal) : Prop :=
  Q i (signCode l.positive)  ∧  Q (i+l.zeroBasedName+2) 5  ∧ 
  ∀ off : Nat,1 ≤ off → off ≤ l.zeroBasedName+1 → Q (i+off) 4

theorem rawLiteral_std (Q : Nat → Nat → Prop) (i n p : Nat) :
    RawLiteralI M Q i n p  ↔ 
      (p=0  ∨  p=1)  ∧  LitAtStd Q i ⟨n,decide (p=1)⟩ := by
  have h2 : (show Nat from nv M 2)=2 := std_nvI 2
  have h3 : (show Nat from nv M 3)=3 := std_nvI 3
  have h4 : (show Nat from nv M 4)=4 := std_nvI 4
  have h5 : (show Nat from nv M 5)=5 := std_nvI 5
  unfold RawLiteralI LitAtStd
  change ((p=0 ∧ Q i (show Nat from nv M 3)) ∨ (p=1 ∧ Q i (show Nat from nv M 2))) ∧ 
    Q (i+(n+(show Nat from nv M 2))) (show Nat from nv M 5) ∧ 
    (∀ off : Nat,1 ≤ off → off ≤ n+1 → Q (i+off) (show Nat from nv M 4))  ↔  _
  rw [h2,h3,h4,h5]
  simp only [Nat.add_assoc,signCode,decide_eq_true_eq]
  constructor
  · rintro ⟨hsg,he,hs⟩
    rcases hsg with ⟨rfl,h⟩|⟨rfl,h⟩  <;> exact ⟨by decide,by simpa using h,he,hs⟩
  · rintro ⟨hp,hsg,he,hs⟩
    rcases hp with rfl|rfl
    · exact ⟨Or.inl ⟨rfl,by simpa using hsg⟩,he,hs⟩
    · exact ⟨Or.inr ⟨rfl,by simpa using hsg⟩,he,hs⟩

theorem literal_to_raw (Q : Nat → Nat → Prop) (i : Nat) (l : Literal) (h:LitAtStd Q i l) :
    RawLiteralI M Q i l.zeroBasedName (bitNat l.positive) := by
  rcases l with ⟨n,b⟩
  cases b  <;> apply (rawLiteral_std Q i _ _).mpr  <;> simp [bitNat]  <;> exact h

def Unique (Q : Nat → Nat → Prop) : Prop := ∀ j c d,Q j c → Q j d → c=d

def ClauseView (Q : Nat → Nat → Prop) (e : Nat) : Prop :=
  0 < e  ∧  Q 0 0  ∧  Q e 1  ∧  Unique Q  ∧ 
  (∀ (j : Nat),j ≤ e → ∃ c,Q j c)  ∧ 
  (∀ j c,Q j c → (j=0 ∧ c=0) ∨ (j=e ∧ c=1) ∨ 
    ∃ i : Nat,∃ l : Literal,LitAtStd Q i l  ∧  0 < i ∧ i ≤ j ∧ j ≤ i+l.zeroBasedName+2 ∧ i+l.zeroBasedName+2 < e)

theorem clause_view (Q : Nat → Nat → Prop) (L : Nat) (hc:ClauseGrammarI M L Q) :
    ∃ e : Nat,e+1=L ∧ ClauseView Q e := by
  let s : SEnv M:=fun _=>⟨[],Or.inl rfl⟩
  let F:=basic_facts M std_satisfies_V0 s
  obtain ⟨ep,hep,ho,hc',hne,_,_⟩:=clause_delimitersI F std_satisfies_V0 s L Q hc
  let e : Nat:=ep
  have he:e+1=L := hep
  have hne' : e ≠ 0 := hne
  have hb:=hc.1
  have hu : Unique Q := hb.2.2
  obtain ⟨_,endp,hend,hopen,hclose,hcover⟩:=hc
  have hend' : (show Nat from endp)+1=L := hend
  have hEnd : endp=e := by
    have : (show Nat from endp)=e := by omega
    exact this
  refine ⟨e,he,by omega,ho,hc',hu,?_,?_⟩
  · intro j hj
    apply hb.2.1 j
    · exact Nat.zero_le _
    · change j ≤ 0+L ∧ j ≠ 0+L
      omega
  · intro j c h
    rcases hcover j c h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1.trans hEnd,h.2⟩)
    · obtain ⟨i,n,p,hl,hi,hlo,hhi,he'⟩:=h
      let i' : Nat:=i
      let n' : Nat:=n
      let p' : Nat:=p
      have h2 : (show Nat from nv M 2)=2 := std_nvI 2
      have hl':= (rawLiteral_std Q i' n' p').mp hl
      have hi' : 0 < i' := by
        change 0 ≤ i' ∧ 0 ≠ i' at hi;omega
      have hlo' : i' ≤ j := hlo
      change j ≤ i'+(n'+(show Nat from nv M 2)) at hhi
      rw [h2] at hhi
      change i'+(n'+(show Nat from nv M 2)) ≤ (show Nat from endp)  ∧ 
        i'+(n'+(show Nat from nv M 2)) ≠ (show Nat from endp) at he'
      rw [h2,hEnd] at he'
      have hhiN : j ≤ i'+n'+2 := by exact hhi.trans_eq (by omega)
      have hendN : i'+n'+2 < e := by
        change i'+(n'+2) ≤ e ∧ i'+(n'+2) ≠ e at he'
        omega
      exact Or.inr (Or.inr ⟨i',⟨n',decide (p'=1)⟩,hl'.2,hi',hlo',hhiN,hendN⟩)

theorem literal_span_code (Q : Nat → Nat → Prop) (i j : Nat) (l : Literal)
    (h:LitAtStd Q i l) (hlo:i ≤ j) (hhi:j < i+litSpan l) :
    ∃ c,Q j c ∧ (c=2 ∨ c=3 ∨ c=4 ∨ c=5) := by
  by_cases h0:j=i
  · subst j;exact ⟨signCode l.positive,h.1,by cases l.positive  <;> decide⟩
  · by_cases h1:j=i+l.zeroBasedName+2
    · subst j;exact ⟨5,h.2.1,by decide⟩
    · refine ⟨4,?_,by decide⟩
      have he : i+(j-i)=j := by omega
      rw [←he]
      apply h.2.2  <;> unfold litSpan at hhi  <;> omega

theorem literal_interior_code (Q : Nat → Nat → Prop) (i j : Nat) (l : Literal)
    (h:LitAtStd Q i l) (hj:i < j) (hhi:j < i+litSpan l) :
    ∃ c,Q j c ∧ (c=4 ∨ c=5) := by
  by_cases h1:j=i+l.zeroBasedName+2
  · subst j;exact ⟨5,h.2.1,Or.inr rfl⟩
  · refine ⟨4,?_,Or.inl rfl⟩
    have he : i+(j-i)=j := by omega
    rw [←he];apply h.2.2  <;> unfold litSpan at hhi  <;> omega

theorem literal_prev_code (Q : Nat → Nat → Prop) (i k : Nat) (l : Literal)
    (h:LitAtStd Q i l) (hi:i < k) (hk:k < i+litSpan l) :
    ∃ c,Q (k-1) c ∧ (c=2 ∨ c=3 ∨ c=4) := by
  by_cases h0:k-1=i
  · rw [h0];exact ⟨signCode l.positive,h.1,by cases l.positive  <;> decide⟩
  · refine ⟨4,?_,Or.inr (Or.inr rfl)⟩
    have he:i+(k-1-i)=k-1 := by omega
    rw [←he]
    apply h.2.2  <;> unfold litSpan at hk  <;> omega

theorem literal_starts_at_boundary (Q : Nat → Nat → Prop) (e k : Nat)
    (h:ClauseView Q e) (hk:0 < k) (hke:k < e)
    (hb:Q (k-1) 0 ∨ Q (k-1) 5) :
    ∃ l,LitAtStd Q k l ∧ k+litSpan l ≤ e := by
  obtain ⟨c,hc⟩:=h.2.2.2.2.1 k hke.le
  rcases h.2.2.2.2.2 k c hc with h0|h1|⟨i,l,hl,hi,hlo,hhi,hend⟩
  · omega
  · omega
  · have he:i=k := by
      by_contra hn
      obtain ⟨d,hd,hd'⟩:=literal_prev_code Q i k l hl (by omega) (by unfold litSpan;omega)
      rcases hb with h0|h5
      · have he:=h.2.2.2.1 (k-1) d 0 hd h0
        omega
      · have he:=h.2.2.2.1 (k-1) d 5 hd h5
        omega
    subst i
    exact ⟨l,hl,by unfold litSpan;omega⟩

inductive LiteralPartition (Q : Nat → Nat → Prop) : Nat → Nat → List Literal → Prop
  | done (k : Nat) : LiteralPartition Q k k []
  | next (k e : Nat) (l : Literal) (ls : List Literal) :
      LitAtStd Q k l → k+litSpan l ≤ e → LiteralPartition Q (k+litSpan l) e ls → LiteralPartition Q k e (l::ls)

theorem literal_partition_boundary (Q : Nat → Nat → Prop) (e k : Nat)
    (h:ClauseView Q e) (hk:0 < k) (hke:k ≤ e) (hb:Q (k-1) 0 ∨ Q (k-1) 5) :
    ∃ ls,LiteralPartition Q k e ls := by
  generalize hm:e-k=m
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih=>
    by_cases he:k=e
    · subst k;exact ⟨[],.done _⟩
    · obtain ⟨l,hl,hle⟩:=literal_starts_at_boundary Q e k h hk (by omega) hb
      have hprev : Q (k+litSpan l-1) 5 := by
        rw [show k+litSpan l-1=k+l.zeroBasedName+2 by unfold litSpan;omega]
        exact hl.2.1
      have hless : e-(k+litSpan l) < m := by unfold litSpan at *;omega
      obtain ⟨ls,hls⟩:=ih _ hless _ (by unfold litSpan;omega) hle (Or.inr hprev) rfl
      exact ⟨l::ls,.next k e l ls hl hle hls⟩

theorem clause_literal_partition (Q : Nat → Nat → Prop) (L : Nat) (hc:ClauseGrammarI M L Q) :
    ∃ e ls,e+1=L ∧ LiteralPartition Q 1 e ls := by
  obtain ⟨e,he,hview⟩:=clause_view Q L hc
  obtain ⟨ls,hls⟩:=literal_partition_boundary Q e 1 hview (by decide) hview.1 (Or.inl hview.2.1)
  exact ⟨e,ls,he,hls⟩

#print axioms rawLiteral_std
#print axioms literal_to_raw
#print axioms clause_view
#print axioms literal_span_code
#print axioms literal_interior_code
#print axioms literal_prev_code
#print axioms literal_starts_at_boundary
#print axioms literal_partition_boundary
#print axioms clause_literal_partition
end
end PaperI.StandardLiteralPartition
