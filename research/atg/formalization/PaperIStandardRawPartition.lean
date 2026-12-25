import PaperIOrdinaryVerifier

/-! A structural component of the remaining arbitrary standard raw parser
agreement: global clause-window coverage forces a genuine consecutive
clause partition, not merely a collection of overlapping windows. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.StandardRawPartition
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open PaperI.PrefixVerifier PaperI.PrefixReverse PaperI.PrefixTokens PaperI.PrefixStandard
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section

abbrev M := stdCanonical

theorem clause_starts_at_boundary (R : Nat→Nat→Prop) (N k : Nat)
    (hg:GlobalRawGrammar M R N) (hk:k<N)
    (hboundary:k=0∨R (k-1) 1) :
    ∃ L,0<L∧k+L≤N∧ClauseGrammarI M L (RawWindowCode M R k L) := by
  have hi : strict M k N := by change k≤N ∧ k≠N;omega
  have hcoord:=hg.2 k hi
  change ∃ start L : Nat,(0≤L∧0≠L)∧start≤k∧(k≤start+L∧k≠start+L)∧start+L≤N∧
    ClauseGrammarI M L (RawWindowCode M R start L) at hcoord
  obtain ⟨start,L,hpos,hs,hend,hL,hc⟩:=hcoord
  have hstart : start=k := by
    rcases hboundary with rfl|hprev
    · omega
    · by_contra hn
      have hlt:start<k := by omega
      let off : Nat:=k-1-start
      have hoff : off<L := by
        have hx : k<start+L := by
          change k≤start+L ∧ k≠start+L at hend
          omega
        dsimp [off];omega
      have he : start+off=k-1 := by dsimp [off];omega
      have hclose : RawWindowCode M R start L off M.one := by
        change (off≤L∧off≠L)∧R (start+off) 1
        exact ⟨⟨hoff.le,hoff.ne⟩,by rwa [he]⟩
      let s : SEnv M:=fun _=>⟨[],Or.inl rfl⟩
      let F:=basic_facts M std_satisfies_V0 s
      obtain ⟨ep,hep,_,_,_,_,hunique⟩:=clause_delimitersI F std_satisfies_V0 s L _ hc
      have hOff:=hunique off hclose
      let epN : Nat:=ep
      change epN+1=L at hep
      have hEnd : k<start+L := by
        change k≤start+L ∧ k≠start+L at hend
        omega
      change off=epN at hOff
      rw [←hOff] at hep
      omega
  subst start
  exact ⟨L,by omega,hL,hc⟩

inductive Partition (R : Nat→Nat→Prop) : Nat→Nat→Prop
  | done (k : Nat) : Partition R k k
  | next (k n L : Nat) : 0<L→
      ClauseGrammarI M L (RawWindowCode M R k L)→
      Partition R (k+L) n→Partition R k n

theorem partition_from_boundary (R : Nat→Nat→Prop) (N k : Nat)
    (hg:GlobalRawGrammar M R N) (hk:k≤N)
    (hboundary:k=0∨R (k-1) 1) : Partition R k N := by
  generalize hmeasure : N-k=m
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih=>
    by_cases he:k=N
    · subst k; exact .done _
    · have hlt : k<N := lt_of_le_of_ne hk he
      obtain ⟨L,hL,hkl,hc⟩:=clause_starts_at_boundary R N k hg hlt hboundary
      let s : SEnv M:=fun _=>⟨[],Or.inl rfl⟩
      let F:=basic_facts M std_satisfies_V0 s
      obtain ⟨ep,hep,_,hclose,_,_,_⟩:=clause_delimitersI F std_satisfies_V0 s L _ hc
      let epN : Nat:=ep
      change epN+1=L at hep
      have hprev : R (k+L-1) 1 := by
        have hh : R (k+epN) 1:=hclose.2
        rw [show k+L-1=k+epN by omega]
        exact hh
      have hlt' : N-(k+L)<m := by omega
      exact .next k N L hL hc (ih _ hlt' _ hkl (Or.inr hprev) rfl)

theorem raw_global_partition (R : Nat→Nat→Prop) (N : Nat)
    (hg:GlobalRawGrammar M R N) : Partition R 0 N :=
  partition_from_boundary R N 0 hg (Nat.zero_le _) (Or.inl rfl)

#print axioms clause_starts_at_boundary
#print axioms partition_from_boundary
#print axioms raw_global_partition
end
end PaperI.StandardRawPartition
