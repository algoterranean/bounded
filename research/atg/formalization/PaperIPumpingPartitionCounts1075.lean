import PaperIDFACountSegment

/-! Count addition for three actual disjoint supplied masks covering the
whole old row interval. The only induction formula compares three supplied
one-hot prefix rows, with no count totality or bit-count function assumed. -/
namespace PaperI.DenseRank1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 2000000

def tripleEnv {α:Type u}(A B C:α):Nat→α:=fun j=>if j=0 then A else if j=1 then B else C

def partitionFormula : Formula :=
  let t:=free 0
  let h:=free 1
  (all h fun a=>all h fun b=>all h fun c=>
    imp (atRow (succ h) t a 0)
      (imp (atRow (succ h) t b 1)
        (imp (atRow (succ h) t c 2)
          (eq (add (add a b) c) t)))) 0

theorem partition_sem (M:Model)(F:BasicFacts M)(h t:M.Num)(A B C:M.Str):
    Eval M (push t (fun _=>h)) (tripleEnv A B C) partitionFormula↔
      ∀ a b c,CountAt M h t a A→CountAt M h t b B→CountAt M h t c C→
        M.add (M.add a b) c=t :=by
  simp only [partitionFormula,tripleEnv,all,imp,atRow,addr,free,succ,one,mul,add,bit,
    eq,Eval,evalTerm,push,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,row,suc,CountAt,strict]
  constructor
  · intro hp a b c ha hb hc
    exact hp a ((F.B11 _ _).mpr ha.1) b ((F.B11 _ _).mpr hb.1)
      c ((F.B11 _ _).mpr hc.1) ha.2 hb.2 hc.2
  · intro hp a ha b hb c hc hA hB hC
    exact hp a b c ⟨(F.B11 _ _).mp ha,hA⟩ ⟨(F.B11 _ _).mp hb,hB⟩ ⟨(F.B11 _ _).mp hc,hC⟩

variable {M:Model}(F:BasicFacts M)(B:Satisfies M V0.Axiom)(S:SEnv M)
include F B S

theorem partition_prefix_counts {h t a b c:M.Num}{X Y Z P Q R:M.Str}
    (HP:CountRows M h X P)(HQ:CountRows M h Y Q)(HR:CountRows M h Z R)
    (part:∀ i,strict M i h→
      (M.bit i X∧¬M.bit i Y∧¬M.bit i Z)∨
      (¬M.bit i X∧M.bit i Y∧¬M.bit i Z)∨
      (¬M.bit i X∧¬M.bit i Y∧M.bit i Z))
    (ht:M.le t h)(ha:CountAt M h t a P)(hb:CountAt M h t b Q)(hc:CountAt M h t c R):
    M.add (M.add a b) c=t:=by
  have H:=bounded_induction F B partitionFormula (fun _=>h) (tripleEnv P Q R) t
    (by
      apply (partition_sem M F h M.zero P Q R).mpr
      intro u v w hu hv hw
      have h0:strict M M.zero (suc M h):=(F.B11 _ _).mp (F.B9 _)
      have he1:=count_unique F B S HP (F.B9 _) hu ⟨h0,HP.2.1⟩
      have he2:=count_unique F B S HQ (F.B9 _) hv ⟨h0,HQ.2.1⟩
      have he3:=count_unique F B S HR (F.B9 _) hw ⟨h0,HR.2.1⟩
      rw [he1,he2,he3,F.B3,F.B3])
    (by
      intro i hi hIH
      have hiH:=strict_le_trans F B S _ _ _ hi ht
      obtain ⟨u,hu⟩:=count_exists F B S HP hiH.1
      obtain ⟨v,hv⟩:=count_exists F B S HQ hiH.1
      obtain ⟨w,hw⟩:=count_exists F B S HR hiH.1
      have hSum: M.add (M.add u v) w=i:=(partition_sem M F h i P Q R).mp hIH u v w hu hv hw
      apply (partition_sem M F h (suc M i) P Q R).mpr
      intro u' v' w' hu' hv' hw'
      have h1:=count_step F B S HP hiH hu hu'
      have h2:=count_step F B S HQ hiH hv hv'
      have h3:=count_step F B S HR hiH hw hw'
      rcases part i hiH with h|h|h
      · rw [h1.1 h.1,h2.2 h.2.1,h3.2 h.2.2,suc_add F B S,suc_add F B S,hSum]
      · rw [h1.2 h.1,h2.1 h.2.1,h3.2 h.2.2,F.B4,suc_add F B S,hSum]
      · rw [h1.2 h.1,h2.2 h.2.1,h3.1 h.2.2,F.B4,hSum])
  exact (partition_sem M F h t P Q R).mp H a b c ha hb hc

theorem partition_total_counts {h a b c:M.Num}{X Y Z P Q R:M.Str}
    (HP:CountRows M h X P)(HQ:CountRows M h Y Q)(HR:CountRows M h Z R)
    (part:∀ i,strict M i h→
      (M.bit i X∧¬M.bit i Y∧¬M.bit i Z)∨
      (¬M.bit i X∧M.bit i Y∧¬M.bit i Z)∨
      (¬M.bit i X∧¬M.bit i Y∧M.bit i Z))
    (ha:CountAt M h h a P)(hb:CountAt M h h b Q)(hc:CountAt M h h c R):
    M.add (M.add a b) c=h:=
  partition_prefix_counts F B S HP HQ HR part (le_refl F _) ha hb hc

#print axioms partition_sem
#print axioms partition_prefix_counts
#print axioms partition_total_counts
end
end PaperI.DenseRank1075
