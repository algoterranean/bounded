import PaperIPumpingPartitionCounts1075
import PaperIDFACountMaskStep
namespace ATG.PaperIPumpingCardinal1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open PaperI.DenseRank1075
noncomputable section
set_option maxHeartbeats 2500000

def unionFormula:Formula :=
  let t:=free 0;let h:=free 1
  (all h fun a=>all h fun b=>all h fun c=>
    imp (atRow (succ h) t a 0)
      (imp (atRow (succ h) t b 1)
        (imp (atRow (succ h) t c 2) (eq (add a b) c)))) 0
theorem union_sem (M:Model)(F:BasicFacts M)(h t:M.Num)(A B C:M.Str):
    Eval M (push t (fun _=>h)) (tripleEnv A B C) unionFormula↔
      ∀ a b c,CountAt M h t a A→CountAt M h t b B→CountAt M h t c C→M.add a b=c:=by
  simp only [unionFormula,tripleEnv,all,imp,atRow,addr,free,succ,one,mul,add,bit,
    eq,Eval,evalTerm,push,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,row,suc,CountAt,strict]
  constructor
  · intro hp a b c ha hb hc
    exact hp a ((F.B11 _ _).mpr ha.1) b ((F.B11 _ _).mpr hb.1)
      c ((F.B11 _ _).mpr hc.1) ha.2 hb.2 hc.2
  · intro hp a ha b hb c hc hA hB hC
    exact hp a b c ⟨(F.B11 _ _).mp ha,hA⟩ ⟨(F.B11 _ _).mp hb,hB⟩ ⟨(F.B11 _ _).mp hc,hC⟩

variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss

theorem disjoint_union_prefix {h t a b c:M.Num}{X Y Z P Q R:M.Str}
    (HP:CountRows M h X P)(HQ:CountRows M h Y Q)(HR:CountRows M h Z R)
    (part:∀ i,strict M i h→
      (M.bit i X∧¬M.bit i Y∧M.bit i Z)∨
      (¬M.bit i X∧M.bit i Y∧M.bit i Z)∨
      (¬M.bit i X∧¬M.bit i Y∧¬M.bit i Z))
    (ht:M.le t h)(ha:CountAt M h t a P)(hb:CountAt M h t b Q)(hc:CountAt M h t c R):M.add a b=c:=by
  have H:=bounded_induction F HV unionFormula (fun _=>h) (tripleEnv P Q R) t
    (by
      apply (union_sem M F h M.zero P Q R).mpr
      intro u v w hu hv hw
      have h0:strict M M.zero (suc M h):=(F.B11 _ _).mp (F.B9 _)
      have he1:=count_unique F HV ss HP (F.B9 _) hu ⟨h0,HP.2.1⟩
      have he2:=count_unique F HV ss HQ (F.B9 _) hv ⟨h0,HQ.2.1⟩
      have he3:=count_unique F HV ss HR (F.B9 _) hw ⟨h0,HR.2.1⟩
      rw [he1,he2,he3,F.B3])
    (by
      intro i hi hIH
      have hiH:=strict_le_trans F HV ss _ _ _ hi ht
      obtain ⟨u,hu⟩:=count_exists F HV ss HP hiH.1
      obtain ⟨v,hv⟩:=count_exists F HV ss HQ hiH.1
      obtain ⟨w,hw⟩:=count_exists F HV ss HR hiH.1
      have hSum: M.add u v=w:=(union_sem M F h i P Q R).mp hIH u v w hu hv hw
      apply (union_sem M F h (suc M i) P Q R).mpr
      intro u' v' w' hu' hv' hw'
      have h1:=count_step F HV ss HP hiH hu hu'
      have h2:=count_step F HV ss HQ hiH hv hv'
      have h3:=count_step F HV ss HR hiH hw hw'
      rcases part i hiH with h|h|h
      · rw [h1.1 h.1,h2.2 h.2.1,h3.1 h.2.2,suc_add F HV ss,hSum]
      · rw [h1.2 h.1,h2.1 h.2.1,h3.1 h.2.2,F.B4,hSum]
      · rw [h1.2 h.1,h2.2 h.2.1,h3.2 h.2.2,hSum])
  exact (union_sem M F h t P Q R).mp H a b c ha hb hc

theorem count_initial {h:M.Num}{X P:M.Str}(HP:CountRows M h X P):CountAt M h M.zero M.zero P :=
  ⟨(F.B11 _ _).mp (F.B9 _),HP.2.1⟩

theorem one_more_bit {h j a b:M.Num}{X Y C D:M.Str}
    (HC:CountRows M h X C)(HD:CountRows M h Y D)(hj:strict M j h)
    (he:∀ i,strict M i h→(i=j→¬M.bit i X∧M.bit i Y)∧
        (i≠j→(M.bit i X↔M.bit i Y)))
    (ha:CountAt M h h a C)(hb:CountAt M h h b D):b=suc M a:=by
  have hbound:M.le (M.add M.zero h) h:=by rw [zero_add F HV ss];exact le_refl F _
  have hD:=count_segment_compare F HV ss HC HD hbound hbound
    (count_initial F HV ss HC) (count_initial F HV ss HD)
    (d:=j) (fun i hi=>by simpa only [zero_add F HV ss] using he i hi)
    h (le_refl F _) a b (by simpa only [zero_add F HV ss] using ha)
      (by simpa only [zero_add F HV ss] using hb)
  rcases hD with ⟨hL,_⟩|⟨_,hEq⟩
  · exact False.elim (hj.2 (F.B7 _ _ hj.1 hL))
  · simpa only [F.B3] using hEq

theorem repeated_segment_count {h a b c:M.Num}{X Y C D:M.Str}
    (HC:CountRows M h X C)(HD:CountRows M (M.add h h) Y D)
    (hBits:∀ i,strict M i h→(M.bit i X↔M.bit i Y)∧(M.bit i X↔M.bit (M.add h i) Y))
    (ha:CountAt M h h a C)(hb:CountAt M (M.add h h) h b D)(hc:CountAt M (M.add h h) (M.add h h) c D):
    c=M.add a a:=by
  have h0:M.le (M.add M.zero h) h:=by rw [zero_add F HV ss];exact le_refl F _
  have h1:M.le (M.add M.zero h) (M.add h h):=by rw [zero_add F HV ss];exact F.B8 _ _
  have hD:=count_segment_compare F HV ss HC HD h0 h1
    (count_initial F HV ss HC) (count_initial F HV ss HD)
    (d:=h) (fun i hi=>⟨fun e=>False.elim (hi.2 e),fun _=>by
      simpa only [zero_add F HV ss] using (hBits i hi).1⟩)
    h (le_refl F _) a b (by simpa only [zero_add F HV ss] using ha)
      (by simpa only [zero_add F HV ss] using hb)
  have he:b=a:=by
    rcases hD with ⟨_,he⟩|⟨hlt,_⟩
    · simpa only [F.B3] using he
    · exact False.elim (hlt.2 rfl)
  have hD2:=count_segment_compare F HV ss HC HD h0 (le_refl F (M.add h h))
    (count_initial F HV ss HC) hb
    (d:=h) (fun i hi=>⟨fun e=>False.elim (hi.2 e),fun _=>by
      simpa only [zero_add F HV ss] using (hBits i hi).2⟩)
    h (le_refl F _) a c (by simpa only [zero_add F HV ss] using ha) hc
  rcases hD2 with ⟨_,hEq⟩|⟨hlt,_⟩
  · simpa only [F.B3,he] using hEq
  · exact False.elim (hlt.2 rfl)

#print axioms union_sem
#print axioms disjoint_union_prefix
#print axioms count_initial
#print axioms one_more_bit
#print axioms repeated_segment_count
end
end ATG.PaperIPumpingCardinal1076
