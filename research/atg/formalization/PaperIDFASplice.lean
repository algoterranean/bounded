import PaperIDFAUnique

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)

def spliceBit : Formula :=
  (existsN (free 2) fun t=>existsN (free 1) fun r=>
    and (lt r (free 1)) (and (eq (free 0) (addr (free 1) t r))
      (or (and (le t (free 3)) (atRow (free 1) t r 0))
        (and (not (le t (free 3))) (atRow (free 1) (add t (free 4)) r 0))))) 0

def spliceEnv (m h i d : M.Num) : NEnv M :=
  fun k=>if k=0 then m else if k=1 then h else if k=2 then i else d

theorem spliceBit_sem (M : Model) (v m h i d : M.Num) (H : M.Str) :
    Eval M (push v (spliceEnv m h i d)) (fun _=>H) spliceBit ↔
      ∃ t r,M.le t h∧strict M r m∧v=M.add (M.mul t m) r∧
        ((M.le t i ∧row M m t r H)∨(¬M.le t i∧row M m (M.add t d) r H)) := by
  simp only [spliceBit,existsN,NativeFormula.and,NativeFormula.or,NativeFormula.not,lt,le,eq,atRow,addr,add,mul,bit,free,
    Eval,evalTerm,push,spliceEnv,if_true,if_false,
    show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    row,strict]
  grind

include F B S
theorem splice_rows (m h i d : M.Num) (H : M.Str) :
    ∃ K : M.Str,M.le (M.length K) (M.mul (suc M h) m) ∧
      ∀ t,M.le t h→∀ r,strict M r m→
        (row M m t r K↔(if M.le t i then row M m t r H else row M m (M.add t d) r H)) := by
  classical
  obtain ⟨K,hLen,hBit⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B spliceBit
    (spliceEnv m h i d) (fun _=>H) (M.mul (suc M h) m)
  refine ⟨K,hLen,?_⟩
  intro t ht r hr
  unfold row at *
  rw [hBit _ (rect_inside_general F B S _ _ _ _ ht hr),spliceBit_sem]
  constructor
  · rintro ⟨u,v,hu,hv,he,hh⟩
    obtain ⟨he1,he2⟩:=rect_unique_general F B S _ _ _ _ _ hr hv he
    subst u;subst v
    rcases hh with ⟨hh,hb⟩|⟨hh,hb⟩
    · simpa [hh] using hb
    · simpa [hh] using hb
  · intro hb
    refine ⟨t,r,ht,hr,rfl,?_⟩
    by_cases hi : M.le t i
    · exact Or.inl ⟨hi,by simpa [hi] using hb⟩
    · exact Or.inr ⟨hi,by simpa [hi] using hb⟩

theorem shift_add (t a d : M.Num) :
    M.add (M.add t a) d=M.add (M.add t d) a := by
  rw [add_assoc F B S,add_comm F B S a d,←add_assoc F B S]

theorem add_strict_right (a b c : M.Num) (h : strict M a b) :
    strict M (M.add a c) (M.add b c) := by
  rw [add_comm F B S a c,add_comm F B S b c]
  exact add_strict_left F B S _ _ _ h

theorem splice_correct {m s i j r : M.Num} {D0 D1 A H : M.Str}
    (hv : Valid M m s D0 D1 A) (hH : PRun M m s m m D0 D1 H)
    (hi : M.le i m) (hj : M.le j m) (hij : strict M i j)
    (hr : strict M r m) (hri : row M m i r H) (hrj : row M m j r H)
    (hAcc : Accept M m (M.add m m) A H) :
    ∃ a K,strict M a m∧PRun M m s a m D0 D1 K∧Accept M m (M.add a m) A K := by
  classical
  obtain ⟨d,hd⟩:=(le_difference F B S i j).mp hij.1
  have hd0:d≠M.zero := by intro hz; have := hd; rw [hz,F.B3] at this; exact hij.2 this
  have hdm : M.le d m := by
    apply le_trans F B S d j m _ hj
    rw [←hd,add_comm F B S]
    exact F.B8 _ _
  obtain ⟨a,ha⟩:=(le_difference F B S d m).mp hdm
  rw [add_comm F B S] at ha
  have ham : strict M a m := by
    refine ⟨ha ▸ F.B8 a d,?_⟩
    intro he
    have hh : M.add a d=M.add a M.zero := by rw [ha,F.B3,he]
    exact hd0 (add_cancel_left F B S _ _ _ hh)
  have hia : M.le i a := le_cancel_add_right F B S _ _ _ (by rw [hd,ha]; exact hj)
  let h:=M.add a m
  have hhm : M.add h d=M.add m m := by
    unfold h
    rw [shift_add F B S,ha]
  have hle : M.le h (M.add m m) := hhm ▸ F.B8 h d
  have hm0 : m≠M.zero := by
    intro he
    have hs0 : strict M s M.zero := he ▸ hv.1
    exact hs0.2 (F.B7 _ _ hs0.1 (F.B9 _))
  have hih : strict M i h := by
    have hah : strict M a h := by
      refine ⟨F.B8 _ _,?_⟩
      intro e
      change a=M.add a m at e
      exact hm0 (add_cancel_left F B S a m M.zero (by rw [F.B3,←e]))
    exact le_strict_trans F B S _ _ _ hia hah
  obtain ⟨K,hKlen,hK⟩:=splice_rows F B S m h i d H
  have hz : row M m M.zero s K := by
    apply (hK _ (F.B9 _) _ hv.1).mpr
    simpa [F.B9] using hH.2.1
  have hOH : ∀ t,M.le t h→OneHot M m t K := by
    intro t ht
    by_cases hti : M.le t i
    · have htt:=le_trans F B S _ _ _ ht hle
      obtain ⟨u,hu,hb,huni⟩:=hH.2.2.1 t htt
      refine ⟨u,hu,?_,?_⟩
      · exact (hK t ht u hu).mpr (by simpa [hti] using hb)
      · intro v hv hvb
        exact huni v hv (by simpa [hti] using (hK t ht v hv).mp hvb)
    · have htt : M.le (M.add t d) (M.add m m) := by rw [←hhm];exact add_le_add_right F B S _ _ _ ht
      obtain ⟨u,hu,hb,huni⟩:=hH.2.2.1 _ htt
      refine ⟨u,hu,?_,?_⟩
      · exact (hK t ht u hu).mpr (by simpa [hti] using hb)
      · intro v hv hvb
        exact huni v hv (by simpa [hti] using (hK t ht v hv).mp hvb)
  have hTrans : ∀ t,strict M t h→∀ u,strict M u m→∀ v,strict M v m→
      row M m t u K→row M m (suc M t) v K→
      (M.le a t→row M m u v D1)∧(¬M.le a t→row M m u v D0) := by
    intro t ht u hu v hvv hU hV
    have hst := suc_le_of_strict F _ _ ht
    by_cases hti : M.le t i
    · by_cases hsti : M.le (suc M t) i
      · have hti' : strict M t i := strict_le_trans F B S _ _ _ ⟨F.B8 _ _,neq_suc_self F _⟩ hsti
        have hta : strict M t a := strict_le_trans F B S _ _ _ hti' hia
        have htm : strict M t m := strict_le_trans F B S _ _ _ hta ham.1
        have htm2 : strict M t (M.add m m) := strict_le_trans F B S _ _ _ htm (F.B8 _ _)
        have hU' : row M m t u H := by simpa [hti] using (hK t ht.1 u hu).mp hU
        have hV' : row M m (suc M t) v H := by simpa [hsti] using (hK _ hst v hvv).mp hV
        have he:=hH.2.2.2 t htm2 u hu v hvv hU' hV'
        exact ⟨fun hc=>False.elim (hta.2 (F.B7 _ _ hta.1 hc)),fun _=>he.2 (fun hc=>htm.2 (F.B7 _ _ htm.1 hc))⟩
      · have te : t=i := by
          by_cases e:t=i
          · exact e
          · exact False.elim (hsti (suc_le_of_strict F _ _ ⟨hti,e⟩))
        subst t
        have hi' : row M m i u H := by simpa [hti] using (hK i ht.1 u hu).mp hU
        have hEq : u=r := oneHot_equal (hH.2.2.1 i (le_trans F B S _ _ _ hi (F.B8 _ _))) hu hr hi' hri
        subst u
        have hj' : row M m (suc M j) v H := by
          have hh : row M m (M.add (suc M i) d) v H := by simpa [hsti] using (hK _ hst v hvv).mp hV
          rw [suc_add F B S,hd] at hh
          exact hh
        have hjlim : strict M j (M.add m m) := by
          have hmb : strict M m (M.add m m) := by
            refine ⟨F.B8 _ _,?_⟩; intro he
            exact hm0 (add_cancel_left F B S m m M.zero (by rw [F.B3,←he]))
          exact le_strict_trans F B S _ _ _ hj hmb
        have hE:=hH.2.2.2 j hjlim r hr v hvv hrj hj'
        have iffCond : M.le a i↔M.le m j := by
          rw [←ha,←hd]
          exact ⟨add_le_add_right F B S _ _ _,le_cancel_add_right F B S _ _ _⟩
        exact ⟨fun hc=>hE.1 (iffCond.mp hc),fun hc=>hE.2 (fun h'=>hc (iffCond.mpr h'))⟩
    · have hsti : ¬M.le (suc M t) i := fun h=>hti (le_trans F B S _ _ _ (F.B8 _ _) h)
      have hU' : row M m (M.add t d) u H := by simpa [hti] using (hK t ht.1 u hu).mp hU
      have hV' : row M m (suc M (M.add t d)) v H := by
        have hh : row M m (M.add (suc M t) d) v H := by simpa [hsti] using (hK _ hst v hvv).mp hV
        rwa [suc_add F B S] at hh
      have hl : strict M (M.add t d) (M.add m m) := by rw [←hhm];exact add_strict_right F B S _ _ _ ht
      have hE:=hH.2.2.2 _ hl u hu v hvv hU' hV'
      have iffCond : M.le a t↔M.le m (M.add t d) := by
        rw [←ha];exact ⟨add_le_add_right F B S _ _ _,le_cancel_add_right F B S _ _ _⟩
      exact ⟨fun hc=>hE.1 (iffCond.mp hc),fun hc=>hE.2 (fun h'=>hc (iffCond.mpr h'))⟩
  refine ⟨a,K,ham,⟨hKlen,hz,hOH,hTrans⟩,?_⟩
  obtain ⟨u,hu,hb,hA⟩:=hAcc
  refine ⟨u,hu,?_,hA⟩
  apply (hK h (le_refl F _) u hu).mpr
  have hnot : ¬M.le h i := fun hh=>hih.2 (F.B7 _ _ hih.1 hh)
  simpa [hnot,hhm] using hb

theorem php_implies_nfin (hp : PHP M) : NFin M := by
  rintro ⟨m,s,D0,D1,A,hV,hAll⟩
  obtain ⟨H,hH,hC⟩:=hAll m m (le_refl F _) (le_refl F _)
  have hOH : ∀ i,M.le i m→OneHot M m i H :=
    fun i hi=>hH.2.2.1 i (le_trans F B S _ _ _ hi (F.B8 _ _))
  obtain ⟨i,j,r,hi,hj,hij,hr,hri,hrj⟩:=hp m H hOH
  obtain ⟨a,K,ha,hK,hAcc⟩:=splice_correct F B S hV hH hi hj hij hr hri hrj (hC.mpr rfl)
  obtain ⟨L,hL,hCL⟩:=hAll a m ha.1 (le_refl F _)
  exact ha.2 (hCL.mp ((acceptance_unique F B hV hK hL).mp hAcc))

#print axioms spliceBit_sem
#print axioms splice_rows
#print axioms shift_add
#print axioms add_strict_right
#print axioms splice_correct
#print axioms php_implies_nfin
end
end PaperI.RelDFA
