import PaperIPumpingCardinal1076
namespace ATG.PaperIPumpingCardinal1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open PaperI.NativeFormula PaperI.DenseRank1075
noncomputable section
set_option maxHeartbeats 2500000

def MaskedBijection (M:Model)(h l:M.Num)(X Y E:M.Str):Prop :=
  (∀ r,strict M r h→M.bit r X→∃ s,strict M s l∧M.bit s Y∧row M l r s E) ∧
  (∀ s,strict M s l→M.bit s Y→∃ r,strict M r h∧M.bit r X∧row M l r s E) ∧
  (∀ r s t,strict M r h→M.bit r X→strict M s l→M.bit s Y→strict M t l→M.bit t Y→
    row M l r s E→ row M l r t E→ s=t) ∧
  (∀ r t s,strict M r h→M.bit r X→strict M t h→M.bit t X→strict M s l→M.bit s Y→
    row M l r s E→ row M l t s E→ r=t)

-- Using actual bounded rank graphs (U is inverse X rank, V forward Y rank).
def MaskedRankFormula:Formula :=
  let i:=free 0;let j:=free 1;let h:=free 2;let l:=free 3;let b:=free 4
  (existsN h fun r=>existsN l fun s=>
    and (lt r h) (and (lt s l)
      (and (atRow h i r 0) (and (atRow l r s 1) (atRow b s j 2))))) 0

def rankEnv {M:Model}(h l b:M.Num):NEnv M :=fun i=>if i=0 then h else if i=1 then l else b
def rankStrings {M:Model}(U E V:M.Str):SEnv M :=fun i=>if i=0 then U else if i=1 then E else V

theorem masked_rank_sem (M:Model)(h l b i j:M.Num)(U E V:M.Str):
    Eval M (rectEnv i j (rankEnv h l b)) (rankStrings U E V) MaskedRankFormula ↔
    ∃ r s,strict M r h∧strict M s l∧row M h i r U∧row M l r s E∧row M b s j V:=by
  simp only [MaskedRankFormula,rankEnv,rankStrings,existsN,PaperI.NativeFormula.and,lt,atRow,addr,free,bit,mul,add,
    Eval,evalTerm,rectEnv,push,row,strict,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide]
  grind

variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss

theorem masked_bijection_ranks {h l a b:M.Num}{X Y E C D:M.Str}
    (HC:CountRows M h X C)(HD:CountRows M l Y D)
    (ha:CountAt M h h a C)(hb:CountAt M l l b D)
    (H:MaskedBijection M h l X Y E):
    ∃ Z:M.Str,RectBijection M a b Z:=by
  obtain ⟨U,_,hu,huEq⟩:=inverse_rank_table F HV ss HC ha
  obtain ⟨V,_,hv,hvEq⟩:=forward_rank_table F HV ss HD hb
  obtain ⟨Z,_,hZ⟩:=rect_emit F HV ss a b (rankEnv h l b) (rankStrings U E V) MaskedRankFormula
  have hRel (i j:M.Num)(hi:strict M i a)(hj:strict M j b):
      row M b i j Z ↔ ∃ r s,strict M r h∧strict M s l∧M.bit r X∧M.bit s Y∧
        CountAt M h r i C∧CountAt M l s j D∧row M l r s E:=by
    rw [hZ _ _ hi hj,masked_rank_sem]
    constructor
    · rintro ⟨r,s,hr,hs,hR,hE,hS⟩
      exact ⟨r,s,hr,hs,(huEq _ _ hi hr).mp hR |>.1,(hvEq _ _ hs hj).mp hS |>.1,
        (huEq _ _ hi hr).mp hR |>.2,(hvEq _ _ hs hj).mp hS |>.2,hE⟩
    · rintro ⟨r,s,hr,hs,hX,hY,hC,hD,hE⟩
      exact ⟨r,s,hr,hs,(huEq _ _ hi hr).mpr ⟨hX,hC⟩,hE,(hvEq _ _ hs hj).mpr ⟨hY,hD⟩⟩
  refine ⟨Z,⟨⟨?_,?_⟩,?_⟩⟩
  · intro i hi
    obtain ⟨r,hr,hR,_⟩:=hu i hi
    obtain ⟨hX,hC⟩:=(huEq _ _ hi hr).mp hR
    obtain ⟨s,hs,hY,hE⟩:=H.1 r hr hX
    obtain ⟨j,hj,hJ,_⟩:=hv s hs hY
    have hD:=(hvEq _ _ hs hj).mp hJ |>.2
    refine ⟨j,hj,(hRel _ _ hi hj).mpr ⟨r,s,hr,hs,hX,hY,hC,hD,hE⟩,?_⟩
    intro j' hj' hJ'
    obtain ⟨r',s',hr',hs',hX',hY',hC',hD',hE'⟩:=(hRel _ _ hi hj').mp hJ'
    have he:=active_rank_injective F HV ss HC hr'.1 hr.1 hX' hX hC' hC rfl
    subst r'
    have heS:=H.2.2.1 r s' s hr hX hs' hY' hs hY hE' hE
    subst s'
    exact count_unique F HV ss HD hs.1 hD' hD
  · intro i j v hi hj hv hI hJ
    obtain ⟨r,s,hr,hs,hX,hY,hC,hD,hE⟩:=(hRel _ _ hi hv).mp hI
    obtain ⟨r',s',hr',hs',hX',hY',hC',hD',hE'⟩:=(hRel _ _ hj hv).mp hJ
    have he:=active_rank_injective F HV ss HD hs'.1 hs.1 hY' hY hD' hD rfl
    subst s'
    have heR:=H.2.2.2 r r' s hr hX hr' hX' hs hY hE hE'
    subst r'
    exact count_unique F HV ss HC hr.1 hC hC'
  · intro j hj
    obtain ⟨s,hs,hY,hD⟩:=rank_surjective F HV ss HD (le_refl F _) hb hj
    obtain ⟨r,hr,hX,hE⟩:=H.2.1 s hs hY
    obtain ⟨i,hI⟩:=count_exists F HV ss HC hr.1
    have hi:=active_rank_lt F HV ss HC (le_refl F _) hr hX hI ha
    exact ⟨i,hi,(hRel _ _ hi hj).mpr ⟨r,s,hr,hs,hX,hY,hI,hD,hE⟩⟩

theorem masked_bijection_eq (PHP':PHP M){h l a b:M.Num}{X Y E C D:M.Str}
    (HC:CountRows M h X C)(HD:CountRows M l Y D)(ha:CountAt M h h a C)(hb:CountAt M l l b D)
    (H:MaskedBijection M h l X Y E):a=b:=by
  obtain ⟨Z,hZ⟩:=masked_bijection_ranks F HV ss HC HD ha hb H
  exact bijection_eq F HV ss PHP' hZ

#print axioms masked_rank_sem
#print axioms masked_bijection_ranks
#print axioms masked_bijection_eq
end
end ATG.PaperIPumpingCardinal1076
