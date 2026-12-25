import TV0ActualModRows
import PaperIIINativeOnly

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIINativeOnly PaperI.NativeFormula
noncomputable section

def mcvpOutputFormula (m : Nat) : Formula :=
  (or (eq (free 0) (mul (succ (free 1)) (numeral m)))
    (existsN (free 1) fun i=>existsN (numeral m) fun x=>
      and (lt x (numeral m))
        (and (eq (free 0) (addr m i x)) (bit (pairE i x) 0)))) 0

variable {M : Model} (F : BasicFacts M) (H : Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem mcvpOutput_sem (m : Nat) (r j : M.Num) (Y : M.Str) :
    Eval M (pairEnv j r) (fun _=>Y) (mcvpOutputFormula m) ↔
    j=area M r m ∨ ∃ i,M.le i r ∧ ∃ x<m,
      j=index M i m x ∧ M.bit (pairM M i (nv M x)) Y := by
  simp only [mcvpOutputFormula,PaperI.NativeFormula.or,eq,mul,succ,numeral,free,existsN,
    PaperI.NativeFormula.and,lt,addr,add,bit,pairE,Eval,evalTerm,pairT_model,push,pairEnv,
    evalNatTerm_generic,area,suc,index]
  constructor
  · rintro (hm|⟨i,hi,x,_,hx,he,hy⟩)
    · exact Or.inl hm
    · obtain ⟨X,hX,rfl⟩ := numeral_strict_exhaust F x m hx
      exact Or.inr ⟨i,hi,X,hX,he,hy⟩
  · rintro (hm|⟨i,hi,x,hx,he,hy⟩)
    · exact Or.inl hm
    · have hx' := (numeral_lt F x m).mpr hx
      exact Or.inr ⟨i,hi,nv M x,hx'.1,hx',he,hy⟩

theorem mcvpOutput_build (m : Nat) (r : M.Num) (Y : M.Str) :
    ∃ Z : M.Str,M.length Z=suc M (area M r m) ∧ M.bit (area M r m) Z ∧
        ∀ i,M.le i r→∀ x<m,M.bit (index M i m x) Z ↔ M.bit (pairM M i (nv M x)) Y := by
  obtain ⟨Z,hLen,hZ⟩ := comprehension_of_satisfies M H (mcvpOutputFormula m)
    (fun _=>r) (fun _=>Y) (suc M (area M r m))
  have hbits (j : M.Num) (hj : M.le j (area M r m)) :
      M.bit j Z ↔ j=area M r m ∨ ∃ i,M.le i r ∧ ∃ x<m,
        j=index M i m x ∧ M.bit (pairM M i (nv M x)) Y := by
    rw [hZ _ ((F.B11 _ _).mp hj)]
    have he : push j (fun _=>r)=pairEnv j r := by funext i; cases i <;> rfl
    rw [he,mcvpOutput_sem F H s]
  have hmark : M.bit (area M r m) Z := (hbits _ (le_refl F _)).mpr (Or.inl rfl)
  refine ⟨Z,F.B7 _ _ hLen (suc_le_of_strict F _ _ (F.L1 _ _ hmark)),hmark,?_⟩
  intro i hi x hx
  have hlt : strict M (index M i m x) (area M r m) :=
    rect_inside F H s i r (nv M x) m hi ((numeral_lt F x m).mpr hx)
  rw [hbits (index M i m x) hlt.1]
  constructor
  · rintro (he|⟨j,hj,y,hy,he,hbit⟩)
    · exact False.elim (hlt.2 he)
    · obtain ⟨he1,he2⟩ := rect_unique F H s i j (nv M x) (nv M y) m
        ((numeral_lt F x m).mpr hx) ((numeral_lt F y m).mpr hy) he
      have hxy := (numeral_eq F _ _).mp he2
      rwa [←he1,←hxy] at hbit
  · intro h
    exact Or.inr ⟨i,hi,x,hx,rfl,h⟩

/-- Actual full modular-prefix totality from the literal Cook–Nguyen
    monotone circuit value axiom, in ANY model, including nonstandard. -/
theorem TV0_modSem (m : Nat) (hm : 0<m) (r : M.Num) (X : M.Str)
    (hTV : Satisfies M TV0Axiom) : ∃ Z,ModSem M m r X Z := by
  obtain ⟨Y,hzero,hrow,hstep⟩ := modRows_all F H s m hm r X hTV
  obtain ⟨Z,hlen,hmark,hZ⟩ := mcvpOutput_build F H s m r Y
  refine ⟨Z,hlen,hmark,(hZ M.zero (F.B9 _) 0 hm).mpr hzero,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,hA⟩ := hrow i hi
    exact ⟨a,ha,fun x hx=>(hZ i hi x hx).trans (hA x hx)⟩
  · intro i hi a ha b hb hA hB
    exact hstep i hi a ha b hb ((hZ i hi.1 a ha).mp hA)
      ((hZ _ (suc_le_of_strict F _ _ hi) b hb).mp hB)

theorem TV0_satisfies_nativeOnly (M : Model) (hTV : Satisfies M TV0Axiom)
    (m : Nat) (hm : 0<m) (n : NEnv M) (s : SEnv M) :
    Holds M n s (nativeOnly m) := by
  have HV : Satisfies M V0.Axiom := fun z hz n s=>hTV z (Or.inl hz) n s
  let F := basic_facts M HV s
  obtain ⟨Z,hZ⟩ := TV0_modSem F HV s m hm (n 0) (s 0) hTV
  apply (nativeOnly_iff M HV m hm n s).mpr
  refine ⟨Z,?_⟩
  apply (modAt_general M m 1 0 n (push Z s)).mpr
  exact (mod_semantics F m hm n (fun i=>if i=0 then s 0 else Z)).mpr hZ

#print axioms mcvpOutput_sem
#print axioms mcvpOutput_build
#print axioms TV0_modSem
#print axioms TV0_satisfies_nativeOnly
end
end ATG.GuardedResourcePrograms
