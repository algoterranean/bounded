import SevenNativeTheory2423
namespace ATG.Lind3297
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVBoundedInduction
open ATG.BinaryPVInheritedInduction ATG.SevenNativeTheory2423
noncomputable section

def lenM (M : Structure) (a : M.Carrier) : M.Carrier := M.func .len ![a]
def succM (M : Structure) (a : M.Carrier) : M.Carrier := M.func .succ ![a]

/-- [z,x,m,b] with bound b; body [w,z,x,m,b]. Actual strict bounded
existential over formed score/witness verifier c. Out of range uses dummy. -/
def cutP (c : Code 3) : BForm 4 :=
  .someLE (.var 3)
    (.openF (.or (.not (.le (len (.var 1)) (.var 3)))
      (.eq (.app c ![.var 0,len (.var 1),.var 2]) one)))

theorem cutP_sigma (c : Code 3) : SigmaOne (cutP c) :=
  .someLE _ (.sharp (.openF _))

def A (M : Structure) (c : Code 3) (x b k : M.Carrier) : Prop :=
  ∃ w : M.Carrier, M.le w b ∧ M.func c ![w,k,x] = oneM M

theorem one_value (M : Structure) {n : Nat} (e : Env M n) :
    value M one e = oneM M := by
  simp only [oneM,one,succ,z,value,zeroM]
  congr 1
  funext i
  congr 1
  funext j
  exact Fin.elim0 j

theorem env5 (M : Structure) (w a x m b : M.Carrier) :
    extend w (extend a (![x,m,b] : Env M 3)) = ![w,a,x,m,b] := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases with
        | zero => rfl
        | succ i => rw [Fin.eq_zero i]; rfl

theorem cutP_sem (M : Structure) (c : Code 3)
    (a x m b : M.Carrier) (paid : M.le (zeroM M) b) :
    Holds M (extend a (![x,m,b] : Env M 3)) (bEmbed (cutP c)) ↔
      ¬ M.le (lenM M a) m ∨ A M c x b (lenM M a) := by
  rw [cutP,some_sem]
  change (∃ w : M.Carrier, M.le w b ∧
      Holds M (extend w (extend a (![x,m,b] : Env M 3)))
        (bEmbed (.openF (.or (.not (.le (len (.var 1)) (.var 3)))
          (.eq (.app c ![.var 0,len (.var 1),.var 2]) one))))) ↔ _
  simp only [env5,bEmbed,embedOpen,Holds,value,one_value,lenM]
  have lv : ∀ w : M.Carrier, value M (len (.var 1)) ![w,a,x,m,b] = M.func .len ![a] := by
    intro w
    change M.func .len (fun _ => a) = _
    congr 1
    funext i
    rw [Fin.eq_zero i]
    rfl
  have cv : ∀ w : M.Carrier,
      (fun i => value M (![.var 0, len (.var 1), .var 2] i) ![w,a,x,m,b]) =
        ![w,M.func .len ![a],x] := by
    intro w
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => exact lv w
      | succ i => rw [Fin.eq_zero i];rfl
  simp only [lv,cv]
  change (∃ w : M.Carrier, M.le w b ∧
     (¬ M.le (M.func .len ![a]) m ∨ M.func c ![w,M.func .len ![a],x]=oneM M)) ↔ _
  constructor
  · rintro ⟨w,hw,h|h⟩
    · exact Or.inl h
    · exact Or.inr ⟨w,hw,h⟩
  · rintro (h|⟨w,hw,h⟩)
    · exact ⟨zeroM M,paid,Or.inl h⟩
    · exact ⟨w,hw,Or.inr h⟩

/-- Actual archived SigmaOne PIND formula gives an adjacent frontier on
any numerical interval for which the cutoff is a represented bitlength.
All arithmetic hypotheses below are true-open standard identities.
No full successor-induction axiom and no cryptographic operation. -/
theorem represented_adjacent (M : Structure) (c : Code 3)
    (x m b pad : M.Carrier)
    (paid : M.le (zeroM M) b)
    (zeroLen : lenM M (zeroM M) = zeroM M)
    (halfLen : ∀ a, a ≠ zeroM M → lenM M a = succM M (lenM M (halfM M a)))
    (halfBound : ∀ a, M.le (lenM M a) m → M.le (lenM M (halfM M a)) m)
    (padLen : lenM M pad = m) (reflm : M.le m m)
    (initial : A M c x b (zeroM M))
    (last : ¬ A M c x b m)
    (hp : Holds M (![x,m,b] : Env M 3) (bpind (cutP c))) :
    ∃ k, M.le k m ∧ A M c x b k ∧ ¬ A M c x b (succM M k) := by
  classical
  by_contra h
  have step : ∀ k, M.le k m → A M c x b k → A M c x b (succM M k) := by
    intro k hk ha
    by_contra hn
    exact h ⟨k,hk,ha,hn⟩
  have allP := (bpind_sem M _ _).mp hp
  have base : Holds M (extend (zeroM M) (![x,m,b] : Env M 3)) (bEmbed (cutP c)) :=
    (cutP_sem M c _ _ _ _ paid).mpr (Or.inr (zeroLen.symm ▸ initial))
  have next : ∀ a : M.Carrier,
      Holds M (extend (halfM M a) (![x,m,b] : Env M 3)) (bEmbed (cutP c)) →
      Holds M (extend a (![x,m,b] : Env M 3)) (bEmbed (cutP c)) := by
    intro a ha
    apply (cutP_sem M c _ _ _ _ paid).mpr
    by_cases hz : a = zeroM M
    · right
      rw [hz,zeroLen]
      exact initial
    by_cases hb : M.le (lenM M a) m
    · have hh := (cutP_sem M c _ _ _ _ paid).mp ha
      have hle := halfBound a hb
      rcases hh with hh | hh
      · exact False.elim (hh hle)
      · right
        rw [halfLen a hz]
        exact step _ hle hh
    · exact Or.inl hb
  have hd := (cutP_sem M c _ _ _ _ paid).mp (allP base next pad)
  rw [padLen] at hd
  exact hd.elim (fun h => h reflm) last

theorem closeAll_elim (M : Structure) :
    {n : Nat} → (p : Form n) → Holds M Fin.elim0 (closeAll p) →
      ∀ e : Env M n, Holds M e p
  | 0,p,h,e => by
    have he : e = Fin.elim0 := by funext i;exact Fin.elim0 i
    simpa [he] using h
  | n+1,p,h,e => by
    have hh := closeAll_elim M (.all p) h (fun i=>e i.succ)
    have hz : extend (e 0) (fun i=>e i.succ) = e := by
      funext i
      cases i using Fin.cases <;> rfl
    change ∀ a : M.Carrier, Holds M (extend a (fun i=>e i.succ)) p at hh
    simpa only [hz] using hh (e 0)

/-- The PIND hypothesis is discharged by actual named S2PlusExtra models,
not a freestanding induction hypothesis. True-open elementary arithmetic
laws are left explicit (all hold in the standard model). -/
theorem actual_s2_adjacent (M : Structure) (hM : Models M S2PlusExtra)
    (c : Code 3) (x m b pad : M.Carrier)
    (paid : M.le (zeroM M) b)
    (zeroLen : lenM M (zeroM M) = zeroM M)
    (halfLen : ∀ a, a ≠ zeroM M → lenM M a = succM M (lenM M (halfM M a)))
    (halfBound : ∀ a, M.le (lenM M a) m → M.le (lenM M (halfM M a)) m)
    (padLen : lenM M pad = m) (reflm : M.le m m)
    (initial : A M c x b (zeroM M))
    (last : ¬ A M c x b m) :
    ∃ k, M.le k m ∧ A M c x b k ∧ ¬ A M c x b (succM M k) := by
  have h := hM.2 (closeAll (bpind (cutP c))) (Or.inr ⟨3,cutP c,cutP_sigma c,rfl⟩)
  exact represented_adjacent M c x m b pad paid zeroLen halfLen halfBound padLen reflm
    initial last (closeAll_elim M _ h _)

#print axioms cutP_sigma
#print axioms cutP_sem
#print axioms represented_adjacent
#print axioms closeAll_elim
#print axioms actual_s2_adjacent
end
end ATG.Lind3297
