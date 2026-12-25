import GuardedJointBand

/-! Exact finite truth-pattern realization of the selected proper
prime-power guarded modular atoms in one literal mixed-prime model.
A false atom must be strictly above the corresponding source cut;
equality (and endpoint guards) is not covered. -/
namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedResourcePrograms
noncomputable section

structure Probe where
  k : Nat
  a : Nat
  d : Nat
  pos : 0<a
  proper : a<d

def Probe.rate (z : Probe) : ℝ := ATG.GuardedResourcePrograms.rate z.a z.d

def Probe.sentence (p : Nat) (z : Probe) : FullFormula :=
  universalClose (guardedNativeGrant z.a z.d (p^(z.k+1)))

theorem Probe.den_pos (z : Probe) : 0<z.d := z.pos.trans z.proper

theorem Probe.rate_pos (z : Probe) : 0<z.rate :=
  ATG.GuardedResourcePrograms.rate_pos z.pos z.den_pos

theorem Probe.rate_proper (z : Probe) : z.rate<1 :=
  ATG.GuardedResourcePrograms.rate_proper z.den_pos z.proper

/-- Place a strict lower source boundary and an upper omission boundary
between the finite signs. The edge cases with no positive or negative
probes are handled by the inserted original cut and rate one. -/
theorem separating_finite_rates (s : ℝ) (A B : Finset ℝ) (hs : 0≤s) (hs1 : s<1)
    (hA : ∀ x∈A,x<1) (hB : ∀ y∈B,s<y)
    (hAB : ∀ x∈A,∀ y∈B,x<y) :
    ∃ l u : ℝ,s≤l ∧ 0≤l ∧ l<u ∧ u≤1 ∧
      (∀ x∈A,x<l) ∧ (∀ y∈B,u≤y) := by
  classical
  let S:=insert s A
  let T:=insert 1 B
  have hS:S.Nonempty := ⟨s,by simp [S]⟩
  have hT:T.Nonempty := ⟨1,by simp [T]⟩
  let m:=S.max' hS
  let u:=T.min' hT
  have hm : m∈S := Finset.max'_mem _ _
  have hu : u∈T := Finset.min'_mem _ _
  have hall : ∀ x∈S,∀ y∈T,x<y := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl|hx
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hs1
      · exact hB _ hy
    · rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hA _ hx
      · exact hAB _ hx _ hy
  have hmu := hall m hm u hu
  have hsm : s≤m := Finset.le_max' _ _ (by simp [S])
  have hu1 : u≤1 := Finset.min'_le _ _ (by simp [T])
  refine ⟨(m+u)/2,u,by linarith,by linarith,by linarith,hu1,?_,?_⟩
  · intro x hx
    have hx' : x≤m := Finset.le_max' _ _ (by simp [S,hx])
    linarith
  · intro y hy
    exact Finset.min'_le _ _ (by simp [T,hy])

/-- Compatibility exactly within a fixed prime axis: finite positive
rates strictly below every negative rate, and negatives strictly
above the original source boundary. -/
def AxisCompatible (s : ℝ) (A B : Finset Probe) : Prop :=
  (∀ y∈B,s<y.rate) ∧ (∀ x∈A,∀ y∈B,x.rate<y.rate)

theorem choose_axis_band (s : ℝ) (A B : Finset Probe) (hs : 0≤s) (hs1 : s<1)
    (H : AxisCompatible s A B) :
    ∃ l u : ℝ,s≤l ∧ 0≤l ∧ l<u ∧ u≤1 ∧
      (∀ x∈A,x.rate<l) ∧ (∀ y∈B,u≤y.rate) := by
  classical
  obtain ⟨l,u,hsl,hl,hlu,hu,hA,hB⟩ := separating_finite_rates s
    (A.image Probe.rate) (B.image Probe.rate) hs hs1
    (by rintro x hx; obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx; exact y.rate_proper)
    (by rintro x hx; obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx; exact H.1 _ hy)
    (by
      intro x hx y hy
      obtain ⟨X,hX,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨Y,hY,rfl⟩:=Finset.mem_image.mp hy
      exact H.2 _ hX _ hY)
  exact ⟨l,u,hsl,hl,hlu,hu,fun x hx=>hA _ (Finset.mem_image_of_mem _ hx),
    fun y hy=>hB _ (Finset.mem_image_of_mem _ hy)⟩

theorem closedTwoPrime_axiom_mono (p q : Nat) {s t S T b : ℝ}
    (hs:s≤S) (ht:t≤T) : ∀ z,closedTwoPrime p q s t b z→closedTwoPrime p q S T b z := by
  rintro z ⟨w,hw,rfl⟩
  refine ⟨w,?_,rfl⟩
  rcases hw with hw|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
  · exact Or.inl hw
  · exact Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le hs,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le ht,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩))

/-- Simultaneous finite patterns across the two named prime axes,
including all positive prime powers; actual common hull, not mere
nonprovability of the individual negative clauses. -/
theorem finite_twoPrime_pattern (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t b : ℝ} (hs : 0≤s) (ht : 0≤t) (hs1:s<1) (ht1:t<1) (hbs:b≤s) (hbt:b≤t)
    (A₁ B₁ A₂ B₂ : Finset Probe)
    (H₁:AxisCompatible s A₁ B₁) (H₂:AxisCompatible t A₂ B₂) :
    ∃ M : Model.{0,0}, Satisfies M (closedTwoPrime p q s t b) ∧ Nonempty M.Str ∧
      (∀ z∈A₁,∀ n ss,Holds M n ss (z.sentence p)) ∧
      (∀ z∈B₁,∀ n ss,¬Holds M n ss (z.sentence p)) ∧
      (∀ z∈A₂,∀ n ss,Holds M n ss (z.sentence q)) ∧
      (∀ z∈B₂,∀ n ss,¬Holds M n ss (z.sentence q)) := by
  obtain ⟨l,u,hsl,hl,hlu,hu,hA₁,hB₁⟩:=choose_axis_band s A₁ B₁ hs hs1 H₁
  obtain ⟨m,v,htm,hm,hmv,hv,hA₂,hB₂⟩:=choose_axis_band t A₂ B₂ ht ht1 H₂
  obtain ⟨M,hM,hn,hP,hQ⟩:=twoPrime_joint_upper_band p q hpq hl hm
    (hbs.trans hsl) (hbt.trans htm) hlu hmv hu hv
  refine ⟨M,fun z hz=>hM z (closedTwoPrime_axiom_mono p q hsl htm z hz),hn,?_,?_,?_,?_⟩
  · intro z hz n ss
    exact hM _ ⟨_,Or.inr (Or.inl ⟨z.a,z.d,z.k,z.pos,z.den_pos,z.proper,hA₁ _ hz,rfl⟩),rfl⟩ n ss
  · intro z hz n ss
    exact hP z.k z.a z.d z.pos z.den_pos z.proper (hB₁ _ hz) n ss
  · intro z hz n ss
    exact hM _ ⟨_,Or.inr (Or.inr (Or.inl ⟨z.a,z.d,z.k,z.pos,z.den_pos,z.proper,hA₂ _ hz,rfl⟩)),rfl⟩ n ss
  · intro z hz n ss
    exact hQ z.k z.a z.d z.pos z.den_pos z.proper (hB₂ _ hz) n ss

#print axioms Probe.den_pos
#print axioms Probe.rate_pos
#print axioms Probe.rate_proper
#print axioms separating_finite_rates
#print axioms choose_axis_band
#print axioms closedTwoPrime_axiom_mono
#print axioms finite_twoPrime_pattern
end
end ATG.GuardedDualPrograms
