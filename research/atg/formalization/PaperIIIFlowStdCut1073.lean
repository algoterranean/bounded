import PaperIIIFlowStdPath1073
namespace PaperIII.GraphCert.FlowStd
open scoped BigOperators
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 1500000

def Feasible {m:Nat}(E:Rel m)(s t:Fin m)(F:Rel m)(v:Nat):Prop:=
  support E F ∧ out F s=v ∧ inc F t=v ∧ ∀ u,u ≠ s → u ≠ t → out F u=inc F u

def NoEnds {m:Nat}(E:Rel m)(s t:Fin m):Prop:=
  (∀ u,¬E u s)∧(∀ u,¬E t u)

def capacity {m:Nat}(E:Rel m)(C:Fin m → Prop):Nat:=
  ∑ u:Fin m,∑ v:Fin m,if C u∧¬C v∧E u v then 1 else 0

theorem ends_zero {m:Nat}(E F:Rel m)(s t:Fin m)(h:NoEnds E s t)(hs:support E F):
    inc F s=0∧out F t=0:=by
  have hI:∀ u,¬F u s:=fun u hu=>h.1 u (hs _ _ hu)
  have hO:∀ u,¬F t u:=fun u hu=>h.2 u (hs _ _ hu)
  simp [inc,out,hI,hO]

theorem feasible_divg {m:Nat}(E F:Rel m)(s t:Fin m)(v:Nat)(hn:NoEnds E s t)
    (hst:s ≠ t)(hf:Feasible E s t F v)(u:Fin m):
    divg F u=(v:Int)*delta u s-(v:Int)*delta u t:=by
  have hz:=ends_zero E F s t hn hf.1
  rw [divg_counts]
  by_cases hs:u=s
  · subst u
    simp [delta,hst,hf.2.1,hz.1]
  · by_cases ht:u=t
    · subst u
      simp [delta,hst.symm,hf.2.2.1,hz.2]
    · simp [delta,hs,ht,hf.2.2.2 u hs ht]

theorem augment_feasible {m:Nat}(E F:Rel m)(s t:Fin m)(v:Nat)(hn:NoEnds E s t)(hst:s ≠ t)
    (hf:Feasible E s t F v)(hr:StdReach (residual E F) s t):
    ∃ G,Feasible E s t G (v+1):=by
  obtain ⟨G,hG,hdiv⟩:=path_augment E F s t hf.1 hr
  have hz:=ends_zero E G s t hn hG
  refine ⟨G,hG,?_,?_,?_⟩
  · have h:=hdiv s
    rw [divg_counts G,feasible_divg E F s t v hn hst hf,hz.1] at h
    simp [delta,hst] at h
    omega
  · have h:=hdiv t
    rw [divg_counts G,feasible_divg E F s t v hn hst hf,hz.2] at h
    simp [delta,hst.symm] at h
    omega
  · intro u hs ht
    have h:=hdiv u
    rw [divg_counts G,feasible_divg E F s t v hn hst hf] at h
    simp [delta,hs,ht] at h
    omega

def inside {m:Nat}(C:Fin m → Prop):Finset (Fin m):=Finset.univ.filter C
def outside {m:Nat}(C:Fin m → Prop):Finset (Fin m):=Finset.univ.filter (fun u=>¬C u)

theorem split_sum {m:Nat}(C:Fin m → Prop)(f:Fin m → Int):
    (∑ u, f u)=(∑ u ∈ inside C,f u)+(∑ u ∈ outside C,f u):=by
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ C f).symm

theorem cut_balance {m:Nat}(F:Rel m)(C:Fin m → Prop):
    (∑ u ∈ inside C,divg F u)=(∑ u ∈ inside C,∑ v ∈ outside C,(w F u v-w F v u)):=by
  have hr (u:Fin m):divg F u=
      (∑ v ∈ inside C,w F u v)-(∑ v ∈ inside C,w F v u)+
        (∑ v ∈ outside C,(w F u v-w F v u)):=by
    unfold divg
    rw [split_sum C (fun v=>w F u v),split_sum C (fun v=>w F v u),Finset.sum_sub_distrib]
    omega
  simp_rw [hr]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hc:(∑ u ∈ inside C,∑ v ∈ inside C,w F u v)=
      ∑ u ∈ inside C,∑ v ∈ inside C,w F v u:=Finset.sum_comm
  rw [hc]
  omega

theorem capacity_eq_filtered {m:Nat}(E:Rel m)(C:Fin m → Prop):
    (capacity E C:Int)=∑ u ∈ inside C,∑ v ∈ outside C,w E u v:=by
  unfold capacity inside outside
  push_cast
  simp only [Finset.sum_filter,w]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h:C u
  · simp only [h,if_true,true_and]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv:¬C v <;> simp [hv]
  · simp [h]

theorem no_residual_cut {m:Nat}(E F:Rel m)(s t:Fin m)(v:Nat)(hn:NoEnds E s t)(hst:s ≠ t)
    (hf:Feasible E s t F v)(hr:¬StdReach (residual E F) s t):
    ∃ C:Fin m → Prop,C s∧¬C t∧capacity E C=v:=by
  let C:Fin m → Prop:=StdReach (residual E F) s
  have hCs:C s:=std_reach_refl _ _
  have hCt:¬C t:=hr
  have hc:∀ u w,C u → ¬C w → (F u w↔E u w)∧¬F w u:=by
    intro u w hu hw
    have H:¬residual E F u w:=fun h=>hw (std_reach_extend hu h)
    constructor
    · exact ⟨hf.1 _ _,fun he=>by by_contra h;exact H (.inl ⟨he,h⟩)⟩
    · exact fun h=>H (.inr h)
  have h1:(∑ u ∈ inside C,divg F u)=(v:Int):=by
    simp_rw [feasible_divg E F s t v hn hst hf,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp [inside,Finset.sum_filter,delta,hCs,hCt]
  have h2:(∑ u ∈ inside C,∑ j ∈ outside C,(w F u j-w F j u))=(capacity E C:Int):=by
    rw [capacity_eq_filtered]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro j hj
    have he:=hc u j (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hj).2
    simp [w,he.1,he.2]
  refine ⟨C,hCs,hCt,?_⟩
  have h:=h1.symm.trans ((cut_balance F C).trans h2)
  omega

theorem zero_feasible {m:Nat}(E:Rel m)(s t:Fin m):
    Feasible E s t (fun _ _=>False) 0:=by
  simp [Feasible,support,out,inc]

theorem feasible_bound {m:Nat}(E F:Rel m)(s t:Fin m)(v:Nat)(h:Feasible E s t F v):v≤m:=by
  rw [←h.2.1,out]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem standard_maxflow {m:Nat}(E:Rel m)(s t:Fin m)(hn:NoEnds E s t)(hst:s ≠ t):
    ∃ F:Rel m,∃ C:Fin m → Prop,∃ v:Nat,Feasible E s t F v∧C s∧¬C t∧capacity E C=v:=by
  let P:=fun v=>∃ F,Feasible E s t F v
  let v:=Nat.findGreatest P m
  have hP:P v:=Nat.findGreatest_spec (Nat.zero_le m) ⟨_,zero_feasible E s t⟩
  obtain ⟨F,hf⟩:=hP
  have hnr:¬StdReach (residual E F) s t:=by
    intro hr
    obtain ⟨G,hG⟩:=augment_feasible E F s t v hn hst hf hr
    have hle: v+1≤v:=Nat.le_findGreatest (feasible_bound E G s t _ hG) ⟨G,hG⟩
    omega
  obtain ⟨C,hs,ht,hc⟩:=no_residual_cut E F s t v hn hst hf hnr
  exact ⟨F,C,v,hf,hs,ht,hc⟩

theorem standard_augment_or_cut {m:Nat}(E F:Rel m)(s t:Fin m)(v:Nat)(hn:NoEnds E s t)(hst:s ≠ t)
    (hf:Feasible E s t F v):
    (∃ l f,l < m∧StdWalk (residual E F) s t l f∧∀ i j,i≤l → j≤l → f i=f j → i=j) ∨
    (∃ C:Fin m → Prop,C s∧¬C t∧capacity E C=v):=by
  by_cases h:StdReach (residual E F) s t
  · exact Or.inl (std_simple_walk h)
  · exact Or.inr (no_residual_cut E F s t v hn hst hf h)

#print axioms ends_zero
#print axioms feasible_divg
#print axioms augment_feasible
#print axioms split_sum
#print axioms cut_balance
#print axioms capacity_eq_filtered
#print axioms no_residual_cut
#print axioms standard_maxflow
#print axioms standard_augment_or_cut
end
end PaperIII.GraphCert.FlowStd
