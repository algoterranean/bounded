import GuardedFinitePatterns
import PaperIIILiteralPointTheory

/-! Actual finite syntactic disjunction spectrum for the Rev941
mixed prime-power atoms, INCLUDING equality with strict source cuts.
A finite proof uses finitely many source axioms: shrink its positive
cut parameters before applying the one real common hull. This is a
proof-sensitive step, not a model claim at an equality boundary. -/
namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedResourcePrograms ATG.PaperIIICatalan
noncomputable section

def SideProbe := Bool×Probe
def sideGrant (p q : Nat) (z : SideProbe) : FullFormula :=
  z.2.sentence (if z.1 then q else p)
def sideAdmitted (s t : ℝ) (z : SideProbe) : Prop :=
  z.2.rate < (if z.1 then t else s)

theorem sideGrant_closed (p q : Nat) (z : SideProbe) :
    fullScoped 0 0 (sideGrant p q z) := universalClose_closed _

theorem sideGrant_ax (p q : Nat) (s t b : ℝ) (z : SideProbe) :
    sideAdmitted s t z→closedTwoPrime p q s t b (sideGrant p q z) := by
  rcases z with ⟨i,z⟩
  cases i
  · intro hz
    exact ⟨_,Or.inr (Or.inl ⟨z.a,z.d,z.k,z.pos,z.den_pos,z.proper,hz,rfl⟩),rfl⟩
  · intro hz
    exact ⟨_,Or.inr (Or.inr (Or.inl ⟨z.a,z.d,z.k,z.pos,z.den_pos,z.proper,hz,rfl⟩)),rfl⟩

theorem singleton_shrink (p q : Nat) {s t : ℝ}
    (hs:0<s) (ht:0<t) (z : FullFormula) (hz:closedTwoPrime p q s t 0 z) :
    ∃ S T : ℝ,0<S ∧ 0<T ∧ S<s ∧ T<t ∧ closedTwoPrime p q S T 0 z := by
  rcases hz with ⟨w,hw,rfl⟩
  rcases hw with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
  · exact ⟨s/2,t/2,by linarith,by linarith,by linarith,by linarith,⟨_,Or.inl hv,rfl⟩⟩
  · have hr := rate_pos ha hd
    refine ⟨(rate a d+s)/2,t/2,by linarith,by linarith,by linarith,by linarith,?_⟩
    exact ⟨_,Or.inr (Or.inl ⟨a,d,k,ha,hd,had,by linarith,rfl⟩),rfl⟩
  · have hr := rate_pos ha hd
    refine ⟨s/2,(rate a d+t)/2,by linarith,by linarith,by linarith,by linarith,?_⟩
    exact ⟨_,Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,by linarith,rfl⟩)),rfl⟩
  · exact ((not_lt_of_ge (rate_pos ha hd).le) h).elim

theorem finite_support_shrink (p q : Nat) {s t : ℝ}
    (hs:0<s) (ht:0<t) (L : List FullFormula)
    (hL : ∀ z∈L,closedTwoPrime p q s t 0 z) :
    ∃ S T : ℝ,0<S ∧ 0<T ∧ S<s ∧ T<t ∧ ∀ z∈L,closedTwoPrime p q S T 0 z := by
  induction L with
  | nil=>exact ⟨s/2,t/2,by linarith,by linarith,by linarith,by linarith,by simp⟩
  | cons z L ih=>
    obtain ⟨S,T,hS,hT,hsS,htT,hz⟩:=singleton_shrink p q hs ht z (hL z (by simp))
    obtain ⟨S',T',hS',hT',hsS',htT',hL'⟩:=ih (fun w hw=>hL w (by simp [hw]))
    refine ⟨max S S',max T T',hS.trans_le (le_max_left ..),hT.trans_le (le_max_left ..),
      max_lt hsS hsS',max_lt htT htT',?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact closedTwoPrime_axiom_mono p q (le_max_left ..) (le_max_left ..) _ hz
    · exact closedTwoPrime_axiom_mono p q (le_max_right ..) (le_max_right ..) _ (hL' _ hw)

theorem closed_proof_shrink (p q : Nat) {s t : ℝ} (hs:0<s) (ht:0<t)
    (z : FullFormula) (hz : Provable (closedTwoPrime p q s t 0) z) :
    ∃ S T : ℝ,0<S ∧ 0<T ∧ S<s ∧ T<t ∧ Provable (closedTwoPrime p q S T 0) z := by
  obtain ⟨L,hL,hD⟩:=derives_finite_support hz
  obtain ⟨S,T,hS,hT,hsS,htT,hL'⟩:=finite_support_shrink p q hs ht L hL
  exact ⟨S,T,hS,hT,hsS,htT,derives_mono hL' hD⟩

/-- Full list-disjunction spectrum, arbitrary finite list, empty
included. All separately fixed positive prime powers, rates strictly
proper, and boundary equality allowed on the negative half. -/
theorem mixed_clause_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t : ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1)
    (L : List SideProbe) :
    Provable (closedTwoPrime p q s t 0) (disjunction (L.map (sideGrant p q))) ↔
      ∃ z∈L,sideAdmitted s t z := by
  classical
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨S,T,hS,hT,hsS,htT,hD⟩:=closed_proof_shrink p q hs ht _ h
    obtain ⟨M,hM,⟨w⟩,hP,hQ⟩:=twoPrime_joint_upper_band p q hpq
      hS.le hT.le hS.le hT.le hsS htT hs1 ht1
    have htrue:=sound hD M hM (fun _=>M.zero) (fun _=>w) (by simp [ContextHolds])
    obtain ⟨z,hz,hz'⟩:=(disjunction_holds M (fun _=>M.zero) (fun _=>w) _).mp htrue
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    rcases a with ⟨side,z⟩
    cases side
    · have hge:s≤z.rate := by
        have hab:=hbad (false,z) ha
        exact le_of_not_gt hab
      exact hP z.k z.a z.d z.pos z.den_pos z.proper hge _ _ hz'
    · have hge:t≤z.rate := by
        have hab:=hbad (true,z) ha
        exact le_of_not_gt hab
      exact hQ z.k z.a z.d z.pos z.den_pos z.proper hge _ _ hz'
  · rintro ⟨z,hz,ha⟩
    exact disjunction_insert _ (List.mem_map_of_mem hz) (.axiomOf (sideGrant_ax p q s t 0 z ha))

#print axioms sideGrant_closed
#print axioms sideGrant_ax
#print axioms singleton_shrink
#print axioms finite_support_shrink
#print axioms closed_proof_shrink
#print axioms mixed_clause_exact
end
end ATG.GuardedDualPrograms
