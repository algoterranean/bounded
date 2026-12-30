import Std
namespace A3166

def Cofinal (S : Nat→Prop) : Prop := ∀ N,∃ d,N≤d ∧ S d

/-- Finite paid menu may depend on already fixed normalized history.
On any cofinal degree set one literal query recurs cofinally. -/
theorem finite_fiber {Q : Type} (S : Nat→Prop) (f : Nat→Q)
    (menu : List Q) (co : Cofinal S) (cover : ∀ d,S d→f d∈menu) :
    ∃ q∈menu,Cofinal (fun d=>S d∧f d=q) := by
  classical
  induction menu generalizing S with
  | nil =>
    obtain ⟨d,_,hd⟩:=co 0
    exact False.elim (by simpa using cover d hd)
  | cons q qs ih =>
    by_cases hq : Cofinal (fun d=>S d∧f d=q)
    · exact ⟨q,by simp,hq⟩
    · rw [Cofinal] at hq
      skip
      obtain ⟨N,hN⟩:=Classical.not_forall.mp hq
      let T : Nat→Prop := fun d=>S d∧N≤d
      have ht : Cofinal T := by
        intro K
        obtain ⟨d,hd,hs⟩:=co (max K N)
        exact ⟨d,by omega,hs,by omega⟩
      have ct : ∀ d,T d→f d∈qs := by
        intro d hd
        have he : f d≠q := fun e=>hN ⟨d,hd.2,hd.1,e⟩
        simpa [he] using cover d hd.1
      obtain ⟨a,ha,hco⟩:=ih T ht ct
      refine ⟨a,by simp [ha],?_⟩
      intro K
      obtain ⟨d,hd,hs⟩:=hco K
      exact ⟨d,hd,hs.1.1,hs.2⟩

/-- Normalized replay, no clock allocation assumed. Answer is externally
the canonical actual unclocked signed history with its minimal clock. -/
def queries {Q A : Type} (ask : Nat→List A→Q) (answer : Q→A)
    (d : Nat) : Nat→List Q
  | 0 => []
  | r+1 =>
    let prior := queries ask answer d r
    prior++[ask d (prior.map answer)]

theorem cofinal_transcript {Q A : Type} (ask : Nat→List A→Q) (answer : Q→A)
    (r : Nat) (S : Nat→Prop) (co : Cofinal S)
    (finite : ∀ hist,∃ menu : List Q,∀ d,ask d hist∈menu) :
    ∃ qs,Cofinal (fun d=>S d∧queries ask answer d r=qs) := by
  induction r with
  | zero =>
    exact ⟨[],fun K=>by
      obtain ⟨d,hd,hs⟩:=co K
      exact ⟨d,hd,hs,rfl⟩⟩
  | succ r ih =>
    obtain ⟨qs,hqs⟩:=ih
    obtain ⟨menu,hm⟩:=finite (qs.map answer)
    obtain ⟨q,_,hq⟩:=finite_fiber
      (fun d=>S d∧queries ask answer d r=qs)
      (fun d=>ask d (qs.map answer)) menu hqs (fun d _=>hm d)
    refine ⟨qs++[q],?_⟩
    intro K
    obtain ⟨d,hd,⟨hs,he⟩,hq2⟩:=hq K
    exact ⟨d,hd,hs,by simp [queries,he,hq2]⟩

def budget {Q : Type} (need : Q→Nat) : List Q→Nat
  | [] => 1
  | q::qs => max (need q) (budget need qs)

theorem budget_covers {Q : Type} (need : Q→Nat) (qs : List Q) :
    ∀ q∈qs,need q≤budget need qs := by
  induction qs with
  | nil=>simp
  | cons x xs ih =>
    intro q hq
    rcases List.mem_cons.mp hq with he|hm
    · subst q;exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih _ hm) (Nat.le_max_right _ _)

theorem budget_pos {Q : Type} (need : Q→Nat) (qs : List Q) : 1≤budget need qs := by
  induction qs with
  | nil=>exact Nat.le_refl 1
  | cons x xs ih=>exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem pays_all {Q A : Type} (ask : Nat→List A→Q) (answer : Q→A)
    (need : Q→Nat) (r : Nat) (S : Nat→Prop) (co : Cofinal S)
    (finite : ∀ hist,∃ menu : List Q,∀ d,ask d hist∈menu) :
    ∃ d, S d ∧ 1≤d ∧ ∀ q∈queries ask answer d r,need q≤d := by
  obtain ⟨qs,hqs⟩:=cofinal_transcript ask answer r S co finite
  obtain ⟨d,hd,hs,he⟩:=hqs (budget need qs)
  refine ⟨d,hs,Nat.le_trans (budget_pos need qs) hd,?_⟩
  intro q hq
  rw [he] at hq
  exact Nat.le_trans (budget_covers need qs q hq) hd

/-- For an arbitrary finite teacher, either the entire normalized transcript
recurs cofinally, or there is an earliest live prefix whose next literal
query has no cofinal fiber. No finite-menu premise is used. -/
theorem escape_or_stable {Q A : Type}
    (ask : Nat→List A→Q) (answer : Q→A) (r : Nat) (S : Nat→Prop)
    (co : Cofinal S) :
    (∃ qs,Cofinal (fun d=>S d∧queries ask answer d r=qs)) ∨
    (∃ i<r,∃ qs,
      Cofinal (fun d=>S d∧queries ask answer d i=qs) ∧
      ∀ q,¬Cofinal (fun d=>(S d∧queries ask answer d i=qs)∧
                         ask d (qs.map answer)=q)) := by
  classical
  induction r with
  | zero =>
    exact Or.inl ⟨[],fun K=>by
      obtain ⟨d,hd,hs⟩:=co K
      exact ⟨d,hd,hs,rfl⟩⟩
  | succ r ih =>
    rcases ih with ⟨qs,hqs⟩|⟨i,hi,qs,hqs,hno⟩
    · by_cases hw : ∃ q,Cofinal
          (fun d=>(S d∧queries ask answer d r=qs)∧ask d (qs.map answer)=q)
      · obtain ⟨q,hq⟩:=hw
        left
        refine ⟨qs++[q],?_⟩
        intro K
        obtain ⟨d,hd,⟨hs,he⟩,hq2⟩:=hq K
        exact ⟨d,hd,hs,by simp [queries,he,hq2]⟩
      · right
        exact ⟨r,by omega,qs,hqs,fun q hq=>hw ⟨q,hq⟩⟩
    · right
      exact ⟨i,by omega,qs,hqs,hno⟩

theorem avoid_finite_after {Q : Type} (S : Nat→Prop) (ask : Nat→Q)
    (no : ∀ q,¬Cofinal (fun d=>S d∧ask d=q)) (menu : List Q) :
    ∃ N,∀ d,N≤d→S d→ask d∉menu := by
  classical
  induction menu with
  | nil=>exact ⟨0,by simp⟩
  | cons q qs ih =>
    obtain ⟨N,hN⟩:=Classical.not_forall.mp (no q)
    obtain ⟨M,hM⟩:=ih
    refine ⟨max N M,?_⟩
    intro d hd hs hm
    rcases List.mem_cons.mp hm with he|ht
    · exact hN ⟨d,by omega,hs,he⟩
    · exact hM d (by omega) hs ht

/-- If no paying actual replay exists then a fixed earlier literal
transcript admits cofinal degrees whose next query escapes every finite
menu eventually. This is necessary even for arbitrary adaptive ask. -/
theorem losing_source_escapes {Q A : Type}
    (ask : Nat→List A→Q) (answer : Q→A) (need : Q→Nat)
    (r : Nat) (S : Nat→Prop) (co : Cofinal S)
    (noPay : ∀ d,S d→1≤d→∃ q∈queries ask answer d r,d<need q) :
    ∃ i<r,∃ qs,Cofinal (fun d=>S d∧queries ask answer d i=qs) ∧
      ∀ menu : List Q,∃ N,∀ d,N≤d→S d→queries ask answer d i=qs→
        ask d (qs.map answer)∉menu := by
  rcases escape_or_stable ask answer r S co with ⟨qs,hqs⟩|⟨i,hi,qs,hqs,hno⟩
  · obtain ⟨d,hd,hs,he⟩:=hqs (budget need qs)
    obtain ⟨q,hq,hlt⟩:=noPay d hs (Nat.le_trans (budget_pos need qs) hd)
    rw [he] at hq
    have hb:=Nat.le_trans (budget_covers need qs q hq) hd
    omega
  · refine ⟨i,hi,qs,hqs,?_⟩
    intro menu
    obtain ⟨N,hN⟩:=avoid_finite_after
      (fun d=>S d∧queries ask answer d i=qs)
      (fun d=>ask d (qs.map answer)) hno menu
    exact ⟨N,fun d hd hs he=>hN d hd ⟨hs,he⟩⟩

#print axioms finite_fiber
#print axioms cofinal_transcript
#print axioms budget_covers
#print axioms budget_pos
#print axioms pays_all
#print axioms escape_or_stable
#print axioms avoid_finite_after
#print axioms losing_source_escapes
end A3166
