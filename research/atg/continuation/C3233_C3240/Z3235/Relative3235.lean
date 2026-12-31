import Std
namespace ATG.Relative3235

def choose {A:Type} (test:A→Bool) : List A→Option A
  | [] => none
  | a::xs => if test a then some a else choose test xs

theorem choose_sound {A:Type} (test:A→Bool) (xs:List A) (a:A)
    (h:choose test xs=some a) : test a=true := by
  induction xs with
  | nil => simp [choose] at h
  | cons b xs ih =>
    cases hb:test b with
    | false => exact ih (by simpa [choose,hb] using h)
    | true =>
      have e:b=a:=by simpa [choose,hb] using h
      simpa [e] using hb

theorem choose_complete {A:Type} (test:A→Bool) (xs:List A)
    (h:∃ a∈xs,test a=true) : ∃ a,choose test xs=some a := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    cases hb:test b with
    | true => exact ⟨b,by simp [choose,hb]⟩
    | false =>
      obtain ⟨a,ha,ht⟩:=h
      have ha':a∈xs:=by
        rcases List.mem_cons.mp ha with e|e
        · rw [e,hb] at ht;contradiction
        · exact e
      obtain ⟨c,hc⟩:=ih ⟨a,ha',ht⟩
      exact ⟨c,by simpa [choose,hb] using hc⟩

/-- A finite actual violating-row selector is sufficient to rule
out a candidate extension preserving all old universal guards. -/
theorem relative_obstruction {W I V:Type}
    (B:W→Prop)(R:I→V→Prop)(select:W→I×V)
    (h:∀ w,B w→R (select w).1 (select w).2)
    (preserve:∀ i v,¬R i v) : ¬∃ w,B w := by
  rintro ⟨w,hw⟩
  exact preserve _ _ (h w hw)

/-- Co-final extension is transitive, for the actual included
numerical carriers and ambient order. -/
theorem cofinal_trans {A:Type} (le:A→A→Prop)
    (trans:∀ a b c,le a b→le b c→le a c)
    (Old Mid New:A→Prop)
    (h₀:∀ b,Mid b→∃ a,Old a∧le b a)
    (h₁:∀ c,New c→∃ b,Mid b∧le c b) :
    ∀ c,New c→∃ a,Old a∧le c a := by
  intro c hc
  obtain ⟨b,hb,hcb⟩:=h₁ c hc
  obtain ⟨a,ha,hba⟩:=h₀ b hb
  exact ⟨a,ha,trans c b a hcb hba⟩

/-- The existential-open-elementary completion is used only in
its actual two directions: retain a positive witness, retain all
old negative guards. No induction of a general chain assumed. -/
theorem complete_with_guards {M:Type}
    (ext:M→M→Prop)(strong:M→Prop)(B Γ:M→Prop)
    (trans:∀ a b c,ext a b→ext b c→ext a c)
    (complete:∀ m,∃ n,ext m n∧strong n∧(B m→B n)∧(Γ m→Γ n))
    (m:M) :
    (∃ n,ext m n∧B n∧Γ n) ↔
    (∃ n,ext m n∧strong n∧B n∧Γ n) := by
  constructor
  · rintro ⟨n,he,hb,hg⟩
    obtain ⟨j,hj,hs,hp,hq⟩:=complete n
    exact ⟨j,trans m n j he hj,hs,hp hb,hq hg⟩
  · rintro ⟨n,he,_,hb,hg⟩
    exact ⟨n,he,hb,hg⟩

/-- A represented ordinary positive-system certificate forbids
EVERY standard sound negative-system certificate in extensions. -/
theorem dual_immutable {M P X:Type}
    (ext:M→M→Prop)(Q:M→X→Prop)(C:P→M→X→Prop)
    (persist:∀ m n x,ext m n→Q m x→Q n x)
    (disjoint:∀ p n x,Q n x→¬C p n x)
    (m:M)(x:X)(h:Q m x) :
    ∀ p n,ext m n→¬C p n x := by
  intro p n he
  exact disjoint p n x (persist m n x he h)

-- The total search used to turn any ordinary SAT proof checker
-- into an assignment finder under TFNP having FP solutions.
def satSearch {X P W:Type} (Q:X→P→Bool)(V:X→W→Bool)
    (dummy:W)(x:X)(p:P)(w:W) : Prop :=
  (Q x p=false∧w=dummy)∨(Q x p=true∧V x w=true)

theorem satSearch_total {X P W:Type} (Q:X→P→Bool)(V:X→W→Bool)
    (dummy:W)(sound:∀ x p,Q x p=true→∃ w,V x w=true) :
    ∀ x p,∃ w,satSearch Q V dummy x p w := by
  intro x p
  cases h:Q x p with
  | false => exact ⟨dummy,Or.inl ⟨h,rfl⟩⟩
  | true =>
    obtain ⟨w,hw⟩:=sound x p h
    exact ⟨w,Or.inr ⟨h,hw⟩⟩

theorem satSearch_extract {X P W:Type} (Q:X→P→Bool)(V:X→W→Bool)
    (dummy:W)(x:X)(p:P)(w:W)(h:Q x p=true)
    (hs:satSearch Q V dummy x p w) : V x w=true := by
  cases hs with
  | inl hn => rw [h] at hn; simp at hn
  | inr hp => exact hp.2

#print axioms choose_sound
#print axioms choose_complete
#print axioms relative_obstruction
#print axioms cofinal_trans
#print axioms complete_with_guards
#print axioms dual_immutable
#print axioms satSearch_total
#print axioms satSearch_extract
end ATG.Relative3235
