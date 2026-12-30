import PaperIIBinarySourceSharpSlim2418

/-!
Literal binary PV BForm bounded coordinate transfer, using external
fixed-verifier existence supplied mathematically by PH collapse, and
strict open-existential agreement from the IO-US native SAT hull.
No ambient witness is adjoined to this hull.
-/
namespace ATG.PaperII.FullBoundedTransfer2446
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinarySourceTerms1071 ATG.PaperII.BinarySourceInduction1071
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
abbrev Bits := PaperI.Native.Bits

/-- Strict NP-existential agreement of the actual source model.
L2421 derives this from actual HullSAT agreement + fixed Cook bridges. -/
def StrictAgreement (U : Large Bits) (g : Nat → Routine) (C : BClosed U g) : Prop :=
  ∀ {n : Nat} (t : Term n) (p : OpenFormula (n+1)),
    Coord U g C (bEmbed (.someLE t (.openF p)))

/-- An NP verifier for a fixed standard bounded existential.
The witness is one packed binary word, and its projection produces the
actual quantified variable. The bound, test and projection are formed
PV syntax. Only standard correctness is required; the projection is not
an extra function adjoining a missing witness. -/
structure PackedVerifier {n : Nat} (t : Term n) (p : BForm (n+1)) where
  bound : Term n
  test : OpenFormula (n+1)
  project : Term (n+1)
  complete : ∀ x : Args n,
    (∃ y : Nat, y ≤ evalTerm t x ∧ Holds standardStructure (extend y x) (bEmbed p)) →
      ∃ w : Nat, w ≤ evalTerm bound x ∧ Holds standardStructure (extend w x) (embedOpen test)
  correct : ∀ (x : Args n) (w : Nat), w ≤ evalTerm bound x →
    Holds standardStructure (extend w x) (embedOpen test) →
      evalTerm project (extend w x) ≤ evalTerm t x ∧
        Holds standardStructure (extend (evalTerm project (extend w x)) x) (bEmbed p)

/-- Exact external interface of the standard PH=NP consequence used here.
This does NOT postulate bounded elementarity or a model of T2. -/
def BoundedVerifierClosure : Prop :=
  ∀ {n : Nat} (t : Term n) (p : BForm (n+1)), Nonempty (PackedVerifier t p)

theorem full_bound_coord (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    {n : Nat} (t : Term n) (r : Fin n → Bits → Nat) (hr : ∀ j, BRep U g (r j))
    (y : Bits → Nat) (hy : BRep U g y) :
    (model U g C).le (bqrep y hy) (value (model U g C) t (benv U g C r hr)) ↔
    U.mem (fun a => y a ≤ evalTerm t (fun j => r j a)) := by
  rw [value_coord]
  exact le_coord U g C _ _ _ _

theorem not_coord (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    {n : Nat} (p : BForm n) (hp : Coord U g C (bEmbed p)) :
    Coord U g C (bEmbed (.not p)) := by
  intro r hr
  simp only [bEmbed, Holds, hp r hr, ATG.PaperII.BoundedSearchTransfer.complement_iff]

/-- Actual existential transfer. The return direction obtains a represented
packed verifier witness by strict NP agreement and applies a formed term
to project the desired quantified number. -/
theorem exists_bounded_coord (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    (hstrict : StrictAgreement U g C) {n : Nat} (t : Term n) (p : BForm (n+1))
    (hp : Coord U g C (bEmbed p)) (V : PackedVerifier t p) :
    Coord U g C (bEmbed (.someLE t p)) := by
  intro r hr
  rw [some_sem]
  constructor
  · rintro ⟨Y,hY,h⟩
    let y := bchoose Y
    have hy := bchoose_rep Y
    rw [←bchoose_eq Y] at hY h
    have hb := (full_bound_coord U g C t r hr y hy).mp hY
    rw [←rpush_env] at h
    have hh := (hp _ _).mp h
    apply U.mono _ (U.inter hb hh)
    intro a ha
    apply (some_sem standardStructure _ _ _).mpr
    exact ⟨y a,by rw [standard_value]; exact ha.1,by simpa only [rpush_at] using ha.2⟩
  · intro h
    have hpack : U.mem (fun a => Holds standardStructure (fun j=>r j a)
        (bEmbed (.someLE V.bound (.openF V.test)))) := by
      apply U.mono _ h
      intro a ha
      apply (some_sem standardStructure _ _ _).mpr
      obtain ⟨w,hw,ht⟩ := V.complete (fun j=>r j a) (by
        obtain ⟨y,hy,hp⟩ := (some_sem standardStructure _ _ _).mp ha
        rw [standard_value] at hy
        exact ⟨y,hy,hp⟩)
      exact ⟨w,by rw [standard_value]; exact hw,ht⟩
    have hP := (hstrict V.bound V.test r hr).mpr hpack
    obtain ⟨W,hW,hTest⟩ := (some_sem (model U g C) _ _ _).mp hP
    let w := bchoose W
    have hw := bchoose_rep W
    rw [←bchoose_eq W] at hW hTest
    rw [←rpush_env] at hTest
    have hwb := (full_bound_coord U g C V.bound r hr w hw).mp hW
    have hwt := (open_coord_std U g C V.test _ _).mp hTest
    let y := fun a => evalTerm V.project (fun j=>rpush w r j a)
    have hy : BRep U g y := term_rep U g C V.project (rpush w r) (rpush_rep U g w r hw hr)
    have hs : U.mem (fun a => y a ≤ evalTerm t (fun j=>r j a) ∧
        Holds standardStructure (extend (y a) (fun j=>r j a)) (bEmbed p)) := by
      apply U.mono _ (U.inter hwb hwt)
      intro a ha
      simpa only [y,rpush_at] using V.correct (fun j=>r j a) (w a) ha.1
        (by simpa only [rpush_at] using ha.2)
    refine ⟨bqrep y hy,(full_bound_coord U g C t r hr y hy).mpr (U.mono (fun _ h=>h.1) hs),?_⟩
    rw [←rpush_env]
    apply (hp _ _).mpr
    exact U.mono (fun a h=>by simpa only [rpush_at] using h.2) hs

theorem full_bounded_coord (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    (hstrict : StrictAgreement U g C) (hPH : BoundedVerifierClosure)
    {n : Nat} (p : BForm n) : Coord U g C (bEmbed p) := by
  classical
  induction p with
  | openF p => exact open_coord_std U g C p
  | not p hp => exact not_coord U g C p hp
  | and p q hp hq =>
    intro r hr
    simp only [bEmbed,Holds,hp r hr,hq r hr]
    exact ⟨fun h=>U.inter h.1 h.2,fun h=>⟨U.mono (fun _ h=>h.1) h,U.mono (fun _ h=>h.2) h⟩⟩
  | or p q hp hq =>
    intro r hr
    simp only [bEmbed,Holds,hp r hr,hq r hr]
    exact ⟨fun h=>h.elim (fun ha=>U.mono (fun _ x=>Or.inl x) ha)
      (fun hb=>U.mono (fun _ x=>Or.inr x) hb),U.split⟩
  | imp p q hp hq =>
    intro r hr
    simp only [bEmbed,Holds,hp r hr,hq r hr]
    exact ATG.PaperII.LiteralVPVSourceHull.large_imp U _ _
  | someLE t p hp =>
    exact exists_bounded_coord U g C hstrict t p hp (Classical.choice (hPH t p))
  | allLE t p hp =>
    have hneg := not_coord U g C p hp
    have hE := exists_bounded_coord U g C hstrict t (.not p) hneg
      (Classical.choice (hPH t (.not p)))
    intro r hr
    have dual (M : Structure) (x : Env M _) :
        Holds M x (bEmbed (.allLE t p)) ↔
          ¬ Holds M x (bEmbed (.someLE t (.not p))) := by
      rw [all_sem, some_sem]
      simp only [bEmbed,Holds]
      push_neg
      rfl
    rw [dual,hE r hr,←ATG.PaperII.BoundedSearchTransfer.complement_iff]
    constructor <;> intro h <;> apply U.mono _ h <;> intro a ha
    · exact (dual _ _).mpr ha
    · exact (dual _ _).mp ha

theorem true_universal_bounded (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    (hstrict : StrictAgreement U g C) (hPH : BoundedVerifierClosure)
    {n : Nat} (p : BForm n) (hs : ∀ x : Args n, Holds standardStructure x (bEmbed p)) :
    ∀ x : Env (model U g C) n, Holds (model U g C) x (bEmbed p) := by
  intro x
  let r := fun j => bchoose (x j)
  have hr : ∀ j,BRep U g (r j) := fun j=>bchoose_rep (x j)
  have he : benv U g C r hr=x := funext (fun j=>bchoose_eq (x j))
  rw [←he]
  exact (full_bounded_coord U g C hstrict hPH p r hr).mpr (U.mono (fun _ _=>hs _) U.whole)

theorem closed_true_universal_bounded (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    (hstrict : StrictAgreement U g C) (hPH : BoundedVerifierClosure)
    {n : Nat} (p : BForm n) (hs : ∀ x : Args n, Holds standardStructure x (bEmbed p)) :
    Holds (model U g C) Fin.elim0 (closeAll (bEmbed p)) :=
  closeAll_true _ _ (true_universal_bounded U g C hstrict hPH p hs)



/-- Substitution on precisely the archived BForm grammar. Quantifier
bounds are terms in the old context and the body lifts the substitution. -/
def openSub {n m : Nat} (s : Sub n m) : OpenFormula n → OpenFormula m
  | .falsum => .falsum
  | .eq a b => .eq (substTerm s a) (substTerm s b)
  | .le a b => .le (substTerm s a) (substTerm s b)
  | .not p => .not (openSub s p)
  | .and p q => .and (openSub s p) (openSub s q)
  | .or p q => .or (openSub s p) (openSub s q)
  | .imp p q => .imp (openSub s p) (openSub s q)

theorem embed_openSub {n m : Nat} (s : Sub n m) (p : OpenFormula n) :
    embedOpen (openSub s p) = subst s (embedOpen p) := by
  induction p <;> simp_all only [openSub,embedOpen,subst]

theorem lift_weaken_term : {n m : Nat} → (s : Sub n m) → (t : Term n) →
    substTerm (liftSub s) (weaken t) = weaken (substTerm s t)
  | _,_,s,.var j => rfl
  | _,_,s,.app f ts => by
    change Term.app f _ = Term.app f _
    congr 1
    funext j
    exact lift_weaken_term s (ts j)

def boundedSub {n m : Nat} (s : Sub n m) : BForm n → BForm m
  | .openF p => .openF (openSub s p)
  | .not p => .not (boundedSub s p)
  | .and p q => .and (boundedSub s p) (boundedSub s q)
  | .or p q => .or (boundedSub s p) (boundedSub s q)
  | .imp p q => .imp (boundedSub s p) (boundedSub s q)
  | .someLE t p => .someLE (substTerm s t) (boundedSub (liftSub s) p)
  | .allLE t p => .allLE (substTerm s t) (boundedSub (liftSub s) p)

theorem bounded_embed_sub {n : Nat} (p : BForm n) :
    ∀ {m : Nat} (s : Sub n m), bEmbed (boundedSub s p) = subst s (bEmbed p) := by
  induction p with
  | openF p => intro m s; exact embed_openSub s p
  | not p hp => intro m s; simp only [boundedSub,bEmbed,subst,hp]
  | and p q hp hq | or p q hp hq | imp p q hp hq =>
    intro m s; simp only [boundedSub,bEmbed,subst,hp,hq]
  | someLE t p hp | allLE t p hp =>
    intro m s
    simp only [boundedSub,bEmbed,subst,hp,lift_weaken_term]
    rfl

def epBase (n : Nat) : Sub (n+1) (n+1) := Fin.cases z (fun j=>.var j.succ)
def epCurrent (n : Nat) : Sub (n+1) (n+2) := Fin.cases (.var 0) (fun j=>.var j.succ.succ)
def epNext (n : Nat) : Sub (n+1) (n+2) := Fin.cases (succ (.var 0)) (fun j=>.var j.succ.succ)

/-- Bounded-to-endpoint induction matrix, with endpoint in slot 0.
The step guard includes the endpoint rather than stopping before it;
this equivalent schema is convenient in the actual literal grammar. -/
def endpointIND {n : Nat} (p : BForm (n+1)) : BForm (n+1) :=
  .imp (boundedSub (epBase n) p)
    (.imp (.allLE (.var 0) (.imp (boundedSub (epCurrent n) p) (boundedSub (epNext n) p))) p)

theorem epBase_env (M : Structure) {n : Nat} (a : M.Carrier) (x : Env M n) :
    envSub M (extend a x) (epBase n) =
      extend (M.func .zero Fin.elim0) x := by
  funext j; cases j using Fin.cases
  · exact ATG.BinaryPVGrammarIndependence.zero_value M (extend a x)
  · rfl

theorem epCurrent_env (M : Structure) {n : Nat} (a i : M.Carrier) (x : Env M n) :
    envSub M (extend i (extend a x)) (epCurrent n) = extend i x := by
  funext j; cases j using Fin.cases <;> rfl

theorem epNext_env (M : Structure) {n : Nat} (a i : M.Carrier) (x : Env M n) :
    envSub M (extend i (extend a x)) (epNext n) =
      extend (M.func .succ (fun _=>i)) x := by
  funext j; cases j using Fin.cases <;> rfl

theorem endpointIND_sem (M : Structure) {n : Nat} (p : BForm (n+1))
    (a : M.Carrier) (x : Env M n) :
    Holds M (extend a x) (bEmbed (endpointIND p)) ↔
      (Holds M (extend (M.func .zero Fin.elim0) x) (bEmbed p) →
      (∀ i : M.Carrier, M.le i a → Holds M (extend i x) (bEmbed p) →
        Holds M (extend (M.func .succ (fun _=>i)) x) (bEmbed p)) →
      Holds M (extend a x) (bEmbed p)) := by
  change (Holds M (extend a x) (bEmbed (boundedSub (epBase n) p)) →
    Holds M (extend a x) (bEmbed (.allLE (.var 0)
      (.imp (boundedSub (epCurrent n) p) (boundedSub (epNext n) p)))) →
    Holds M (extend a x) (bEmbed p)) ↔ _
  rw [bounded_embed_sub, holds_subst, epBase_env, all_sem]
  simp only [bEmbed,Holds,bounded_embed_sub,holds_subst,epCurrent_env,epNext_env]
  rfl

theorem endpointIND_standard {n : Nat} (p : BForm (n+1))
    (x : Args (n+1)) : Holds standardStructure x (bEmbed (endpointIND p)) := by
  let a := x 0
  let r : Args n := fun j=>x j.succ
  have he : extend a r=x := by
    funext j; cases j using Fin.cases <;> rfl
  rw [←he,endpointIND_sem]
  change Holds standardStructure (extend (0:Nat) r) (bEmbed p) →
    (∀ i : Nat,i ≤ a → Holds standardStructure (extend i r) (bEmbed p) →
      Holds standardStructure (extend (i+1) r) (bEmbed p)) →
    Holds standardStructure (extend a r) (bEmbed p)
  intro h0 hs
  have haux : ∀ i ≤ a, Holds standardStructure (extend i r) (bEmbed p) := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih => intro hi; exact hs i (by omega) (ih (by omega))
  exact haux a (by omega)

theorem bounded_ordinary_source (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    (hstrict : StrictAgreement U g C) (hPH : BoundedVerifierClosure)
    {n : Nat} (p : BForm (n+1)) (x : Env (model U g C) n) :
    Holds (model U g C) x (ordinaryIND p) := by
  let M := model U g C
  intro h0 hs y
  have hbase := (holds_instance M (bEmbed p) z x).mp h0
  rw [ATG.BinaryPVGrammarIndependence.zero_value] at hbase
  apply (endpointIND_sem M p y x).mp
    (true_universal_bounded U g C hstrict hPH (endpointIND p) (endpointIND_standard p) (extend y x))
    hbase
  intro i _ hi
  have h := (holds_subst M _ _ _).mp (hs i hi)
  rwa [successor_env] at h

theorem closed_bounded_ordinary_source (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    (hstrict : StrictAgreement U g C) (hPH : BoundedVerifierClosure)
    {n : Nat} (p : BForm (n+1)) :
    Holds (model U g C) Fin.elim0 (closeAll (ordinaryIND p)) :=
  closeAll_true _ _ (bounded_ordinary_source U g C hstrict hPH p)

#print axioms bounded_embed_sub
#print axioms endpointIND_sem
#print axioms endpointIND_standard
#print axioms bounded_ordinary_source
#print axioms closed_bounded_ordinary_source
#print axioms full_bound_coord
#print axioms not_coord
#print axioms exists_bounded_coord
#print axioms full_bounded_coord
#print axioms true_universal_bounded
#print axioms closed_true_universal_bounded
end
end ATG.PaperII.FullBoundedTransfer2446
