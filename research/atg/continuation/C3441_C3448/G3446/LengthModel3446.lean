import PaperIIBinarySharpSAT1071

namespace G3446
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarBits
open ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.TwoSorted
open ATG.PaperII.BinarySharpSAT1071
noncomputable section

def L (P : Structure) (a:P.Carrier) := P.func .len (fun _=>a)
def small (P:Structure) (a:P.Carrier) : Prop := ∃w,L P w=a
def smallZero (P:Structure) := P.func .zero Fin.elim0
def smallOne (P:Structure) := P.func .succ (fun _=>smallZero P)
def plus (P:Structure) (a b:P.Carrier) := P.func .add ![a,b]
def times (P:Structure) (a b:P.Carrier) := P.func .mul ![a,b]

/-- Pure elementary length coverage, no truth/preservation axioms.
In the textbook LPV interpretation take a substring of x#y (or a
padded length carrier). These hypotheses are weaker than full PV. -/
structure SmallFacts (P:Structure) : Prop where
  zero : small P (smallZero P)
  one : small P (smallOne P)
  add : ∀a b,small P a→small P b→small P (plus P a b)
  mul : ∀a b,small P a→small P b→small P (times P a b)
  down : ∀a b,P.le a b→small P b→small P a

def lenModel (P:Structure)(H:SmallFacts P):Model where
  Num:=Subtype (small P)
  Str:=P.Carrier
  zero:=⟨smallZero P,H.zero⟩
  one:=⟨smallOne P,H.one⟩
  add:=fun a b=>⟨plus P a.val b.val,H.add _ _ a.property b.property⟩
  mul:=fun a b=>⟨times P a.val b.val,H.mul _ _ a.property b.property⟩
  length:=fun a=>⟨L P a,⟨a,rfl⟩⟩
  le:=fun a b=>P.le a.val b.val
  bit:=fun a b=>P.func bitCode ![b,a.val]=smallOne P

def lenBridge (P:Structure)(H:SmallFacts P):Bridge P (lenModel P H) where
  num:=fun a=>⟨L P a,⟨a,rfl⟩⟩
  str:=id
  mag:=Subtype.val
  num_onto:=by intro a; obtain ⟨w,hw⟩:=a.property;exact ⟨w,Subtype.ext hw⟩
  str_onto:=fun a=>⟨a,rfl⟩
  str_inj:=by intro _ _ h; exact h
  mag_inj:=by intro _ _ h; exact Subtype.ext h
  zero_eq:=rfl
  one_eq:=rfl
  len_num:=fun _=>rfl
  len_str:=fun _=>rfl
  add_eq:=fun _ _=>rfl
  mul_eq:=fun _ _=>rfl
  le_eq:=fun _ _=>Iff.rfl
  bit_eq:=fun _ _=>Iff.rfl

theorem numeric_down (P:Structure)(H:SmallFacts P)(a:P.Carrier)
    (b:(lenModel P H).Num)(h:P.le a b.val):
    ∃c:(lenModel P H).Num,c.val=a :=
  ⟨⟨a,H.down a b.val h b.property⟩,rfl⟩

theorem literal_closed_exact (P:Structure)(H:SmallFacts P)(p:FullFormula) :
    ATG.BinaryPVFOL.Holds P Fin.elim0 (closed p) ↔
      FullFormula.Holds (lenModel P H) (nEnv (lenBridge P H) Fin.elim0 (fun _=>z))
        (sEnv (lenBridge P H) Fin.elim0 (fun _=>z)) p :=
  compile_exact (lenBridge P H) p _ _ _

/-- Actual intrinsic proof transfer to any textbook interpretation that
satisfies the literal formed axioms and exact sharply bounded IND. -/
theorem sharp_derivation_transfer (P:Structure)
    (hax:∀ {n:Nat}(p:Form n),ATG.BinaryPVProof.Ax p→∀x:Env P n,ATG.BinaryPVFOL.Holds P x p)
    (hind:∀ {n:Nat}(p:BForm (n+1)),Sharp p→∀x:Env P n,
      ATG.BinaryPVFOL.Holds P x (ATG.BinaryPVInheritedInduction.ordinaryIND p))
    (p:Form 0)(hp:SharpProvable p) :
    ATG.BinaryPVFOL.Holds P Fin.elim0 p := by
  obtain ⟨Γ,hΓ,hp⟩:=hp
  apply ATG.BinaryPVProof.sound P hax hp _
  intro q hq
  obtain ⟨n,r,hr,rfl⟩:=hΓ q hq
  exact ATG.BinaryPVInheritedInduction.closeAll_true P _ (hind r hr)

#print axioms lenBridge
#print axioms numeric_down
#print axioms literal_closed_exact
#print axioms sharp_derivation_transfer
end
end G3446
