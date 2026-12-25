import PaperIIBinarySharpSAT1071

/-! Exact one-way inclusion of Jeřábek's base-language sharply bounded
ordinary induction in the checked SharpProvable calculus. The source
schemes are given universal closure, with the usual curried antecedent
notation for the induction schemes and first-argument recursion indices
(as in BinaryPVDefiningAxioms). The latter are only notational conventions. -/
namespace ATG.PaperII.BinaryPrintedAxioms1072
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.PaperII.BinarySharpSAT1071
noncomputable section

/-- Base L only (no formed symbols). -/
inductive LTerm : Nat→Type where
  | var {n:Nat}:Fin n→LTerm n
  | zero {n:Nat}:LTerm n
  | succ {n:Nat}:LTerm n→LTerm n
  | add {n:Nat}:LTerm n→LTerm n→LTerm n
  | mul {n:Nat}:LTerm n→LTerm n→LTerm n
  | len {n:Nat}:LTerm n→LTerm n
  | msp {n:Nat}:LTerm n→LTerm n→LTerm n
  | smash {n:Nat}:LTerm n→LTerm n→LTerm n

def lTerm : {n:Nat}→LTerm n→Term n
  | _,.var j=>.var j
  | _,.zero=>z
  | _,.succ a=>succ (lTerm a)
  | _,.add a b=>add (lTerm a) (lTerm b)
  | _,.mul a b=>mul (lTerm a) (lTerm b)
  | _,.len a=>len (lTerm a)
  | _,.msp a b=>ms (lTerm a) (lTerm b)
  | _,.smash a b=>sh (lTerm a) (lTerm b)

inductive LSharp : Nat→Type where
  | falsum {n:Nat}:LSharp n
  | eq {n:Nat}:LTerm n→LTerm n→LSharp n
  | le {n:Nat}:LTerm n→LTerm n→LSharp n
  | not {n:Nat}:LSharp n→LSharp n
  | and {n:Nat}:LSharp n→LSharp n→LSharp n
  | or {n:Nat}:LSharp n→LSharp n→LSharp n
  | imp {n:Nat}:LSharp n→LSharp n→LSharp n
  | someLen {n:Nat}:LTerm n→LSharp (n+1)→LSharp n
  | allLen {n:Nat}:LTerm n→LSharp (n+1)→LSharp n

def lSharp: {n:Nat}→LSharp n→BForm n
  | _,.falsum=>.openF .falsum
  | _,.eq a b=>.openF (.eq (lTerm a) (lTerm b))
  | _,.le a b=>.openF (.le (lTerm a) (lTerm b))
  | _,.not a=>.not (lSharp a)
  | _,.and a b=>.and (lSharp a) (lSharp b)
  | _,.or a b=>.or (lSharp a) (lSharp b)
  | _,.imp a b=>.imp (lSharp a) (lSharp b)
  | _,.someLen t p=>.someLE (len (lTerm t)) (lSharp p)
  | _,.allLen t p=>.allLE (len (lTerm t)) (lSharp p)

theorem lSharp_sharp : {n:Nat}→(p:LSharp n)→Sharp (lSharp p)
  | _,.falsum=>.openF _
  | _,.eq _ _=>.openF _
  | _,.le _ _=>.openF _
  | _,.not p=>.not (lSharp_sharp p)
  | _,.and p q=>.and (lSharp_sharp p) (lSharp_sharp q)
  | _,.or p q=>.or (lSharp_sharp p) (lSharp_sharp q)
  | _,.imp p q=>.imp (lSharp_sharp p) (lSharp_sharp q)
  | _,.someLen t p=>.someLen (lTerm t) (lSharp_sharp p)
  | _,.allLen t p=>.allLen (lTerm t) (lSharp_sharp p)

/-- Closed axiom presentation of Defs. 2.1 and 2.2. Base induction
explicitly restricted to L-terms, unlike the larger SharpExtra. -/
inductive PrintedAx : Form 0→Prop where
  | basic (p:OpenFormula 2)(h:p∈basic12):PrintedAx (closeAll (embedOpen p))
  | comp {n:Nat}(t:Term n):PrintedAx (closeAll (embedOpen (termAxiom t)))
  | notation {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
      (p:OpenFormula (n+1))(h:p∈notationAxioms g h0 h1 b):
      PrintedAx (closeAll (embedOpen p))
  | pind {n:Nat}(p:OpenFormula (n+1)):PrintedAx (closeAll (BinaryPVProof.pind p))
  | ordinary {n:Nat}(p:LSharp (n+1)):PrintedAx (closeAll (ordinaryIND (lSharp p)))

/-- A finite ordinary first-order derivation from the universal closures
of the printed schemes. No change to the logical inference rules. -/
def PrintedProvable (p:Form 0):Prop :=
  ∃ Γ:List (Form 0),(∀ q∈Γ,PrintedAx q)∧Derives Γ p

theorem closeAll_derives : {n:Nat}→(p:Form n)→Derives [] p→Derives [] (closeAll p)
  | 0,p,d=>d
  | n+1,p,d=>closeAll_derives (.all p) (.allI d)

theorem ax_close {n:Nat}(p:Form n)(h:Ax p):Derives [] (closeAll p):=
  closeAll_derives p (.ax h)

/-- Remove finite explicit assumptions by implication introduction.
This is an exact proof-level cut admissibility lemma; we do not assume
semantic completeness of the checked natural deduction calculus. -/
theorem discharge {n:Nat}(Γ Δ:List (Form n))(p:Form n)
    (d:Derives Γ p)(h:∀ q∈Γ,Derives Δ q):Derives Δ p:=by
  induction Γ generalizing p with
  | nil=>exact .weak (by simp) d
  | cons q Γ ih=>
    have hq:Derives Δ q:=h q (by simp)
    have e:Derives Δ (.imp q p):=ih _ (.impI d) (fun r hr=>h r (by simp [hr]))
    exact .impE e hq

theorem printedAx_sharp (p:Form 0)(h:PrintedAx p):SharpProvable p:=by
  cases h with
  | basic p h=>exact ⟨[],by simp,ax_close _ (.base p h)⟩
  | comp t=>exact ⟨[],by simp,ax_close _ (.term t)⟩
  | «notation» g h0 h1 b p hp=>exact ⟨[],by simp,ax_close _ (.notation g h0 h1 b p hp)⟩
  | pind p=>exact ⟨[],by simp,ax_close _ (.induction p)⟩
  | ordinary p=>
    let q:=closeAll (ordinaryIND (lSharp p))
    exact ⟨[q],by
      intro r hr
      have he:r=q:=by simpa [q] using hr
      subst r
      exact ⟨_,lSharp p,lSharp_sharp p,rfl⟩,.hyp (by simp [q])⟩

theorem collect_sharp (Γ:List (Form 0))(h:∀ p∈Γ,SharpProvable p):
    ∃ Δ:List (Form 0),(∀ q∈Δ,SharpExtra q)∧(∀ q∈Γ,Derives Δ q):=by
  induction Γ with
  | nil=>exact ⟨[],by simp,by simp⟩
  | cons p Γ ih=>
    obtain ⟨Δ,hΔ,hd⟩:=h p (by simp)
    obtain ⟨Θ,hΘ,ht⟩:=ih (fun q hq=>h q (by simp [hq]))
    refine ⟨Δ++Θ,?_,?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq|hq
      · exact hΔ q hq
      · exact hΘ q hq
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact .weak (fun r hr=>List.mem_append.mpr (.inl hr)) hd
      · exact .weak (fun r hr=>List.mem_append.mpr (.inr hr)) (ht q hq)

theorem printed_to_sharp (p:Form 0)(h:PrintedProvable p):SharpProvable p:=by
  obtain ⟨Γ,hΓ,hd⟩:=h
  obtain ⟨Δ,hΔ,h⟩:=collect_sharp Γ (fun q hq=>printedAx_sharp q (hΓ q hq))
  exact ⟨Δ,hΔ,discharge Γ Δ p hd h⟩

/-- The conjunction antecedent in the printed IND is interchangeable
with the curried antecedent in the checked syntax, in every structure. -/
def printedOrdinary {n:Nat}(p:BForm (n+1)):Form n:=
  .imp (.and (instanceOf (bEmbed p) z) (.all (.imp (bEmbed p) (ordinaryParent p)))) (.all (bEmbed p))

theorem printedOrdinary_iff (M:Structure){n:Nat}(p:BForm (n+1))(x:Env M n):
    Holds M x (printedOrdinary p)↔Holds M x (ordinaryIND p):=by
  change (_∧_→_)↔(_→_→_)
  exact ⟨fun h a b=>h ⟨a,b⟩,fun h ab=>h ab.1 ab.2⟩

def printedPIND {n:Nat}(p:OpenFormula (n+1)):Form n:=
  .imp (.and (pindBase p) (.all (.imp (pindParent p) (embedOpen p)))) (.all (embedOpen p))
theorem printedPIND_iff (M:Structure){n:Nat}(p:OpenFormula (n+1))(x:Env M n):
    Holds M x (printedPIND p)↔Holds M x (BinaryPVProof.pind p):=by
  change (_∧_→_)↔(_→_→_)
  exact ⟨fun h a b=>h ⟨a,b⟩,fun h ab=>h ab.1 ab.2⟩

#print axioms lSharp_sharp
#print axioms closeAll_derives
#print axioms ax_close
#print axioms discharge
#print axioms printedAx_sharp
#print axioms collect_sharp
#print axioms printed_to_sharp
#print axioms printedOrdinary_iff
#print axioms printedPIND_iff
end
end ATG.PaperII.BinaryPrintedAxioms1072
