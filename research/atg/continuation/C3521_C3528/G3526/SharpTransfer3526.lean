import TrueOrder3526
import Closure3510
import StandardV0

namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVBoundedInduction
open ATG.TwoSorted ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge ATG.StandardV0
noncomputable section
set_option maxHeartbeats 3000000

theorem sharp_surj {n:Nat}{p:BForm n}(h:ATG.PaperII.BinarySharpSAT1071.Sharp p):
    ∃s:ATG.BinaryPVSharpSearch1071.Sharp n,ATG.BinaryPVSharpSearch1071.sharpB s=p:=by
  induction h with
  | openF p=>exact ⟨.openF p,rfl⟩
  | not h ih=>obtain ⟨s,rfl⟩:=ih;exact ⟨.not s,rfl⟩
  | and h j ih ij=>obtain ⟨s,rfl⟩:=ih;obtain ⟨t,rfl⟩:=ij;exact ⟨.and s t,rfl⟩
  | or h j ih ij=>obtain ⟨s,rfl⟩:=ih;obtain ⟨t,rfl⟩:=ij;exact ⟨.or s t,rfl⟩
  | imp h j ih ij=>obtain ⟨s,rfl⟩:=ih;obtain ⟨t,rfl⟩:=ij;exact ⟨.imp s t,rfl⟩
  | someLen t h ih=>obtain ⟨s,rfl⟩:=ih;exact ⟨.someLen t s,rfl⟩
  | allLen t h ih=>obtain ⟨s,rfl⟩:=ih;exact ⟨.allLen t s,rfl⟩

-- A carrier covering the length of every argument in a finite list.
-- Its construction is an actual finite formed term, not a model axiom.
def listCarrier {n:Nat}:List (Term n)→Term n
 | []=>one
 | a::l=>sumCarrier a (listCarrier l)

theorem listCarrier_dom {P:Structure}{M:Model}(B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)
    {n:Nat}(x:Env P n)(l:List (Term n))(t:Term n)(ht:t∈l):
    M.le (B.num (value P t x)) (B.num (value P (listCarrier l) x)):=by
  induction l with
  | nil=>simp at ht
  | cons a l ih=>
    simp only [List.mem_cons] at ht
    rcases ht with rfl|ht
    · exact H.trans _ _ _ (H.addL _ _) (K.sum x _ _)
    · exact H.trans _ _ _ (ih ht) (H.trans _ _ _ (H.addR _ _) (K.sum x _ _))

theorem std_order : OrderFacts stdCanonical:=by
  constructor
  · exact Nat.le_refl
  · exact fun _ _ _ => Nat.le_trans
  · exact Nat.zero_le
  · exact fun a b=>Nat.le_add_right a b
  · exact fun a b=>Nat.le_add_left b a
  · exact fun _ _ _ _=>Nat.add_le_add
  · exact fun _ _ _ _=>Nat.mul_le_mul

theorem std_carriers : CarrierLaws standardBridge:=by
  constructor
  · intro n x
    exact Nat.zero_le _
  · intro n x
    change 1≤Nat.size (value standardStructure (one:Term n) x)
    rw [value_one];change 1≤Nat.size 1;rw [Nat.size_one]
  · intro n x u v
    change Nat.size (value standardStructure u x)+Nat.size (value standardStructure v x)≤
      Nat.size (value standardStructure (sumCarrier u v) x)
    rw [sumCarrier,value_mul,value_sh,value_sh,value_one]
    exact sum_carrier_standard ![value standardStructure u x,value standardStructure v x]
  · intro n x u v
    change Nat.size (value standardStructure u x)*Nat.size (value standardStructure v x)≤
      Nat.size (value standardStructure (prodCarrier u v) x)
    rw [prodCarrier,value_sh]
    exact prod_carrier_standard ![value standardStructure u x,value standardStructure v x]

theorem literal_bounded_transfer {P:Structure}(HU:UOpen P)(H:SmallFacts P)
    {n:Nat}(p:Formula)(a b:Map n)(c:Term n)
    (hstd:∀x:Args n,∀i,
      stdCanonical.le (nEnv standardBridge x a i) (standardBridge.num (value standardStructure c x)))
    (sstd:∀x:Args n,∀i,
      stdCanonical.le (stdCanonical.length (sEnv standardBridge x b i)) (standardBridge.num (value standardStructure c x)))
    (hs:∀x:Args n,Eval stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) p)
    (x:Env P n)
    (hn:∀i,(lenModel P H).le (nEnv (lenBridge P H) x a i) ((lenBridge P H).num (value P c x)))
    (hc:∀i,(lenModel P H).le ((lenModel P H).length (sEnv (lenBridge P H) x b i)) ((lenBridge P H).num (value P c x))):
    Eval (lenModel P H) (nEnv (lenBridge P H) x a) (sEnv (lenBridge P H) x b) p:=by
  obtain ⟨q,hq⟩:=sharp_surj (literalSharp_syntax a b c p)
  have hs' (y:Args n):Holds standardStructure y (bEmbed (ATG.BinaryPVSharpSearch1071.sharpB q)):=by
    rw [hq]
    exact (literalSharp_exact standardBridge std_order std_carriers (fun a b h=>⟨a,rfl⟩) y a b c p (hstd y) (sstd y)).mp
      ((bound_exact standardBridge p y a b).mpr (hs y))
  have hm:Holds P x (bEmbed (ATG.BinaryPVSharpSearch1071.sharpB q)):=
    universal_sharp_transfer HU q hs' x
  rw [hq] at hm
  apply (bound_exact (lenBridge P H) p x a b).mp
  exact (literalSharp_exact (lenBridge P H) (UOpen_order HU H) (UOpen_carriers HU H)
    (numeric_down P H) x a b c p hn hc).mpr hm

#print axioms std_order
#print axioms std_carriers
#print axioms sharp_surj
#print axioms listCarrier_dom
#print axioms literal_bounded_transfer
end
end G3510
