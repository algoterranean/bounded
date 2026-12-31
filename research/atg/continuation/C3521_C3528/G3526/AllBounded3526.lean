import SharpTransfer3526
import ChoiceHull
namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVBoundedInduction
open ATG.TwoSorted ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge ATG.StandardV0
noncomputable section
set_option maxHeartbeats 3500000

def numMap (k:Nat):Map (k+k):=fun i=>if h:i<k then .var ⟨i,by omega⟩ else z
def strMap (k:Nat):Map (k+k):=fun i=>if h:i<k then .var ⟨k+i,by omega⟩ else z
def mapCarrier (k:Nat):Term (k+k):=listCarrier (List.ofFn fun i:Fin (k+k)=>Term.var i)

theorem listCarrier_one {P:Structure}{M:Model}(B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)
    {n:Nat}(x:Env P n)(l:List (Term n)):
    M.le M.one (B.num (value P (listCarrier l) x)):=by
  induction l with
  | nil=>exact K.one x
  | cons a l ih=>exact H.trans _ _ _ ih (H.trans _ _ _ (H.addR _ _) (K.sum x _ _))

theorem map_bound {P:Structure}{M:Model}(B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)
    (k:Nat)(x:Env P (k+k))(i:Nat)(hz:B.num (value P z x)=M.zero):
    M.le (nEnv B x (numMap k) i) (B.num (value P (mapCarrier k) x)) ∧
    M.le (M.length (sEnv B x (strMap k) i)) (B.num (value P (mapCarrier k) x)):=by
  change M.le (B.num (value P (numMap k i) x)) (B.num (value P (mapCarrier k) x))∧
    M.le (M.length (B.str (value P (strMap k i) x))) (B.num (value P (mapCarrier k) x))
  have hlen (t:Term (k+k)):M.length (B.str (value P t x))=B.num (value P t x):=by
    exact (B.len_str _).symm
  rw [hlen]
  unfold numMap strMap
  split
  · rename_i h
    constructor <;> apply listCarrier_dom B H K <;>
      exact List.mem_ofFn.mpr ⟨_,rfl⟩
  · rename_i h
    rw [hz]
    exact ⟨H.zero _,H.zero _⟩

theorem standard_map_zero {n:Nat}(x:Args n):standardBridge.num (value standardStructure (z:Term n) x)=stdCanonical.zero:=by
  rw [value_zero];change Nat.size 0=0;exact Nat.size_zero

theorem canonical_map_zero {P:Structure}(HU:UOpen P)(H:SmallFacts P){n:Nat}(x:Env P n):
    (lenBridge P H).num (value P (z:Term n) x)=(lenModel P H).zero:=by
  apply Subtype.ext
  change L P (value P z x)=smallZero P
  rw [value_zero]
  have h:=HU (n:=0) (.eq (len z) z) (by intro x;change Nat.size 0=0;exact Nat.size_zero) Fin.elim0
  change L P (value P z Fin.elim0)=value P z Fin.elim0 at h
  rw [value_zero] at h
  exact h

theorem all_bounded_transfer {P:Structure}(HU:UOpen P)(H:SmallFacts P)(p:Formula)
    (hs:UniversalTruth stdCanonical p):UniversalTruth (lenModel P H) p:=by
  intro v s
  obtain ⟨k,hk⟩:=ATG.TwoSorted.ChoiceHull.formula_has_scope p
  let a:Map (k+k):=numMap k
  let b:Map (k+k):=strMap k
  let c:Term (k+k):=mapCarrier k
  let x:Env P (k+k):=fun j=>if h:j.val<k then Classical.choose ((lenBridge P H).num_onto (v j.val))
    else s (j.val-k)
  have hv:Agree k v (nEnv (lenBridge P H) x a):=by
    intro i hi
    change v i=(lenBridge P H).num (value P (numMap k i) x)
    unfold numMap
    rw [dif_pos hi]
    change v i=(lenBridge P H).num (x ⟨i,by omega⟩)
    simp only [x,dif_pos hi]
    exact (Classical.choose_spec ((lenBridge P H).num_onto (v i))).symm
  have hstr:Agree k s (sEnv (lenBridge P H) x b):=by
    intro i hi
    change s i=(lenBridge P H).str (value P (strMap k i) x)
    unfold strMap
    rw [dif_pos hi]
    change s i=x ⟨k+i,by omega⟩
    simp [x,show ¬k+i<k from by omega,show k+i-k=i from by omega]
  apply (formula_local p hk hv hstr).mpr
  apply literal_bounded_transfer HU H p a b c (fun y i=>(map_bound standardBridge std_order std_carriers k y i (standard_map_zero y)).1)
    (fun y i=>(map_bound standardBridge std_order std_carriers k y i (standard_map_zero y)).2)
    (fun _=>hs _ _) x
  · intro i;exact (map_bound (lenBridge P H) (UOpen_order HU H) (UOpen_carriers HU H) k x i (canonical_map_zero HU H x)).1
  · intro i;exact (map_bound (lenBridge P H) (UOpen_order HU H) (UOpen_carriers HU H) k x i (canonical_map_zero HU H x)).2

theorem canonical_basic {P:Structure}(HU:UOpen P)(H:SmallFacts P):
    ∀p∈V0.basic,UniversalTruth (lenModel P H) p:=by
  intro p hp
  apply all_bounded_transfer HU H p
  exact std_satisfies_V0 (.bounded p) (.basicOf hp)
#print axioms all_bounded_transfer
#print axioms canonical_basic
end
end G3510
