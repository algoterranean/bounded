import PaperIPMMGatePlan

namespace PaperI.PMM
open ATG.GuardedGateCompiler
open PaperI.HardNative
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {N k r H : Nat}

def unionTreeDNF {a : Nat} (sign : Bool) (T : Fin a→QueryTree N k) : DNF N k :=
  (List.ofFn fun i=>treeDNF sign (T i)).flatten

theorem unionTree_width {a : Nat} (sign : Bool) (T : Fin a→QueryTree N k) (h:∀ i,HeightLE r (T i)) :
    ∀ t∈unionTreeDNF sign T,t.length≤r := by
  intro t ht
  simp only [unionTreeDNF,List.mem_flatten,List.mem_ofFn] at ht
  obtain ⟨L,⟨i,rfl⟩,hi⟩:=ht
  exact treeDNF_width _ _ _ (h i) _ hi

theorem unionTree_truth {a : Nat} (G : Graph N k) (sign : Bool) (T : Fin a→QueryTree N k) :
    (∃ t∈unionTreeDNF sign T,Contained (edges G) t)↔∃ i,evaluate G (T i)=sign := by
  constructor
  · rintro ⟨t,ht,hc⟩
    simp only [unionTreeDNF,List.mem_flatten,List.mem_ofFn] at ht
    obtain ⟨L,⟨i,rfl⟩,hi⟩:=ht
    exact ⟨i,(treeDNF_eval G _ _).mp ⟨t,hi,hc⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨t,ht,hc⟩:=(treeDNF_eval G _ _).mpr hi
    exact ⟨t,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ht⟩,hc⟩

def localFamily (g : MG) (T : Fin (gateArity g)→QueryTree N k) : Family N k (H+1) :=
  match g with
  | .const _ | .read _ _ | .neg _=>fun j=>if j.val=0 then treeDNF true (T ⟨0,by simp [gateArity]⟩) else []
  | .all a _=>fun j=>if j.val=0 then unionTreeDNF false T else []
  | .any a _=>fun j=>if j.val=0 then unionTreeDNF true T else []
  | .table a _ _=>fun j=>if h:j.val<a then treeDNF true (T ⟨j.val,h⟩) else []
  | .mod _ _ _=>fun _=>[]

def localDecode (g : MG) (H : Nat) (v : Fin (H+1)→Bool) : Bool :=
  match g with
  | .const _ | .read _ _ | .any _ _=>v 0
  | .neg _ | .all _ _=> !(v 0)
  | .table a f _=>f (fun i=>if h:i.val<H+1 then v ⟨i.val,h⟩ else false)
  | .mod _ _ _=>false

theorem localFamily_width (g : MG) (T : Fin (gateArity g)→QueryTree N k)
    (h:∀ i,HeightLE r (T i)) : ∀ j t,t∈localFamily (H:=H) g T j→t.length≤r := by
  cases g <;> intro j t ht <;> simp only [localFamily] at ht
  all_goals first | contradiction | split at ht
  all_goals first | exact treeDNF_width _ _ _ (h _) _ ht | exact unionTree_width _ _ h _ ht | contradiction

theorem localDecode_exact (g : MG) (T : Fin (gateArity g)→QueryTree N k) (G : Graph N k)
    (p : Nat) (X : Nat→Nat→Prop) (hm:noMod g) (hs:smallBound H g)
    (hc:∀ i,evaluate G (T i)=true↔holds p X (gateChild g i))
    (v : Fin (H+1)→Bool) (hv:∀ j,v j=true↔childTrue (localFamily (H:=H) g T) (edges G) j) :
    localDecode g H v=true↔holds p X g := by
  cases g with
  | const b=>
    have h:=hv 0
    simp only [childTrue,localFamily,Fin.val_zero,if_pos rfl] at h
    exact h.trans ((treeDNF_eval G true (T ⟨0,by simp [gateArity]⟩)).trans (hc ⟨0,by simp [gateArity]⟩))
  | read j i=>
    have h:=hv 0
    simp only [childTrue,localFamily,Fin.val_zero,if_pos rfl] at h
    exact h.trans ((treeDNF_eval G true (T ⟨0,by simp [gateArity]⟩)).trans (hc ⟨0,by simp [gateArity]⟩))
  | neg a=>
    have h:=hv 0
    simp only [childTrue,localFamily,Fin.val_zero,if_pos rfl] at h
    have hh:=h.trans ((treeDNF_eval G true (T ⟨0,by simp [gateArity]⟩)).trans (hc ⟨0,by simp [gateArity]⟩))
    change Bool.not (v 0)=true↔¬holds p X a
    change v 0=true↔holds p X a at hh
    cases h0:v 0 <;> simp_all
  | all a f=>
    have h:=hv 0
    simp only [childTrue,localFamily,Fin.val_zero,if_pos rfl] at h
    have hh:=h.trans (unionTree_truth G false T)
    change Bool.not (v 0)=true↔∀ i,holds p X (f i)
    constructor
    · intro ha i
      apply (hc i).mp
      cases he:evaluate G (T i)
      · have hb:=hh.mpr ⟨i,he⟩;simp [hb] at ha
      · rfl
    · intro ha
      cases hb:v 0
      · rfl
      · obtain ⟨i,hi⟩:=hh.mp hb
        have htrue := (hc i).mpr (ha i)
        rw [hi] at htrue
        contradiction
  | any a f=>
    have h:=hv 0
    simp only [childTrue,localFamily,Fin.val_zero,if_pos rfl] at h
    exact h.trans ((unionTree_truth G true T).trans (exists_congr fun i=>hc i))
  | mod a n f=>exact hm.elim
  | table a f g=>
    have hb:a≤H:=hs.1
    have he : (fun i : Fin a=>if h:i.val<H+1 then v ⟨i.val,h⟩ else false) =
        (fun i : Fin a=>decide (holds p X (g i))) := by
      funext i
      have hi:i.val<H+1:=by have:=i.isLt;omega
      have hj:i.val<a:=i.isLt
      have h:=hv (⟨i.val,hi⟩ : Fin (H+1))
      simp only [childTrue,localFamily,dif_pos hj] at h
      have hh:=h.trans ((treeDNF_eval G true (T i)).trans (hc i))
      rw [dif_pos hi]
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using hh
    change f _=true↔f _=true
    rw [he]

#print axioms unionTree_width
#print axioms unionTree_truth
#print axioms localFamily_width
#print axioms localDecode_exact
end
end PaperI.PMM
