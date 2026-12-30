import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

namespace Z2803
open Set Filter

variable {W : Type} (len:W→Nat) (base:Nat→Nat) (U:Ultrafilter Nat)

def LengthCut (z:Nat→W):Prop :=
  ∃ k : Nat,{m|len (z m)≤base m^k}∈U

theorem cut_downward {a b:Nat→W}(h:LengthCut len base U b)
    (hab:{m|len (a m)≤len (b m)}∈U):LengthCut len base U a:=by
  obtain ⟨k,hk⟩:=h
  exact ⟨k,mem_of_superset (inter_mem hab hk) (fun m hm=>Nat.le_trans hm.1 hm.2)⟩

theorem cut_two_input {z w out:Nat→W}
    (hz:LengthCut len base U z)(hw:LengthCut len base U w)
    (hb:∀m,2≤base m)
    (growth:∃ c,∀m,len (out m)≤(max (len (z m)) (len (w m))+2)^c):
    LengthCut len base U out:=by
  obtain ⟨i,hi⟩:=hz
  obtain ⟨j,hj⟩:=hw
  obtain ⟨c,hc⟩:=growth
  let k:=max i j
  refine ⟨(k+2)*c,mem_of_superset (inter_mem hi hj) ?_⟩
  intro m hm
  have hbase:1≤base m:=by have h:=hb m;omega
  have hi' : len (z m)≤base m^k :=
    Nat.le_trans hm.1 (Nat.pow_le_pow_right hbase (Nat.le_max_left _ _))
  have hj' : len (w m)≤base m^k :=
    Nat.le_trans hm.2 (Nat.pow_le_pow_right hbase (Nat.le_max_right _ _))
  have hmax:max (len (z m)) (len (w m))≤base m^k:=max_le hi' hj'
  have hpow:1≤base m^k:=Nat.one_le_pow _ _ (by have h:=hb m;omega)
  have hb2:3≤base m^2:=by
    rw [Nat.pow_succ,Nat.pow_one]
    have hmul:=Nat.mul_le_mul (hb m) (hb m)
    omega
  have hsum:max (len (z m)) (len (w m))+2≤base m^(k+2):=by
    rw [Nat.pow_add]
    calc
      _≤base m^k*3:=by omega
      _≤_:=Nat.mul_le_mul_left _ hb2
  calc
    len (out m)≤(max (len (z m)) (len (w m))+2)^c:=hc m
    _≤(base m^(k+2))^c:=Nat.pow_le_pow_left hsum _
    _=base m^((k+2)*c):=(Nat.pow_mul _ _ _).symm

theorem cut_failure (hU:(U:Filter Nat)≤atTop)(hb:∀m,1≤base m)
    (Accept:Nat→W→Prop)
    (hard:∀m q, len q≤base m^m→¬Accept m q)
    (z:Nat→W)(h:LengthCut len base U z):
    {m|Accept m (z m)}∉U:=by
  obtain ⟨k,hk⟩:=h
  have htail:{m:Nat|k≤m}∈U:=hU (mem_atTop_sets.mpr ⟨k,fun _ h=>h⟩)
  have hn : ({m|Accept m (z m)}:Set Nat)ᶜ∈U:=
    mem_of_superset (inter_mem hk htail) (fun m hm=>hard m (z m)
      (Nat.le_trans hm.1 (Nat.pow_le_pow_right (hb m) hm.2)))
  exact Ultrafilter.compl_mem_iff_notMem.mp hn

-- If the proof checker has a polynomial-size transfer, the
-- transfer witness belongs to every full length cut closed in the
-- indicated elementary size range, independently of FP generation.
theorem small_proof_retained {F p:Nat→W}
    (hF:LengthCut len base U F)(hp:LengthCut len base U p)
    (hb:∀m,2≤base m)
    (P Q:W→W→Prop)(hP:{m|P (F m) (p m)}∈U)
    (sim:∃ c,∀f p,P f p→∃q,Q f q∧len q≤(max (len f) (len p)+2)^c)
    (default:W):
    ∃ q:Nat→W,LengthCut len base U q∧{m|Q (F m) (q m)}∈U:=by
  classical
  obtain ⟨c,hc⟩:=sim
  let z:Nat→W:=fun m=>if hp:P (F m) (p m) then Classical.choose (hc _ _ hp) else default
  have hz(m:Nat)(hm:P (F m) (p m)):Q (F m) (z m)∧len (z m)≤(max (len (F m)) (len (p m))+2)^c:=by
    simp only [z,dif_pos hm];exact Classical.choose_spec (hc _ _ hm)
  obtain ⟨i,hi⟩:=hF
  obtain ⟨j,hj⟩:=hp
  let k:=max i j
  refine ⟨z,⟨(k+2)*c,?_⟩,mem_of_superset hP (fun m hm=>(hz m hm).1)⟩
  apply mem_of_superset (inter_mem (inter_mem hi hj) hP)
  intro m hm
  have hbase:1≤base m:=by have h:=hb m;omega
  have hi' :len (F m)≤base m^k:=Nat.le_trans hm.1.1
    (Nat.pow_le_pow_right hbase (Nat.le_max_left _ _))
  have hj' :len (p m)≤base m^k:=Nat.le_trans hm.1.2
    (Nat.pow_le_pow_right hbase (Nat.le_max_right _ _))
  have hmax:max (len (F m)) (len (p m))≤base m^k:=max_le hi' hj'
  have hpow:1≤base m^k:=Nat.one_le_pow _ _ (by have h:=hb m;omega)
  have hb2:3≤base m^2:=by
    rw [Nat.pow_succ,Nat.pow_one]
    have hmul:=Nat.mul_le_mul (hb m) (hb m)
    omega
  have hsum:max (len (F m)) (len (p m))+2≤base m^(k+2):=by
    rw [Nat.pow_add]
    calc
      _≤base m^k*3:=by omega
      _≤_:=Nat.mul_le_mul_left _ hb2
  exact Nat.le_trans (hz m hm.2).2 (by rw [Nat.pow_mul];exact Nat.pow_le_pow_left hsum _)

#print axioms cut_downward
#print axioms cut_two_input
#print axioms cut_failure
#print axioms small_proof_retained
end Z2803
