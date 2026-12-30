import Std
/-! Rebuilt from retained Z2499 proof-frontier source. Abstract Nat/logic only. -/
namespace RebuiltFrontier2499

def Cert (P : Nat→Nat→Prop) (b i:Nat) : Prop := ∃ p≤b,P i p

def Frontier (P:Nat→Nat→Prop) (cap b ell:Nat) : Prop :=
  ∃ i,1≤i ∧ i≤ell ∧ (∃ p≤cap,P i p) ∧ ∀ q≤b,¬P (i-1) q

theorem bounded_frontier (P:Nat→Nat→Prop) (b ell:Nat)
    (hz:¬Cert P b 0) (he:Cert P b ell) : Frontier P b b ell := by
  classical
  induction ell with
  | zero=>exact False.elim (hz he)
  | succ ell ih=>
    by_cases h:Cert P b ell
    · obtain ⟨i,hi,hle,hp,hn⟩:=ih h
      exact ⟨i,hi,by omega,hp,hn⟩
    · exact ⟨ell+1,by omega,Nat.le_refl _,he,fun q hq hv=>h ⟨q,hq,hv⟩⟩

def maxBound : List Nat→Nat
  | []=>0
  | b::bs=>max b (maxBound bs)

theorem maxBound_ge (bs:List Nat) (b:Nat) (hb:b∈bs):b≤maxBound bs := by
  induction bs with
  | nil=>simp at hb
  | cons a bs ih=>
    rcases List.mem_cons.mp hb with rfl|hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem finite_exclusions (P:Nat→Nat→Prop) (ell endProof:Nat)
    (hz:∀ q,¬P 0 q) (he:P ell endProof) (bs:List Nat) :
    ∃ i p,1≤i ∧ i≤ell ∧ P i p ∧
      ∀ b∈bs,∀ q≤b,¬P (i-1) q := by
  let B:=max endProof (maxBound bs)
  have h0:¬Cert P B 0:=by rintro ⟨q,_,hq⟩;exact hz q hq
  have h1:Cert P B ell:=⟨endProof,Nat.le_max_left _ _,he⟩
  obtain ⟨i,hi,hle,⟨p,_,hp⟩,hn⟩:=bounded_frontier P B ell h0 h1
  refine ⟨i,p,hi,hle,hp,?_⟩
  intro b hb q hq
  exact hn q (Nat.le_trans hq (Nat.le_trans (maxBound_ge bs b hb) (Nat.le_max_right _ _)))

theorem cap_escape (P:Nat→Nat→Prop) (ell:Nat)
    (hn:¬∃ cap,∀ b,Frontier P cap b ell) :
    ∀ cap,∃ b,∀ i p,1≤i→i≤ell→p≤cap→P i p→∃ q≤b,P (i-1) q := by
  classical
  intro cap
  apply Classical.byContradiction
  intro hno
  apply hn
  refine ⟨cap,?_⟩
  intro b
  apply Classical.byContradiction
  intro hfront
  apply hno
  refine ⟨b,?_⟩
  intro i p hi hle hp hP
  apply Classical.byContradiction
  intro hq
  exact hfront ⟨i,hi,hle,⟨p,hp,hP⟩,fun q hqb hqp=>hq ⟨q,hqb,hqp⟩⟩

theorem proof_jump (A:Nat→Prop) (P:Nat→Nat→Prop) (ell b i:Nat)
    (hi:1≤i) (hle:i≤ell)
    (sound:∀ j p,P j p→¬A j)
    (closed:∀ j,1≤j→j≤ell→A (j-1)→A j)
    (complete:∀ j,¬A j→∃ q,P j q)
    (hs:Cert P b i) (hn:¬Cert P b (i-1)) :
    ∃ q,b<q ∧ P (i-1) q := by
  obtain ⟨p,_,hp⟩:=hs
  have hneg:¬A (i-1):=fun h=>sound i p hp (closed i hi hle h)
  obtain ⟨q,hq⟩:=complete (i-1) hneg
  refine ⟨q,?_,hq⟩
  by_cases h:q≤b
  · exact False.elim (hn ⟨q,h,hq⟩)
  · omega

theorem persistent_boundary {X W P : Type} (half:X→X)
    (Val:X→W→Prop) (Proof:X→P→Prop)
    (sound:∀ x p,Proof x p→¬∃ w,Val x w)
    (closed:∀ x,(∃ w,Val (half x) w)→∃ w,Val x w)
    (x:X) (w:W) (p:P) (hw:Val (half x) w) (hp:Proof x p) : False :=
  sound x p hp (closed x ⟨w,hw⟩)

#print axioms bounded_frontier
#print axioms finite_exclusions
#print axioms cap_escape
#print axioms proof_jump
#print axioms persistent_boundary
end RebuiltFrontier2499
