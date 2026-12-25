import PaperIPMMDecoder
import Mathlib.Data.Finset.Sigma

/-! The simultaneous decoder can iterate s times and recover s distinct
free paths. The total number of retained layer entries is charged to the
single retained edge set T; it is not s times an uncharged horizon. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {N k l J r s : Nat}

def keepMass (G : Graph N k) (T : Finset (Edge N k)) (D : Finset (Fin N)) : Nat :=
  ∑ z∈D,(keptLayers G T z).card

theorem keepMass_le (G : Graph N k) (T : Finset (Edge N k)) (D : Finset (Fin N)) : keepMass G T D≤T.card := by
  unfold keepMass
  rw [←Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun x : Σ _ : Fin N,Fin k=>edgeAt G x.1 x.2)
  · intro x hx
    have h: x.2∈keptLayers G T x.1 := (Finset.mem_sigma.mp hx).2
    exact (Finset.mem_filter.mp h).2
  · intro x hx y hy he
    have h1 : x.1=y.1 := by simpa [edgeAt_label] using congrArg (label G) he
    have h2 : x.2=y.2 := congrArg Edge.layer he
    cases x;cases y
    simp only at h1 h2
    cases h1;cases h2;rfl

def messageMass {J r k : Nat} (ms : List (Message J r k)) : Nat := (ms.map fun m=>m.keep.card).sum

def runDecoder (G : Graph N k) (F : Family N k J) : List (Message J r k)→Finset (Fin N)→Finset (Edge N k)→
    Option (Finset (Fin N) × Finset (Edge N k))
  | [],D,V=>some (D,V)
  | m::ms,D,V=>do
      let (z,V')←decodeOne G F V m
      runDecoder G F ms (insert z D) V'

theorem decoder_iteration {G : Graph N k} {S : Choice N l} {T : Finset (Edge N k)} {F : Family N k J}
    (W : DecoderWitness G S T F s r) (n : Nat) (D : Finset (Fin N)) (hD:D⊆S.val) (hn:D.card+n=s) :
    ∃ ms : List (Message J r k),∃ D' : Finset (Fin N),ms.length=n ∧ D'⊆S.val ∧ D'.card=s ∧
      runDecoder G F ms D (visible G T D)=some (D',visible G T D') ∧
      messageMass ms+keepMass G T D=keepMass G T D' := by
  induction n generalizing D with
  | zero=>exact ⟨[],D,rfl,hD,by omega,rfl,by simp [messageMass]⟩
  | succ n ih=>
    obtain ⟨m,z,hz,hnew,hkeep,hdecode⟩:=decoder_step W D hD (by omega)
    have hD' : insert z D⊆S.val := Finset.insert_subset_iff.mpr ⟨hz,hD⟩
    have hcard : (insert z D).card=D.card+1 := Finset.card_insert_of_notMem hnew
    obtain ⟨ms,D',hlen,hsub,hsize,hrun,hmass⟩:=ih (insert z D) hD' (by omega)
    refine ⟨m::ms,D',by simp [hlen],hsub,hsize,?_,?_⟩
    · simp [runDecoder,hdecode,hrun]
    · simp only [messageMass,List.map_cons,List.sum_cons] at hmass ⊢
      unfold keepMass at hmass ⊢
      rw [Finset.sum_insert hnew] at hmass
      rw [hkeep]
      omega

theorem decode_all {G : Graph N k} {S : Choice N l} {T : Finset (Edge N k)} {F : Family N k J}
    (W : DecoderWitness G S T F s r) (hT:T.card≤r*s) :
    ∃ ms : List (Message J r k),∃ D : Finset (Fin N),ms.length=s ∧ D⊆S.val ∧ D.card=s ∧
      runDecoder G F ms ∅ (edges G)=some (D,visible G T D) ∧ messageMass ms≤r*s := by
  obtain ⟨ms,D,hlen,hsub,hcard,hrun,hmass⟩:=decoder_iteration W s ∅ (by simp) (by simp)
  rw [visible_initial] at hrun
  have h0:keepMass G T ∅=0 := by simp [keepMass]
  rw [h0,Nat.add_zero] at hmass
  exact ⟨ms,D,hlen,hsub,hcard,hrun,hmass ▸ (keepMass_le G T D).trans hT⟩

#print axioms keepMass_le
#print axioms decoder_iteration
#print axioms decode_all
end
end PaperI.PMM
