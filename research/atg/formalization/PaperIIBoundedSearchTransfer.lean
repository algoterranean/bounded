import PaperIIStandardNativeDecision
/-! Bounded-number witness selection in the actual first-order source
model. Once the concrete finite search operation is among named closed
operations, bounded quantification agrees with the coordinate matrix.
No unrestricted string witness search is inferred. -/
namespace ATG.PaperII.BoundedSearchTransfer
open PaperI.Native ATG.PaperII ATG.PaperII.SourceModel
open ATG.PaperII.SaturatedSourceHull ATG.PaperII.FirstOrderHull
abbrev Bits := PaperI.Native.Bits

def select (B : Nat) (p : Nat→Bool) : Nat := ((List.range (B+1)).find? p).getD 0

theorem select_le (B : Nat) (p : Nat→Bool) : select B p≤B := by
  unfold select
  cases h:(List.range (B+1)).find? p with
  | none=>simp
  | some n=>
    have hn:=List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp; omega

theorem select_correct (B : Nat) (p : Nat→Bool) (h:∃ n≤B,p n=true) :
    select B p≤B ∧ p (select B p)=true := by
  refine ⟨select_le B p,?_⟩
  unfold select
  cases he:(List.range (B+1)).find? p with
  | none=>
    obtain ⟨n,hn,hp⟩:=h
    have hno:¬p n=true:=(List.find?_eq_none.mp he) n (List.mem_range.mpr (by omega))
    contradiction
  | some n=>exact List.find?_some he

theorem repval_nat_exact (U : Large Bits) (g : Nat→Routine) (n : Bits→Nat) :
    RepVal U g (fun x=>Sum.inl (n x)) ↔ RepresentedNat U g n := by
  constructor
  · rintro (⟨w,hw,he⟩|⟨m,hm,he⟩)
    · exfalso
      exact U.proper (U.mono (fun _ hx=>Sum.noConfusion hx) he)
    · apply repNat_saturate U g hm
      exact U.mono (fun _ hx=>Sum.inl.inj hx) he
  · exact repval_nat U g n

/-- The only new closure needed for a bounded existential test is the
specific actual finite selection function with its supplied numeric
bound. This condition is about a named standard operation, not about
the truth of the target formula. -/
def SearchNamed (S : Signature) {k : Nat} (bound : (Fin k→Val)→Nat)
    (test : (Fin k→Val)→Nat→Bool) : Prop :=
  ∃ op : S.Ops k,∀ a,S.run op a=Sum.inl (select (bound a) (test a))

theorem bounded_exists (S : Signature) (U : Large Bits) (g : Nat→Routine)
    (cl : OpClosed S U g) {k : Nat} (bound : (Fin k→Val)→Nat)
    (test : (Fin k→Val)→Nat→Bool) (hs:SearchNamed S bound test)
    (r : Fin k→Bits→Val) (hr:∀ j,RepVal U g (r j)) :
    U.mem (fun x=>∃ n≤bound (fun j=>r j x),test (fun j=>r j x) n=true) ↔
      ∃ n : Bits→Nat,RepresentedNat U g n ∧
        U.mem (fun x=>n x≤bound (fun j=>r j x) ∧ test (fun j=>r j x) (n x)=true) := by
  constructor
  · intro h
    obtain ⟨op,hop⟩:=hs
    let n:=fun x=>select (bound (fun j=>r j x)) (test (fun j=>r j x))
    have hn:RepVal U g (fun x=>Sum.inl (n x)):=by
      have hrep:=cl k op r hr
      apply repval_saturate U g hrep
      apply U.mono _ U.whole
      intro x _
      exact (hop (fun j=>r j x)).symm
    exact ⟨n,(repval_nat_exact U g n).mp hn,U.mono (fun x hx=>select_correct _ _ hx) h⟩
  · rintro ⟨n,hn,h⟩
    exact U.mono (fun x hx=>⟨n x,hx⟩) h

theorem complement_iff (U : Large Bits) (p : Bits→Prop) :
    U.mem (fun x=>¬p x) ↔ ¬U.mem p := by
  constructor
  · intro hn hp
    exact U.not_both hp hn
  · intro hn
    have hwhole:U.mem (fun x=>p x∨¬p x):=U.mono (fun _ _=>Classical.em _) U.whole
    exact (U.split hwhole).resolve_left hn

/-- The dual bounded universal transfer uses the actual finite search
for a counterexample; no arithmetic initiality is assumed. -/
theorem bounded_forall (S : Signature) (U : Large Bits) (g : Nat→Routine)
    (cl : OpClosed S U g) {k : Nat} (bound : (Fin k→Val)→Nat)
    (test : (Fin k→Val)→Nat→Bool) (hs:SearchNamed S bound (fun a n=>!(test a n)))
    (r : Fin k→Bits→Val) (hr:∀ j,RepVal U g (r j)) :
    U.mem (fun x=>∀ n≤bound (fun j=>r j x),test (fun j=>r j x) n=true) ↔
      ¬∃ n : Bits→Nat,RepresentedNat U g n ∧
        U.mem (fun x=>n x≤bound (fun j=>r j x) ∧ test (fun j=>r j x) (n x)=false) := by
  have he:=bounded_exists S U g cl bound (fun a n=>!(test a n)) hs r hr
  simp only [Bool.not_eq_true'] at he
  rw [←he]
  have hq: (fun x=>∀ n≤bound (fun j=>r j x),test (fun j=>r j x) n=true)=
    (fun x=>¬∃ n≤bound (fun j=>r j x),test (fun j=>r j x) n=false):=by
    funext x
    apply propext
    constructor
    · rintro h ⟨n,hn,hv⟩
      rw [h n hn] at hv
      contradiction
    · intro h n hn
      cases he:test (fun j=>r j x) n
      · exact False.elim (h ⟨n,hn,he⟩)
      · rfl
  rw [hq,complement_iff]

#print axioms select_le
#print axioms select_correct
#print axioms repval_nat_exact
#print axioms bounded_exists
#print axioms complement_iff
#print axioms bounded_forall
end ATG.PaperII.BoundedSearchTransfer
