import PaperISparseReferenceAdapter1074

/-! Enlarging a physical native clock is safe only after proving tape padding
and terminal freezing. These actual run lemmas connect the sparse standard
diagonal to arbitrary earlier stopping times at a fixed ordinary degree. -/
namespace PaperI.SparseNativeClock1075
open PaperI.Native PaperI.SparseEnumeration1072
open ATG.PaperII.Loader
open ATG.PaperII.FairProducer (iterate pad pad_iterate)
noncomputable section
set_option maxHeartbeats 700000

theorem frozen_iterate (k:Kind)(C:Code)(F:Bits)(z:Config)(h:C.q≤z.state)(n:Nat):
    iterate (step k (some C) F) z n=z:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iterate,ih,terminal_frozen h]

theorem iterate_add (g:Config→Config)(z:Config)(a b:Nat):
    iterate g z (a+b)=iterate g (iterate g z a) b:=by
  induction b with
  | zero=>rfl
  | succ b ih=>rw [Nat.add_succ,iterate,iterate,ih]

theorem terminal_clock_extend (E F:Bits)(t T:Nat)(h:t≤T)
    (ht:term E F t):term E F T ∧ yes E F T=yes E F t:=by
  unfold term yes result at *
  cases he:machine E with
  | none=>
    have hi (b n:Nat):iterate (step .search none F) (initial .search none b) n=initial .search none b:=by
      induction n with
      | zero=>rfl
      | succ n ih=>rw [iterate,ih];rfl
    rw [hi T T,hi t t]
    simp [initial,codeQ]
  | some C=>
    have hp:parseMarked .search (mark E)=some C:=he
    rw [he] at ht
    have hC:Legal .search C:=ATG.PaperII.PCMSearchDecode.parsed_legal hp
    let z:=iterate (step .search (some C) F) (initial .search (some C) t) t
    let extra:=T-t
    have hT:T=t+extra:=by omega
    have hz:codeQ (some C)≤z.state:=ht
    have hx:iterate (step .search (some C) F) (initial .search (some C) T) t=pad z extra:=by
      rw [hT]
      exact pad_iterate .search C F t extra t (serialize_exact _ _ hC) (Nat.le_refl _)
    have hxt:C.q≤(pad z extra).state:=hz
    have heq:iterate (step .search (some C) F) (initial .search (some C) T) T=pad z extra:=by
      rw [show T=t+(T-t) by omega,iterate_add]
      rw [←hT,hx,frozen_iterate .search C F _ hxt]
    rw [heq]
    exact ⟨hz,rfl⟩

/-- No literal native machine solves the sparse language at ANY input-dependent
earlier first-terminal clock bounded by the ordinary fixed multiplier. -/
theorem no_bounded_earlier_solver (s:Nat)(E:Bits)(c:Nat)(hc:0<c):
    ¬(∀ F:Bits,∃ t:Nat,t≤c*(F.length+2)^s ∧ term E F t ∧ yes E F t=D s F):=by
  intro hu
  obtain ⟨F,hF⟩:=diagonal_failure s E c hc
  obtain ⟨t,hb,ht,hy⟩:=hu F
  obtain ⟨hterm,heq⟩:=terminal_clock_extend E F t _ hb ht
  exact hF.elim (fun h=>h hterm) (fun h=>h (heq.trans hy))

/-- Exact inclusive clock version. The degree can be zero in the standard
lower theorem, although the common cut's approximants require s≥1. -/
theorem no_fixed_clock_solver (s:Nat)(E:Bits)(c:Nat)(hc:0<c):
    ¬(∀ F:Bits,term E F (c*(F.length+2)^s) ∧ yes E F (c*(F.length+2)^s)=D s F):=by
  intro h
  exact no_bounded_earlier_solver s E c hc
    (fun F=>⟨_,Nat.le_refl _,h F⟩)

#print axioms frozen_iterate
#print axioms iterate_add
#print axioms terminal_clock_extend
#print axioms no_bounded_earlier_solver
#print axioms no_fixed_clock_solver
end
end PaperI.SparseNativeClock1075
