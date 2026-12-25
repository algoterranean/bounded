import EncodingCount
import CompletionMultiplicity
import BinomialRatio

namespace ATG.ActivityMoment

open ATG.EncodingCount ATG.CompletionMultiplicity ATG.BinomialRatio

/-- The word of s local ranks, each from a graph-dependent active set. -/
def RankWord (b : Nat) : Nat → Type
  | 0 => Unit
  | s+1 => Fin b × RankWord b s

/-- Mixed-radix coding of exactly s choices among b available labels. -/
def wordCode (b : Nat) : (s : Nat) → RankWord b s → Fin (b^s)
  | 0, _ => ⟨0, by simp⟩
  | s+1, w => Fin.cast (Nat.pow_succ b s).symm
      (pack (wordCode b s w.2, w.1))

theorem wordCode_injective (b : Nat) : ∀ s (x y : RankWord b s),
    wordCode b s x = wordCode b s y → x = y := by
  intro s
  induction s with
  | zero => intro x y _; cases x; cases y; rfl
  | succ s ih =>
    intro x y h
    change Fin.cast _ (pack (wordCode b s x.2, x.1)) =
      Fin.cast _ (pack (wordCode b s y.2, y.1)) at h
    have hp : pack (wordCode b s x.2, x.1) = pack (wordCode b s y.2, y.1) := by
      apply Fin.ext
      exact congrArg Fin.val h
    have hu := congrArg unpack hp
    rw [unpack_pack, unpack_pack] at hu
    have h1 := congrArg Prod.snd hu
    have h2 := congrArg Prod.fst hu
    exact Prod.ext h1 (ih _ _ h2)

/-- All genuine sequences of selected active child labels are representable
by ranks in that graph's active list. No efficiency assumption. -/
def reveal {A : Type} (active : List A) :
    (s : Nat) → RankWord active.length s → List A
  | 0, _ => []
  | s+1, w => active.get w.1 :: reveal active s w.2

theorem reveal_complete {A : Type} (active : List A)
    (xs : List A) (h : ∀ x, x ∈ xs → x ∈ active) :
    ∃ w : RankWord active.length xs.length, reveal active xs.length w = xs := by
  induction xs with
  | nil => exact ⟨(), rfl⟩
  | cons x xs ih =>
    obtain ⟨i, hi⟩ := List.get_of_mem (h x (by simp))
    obtain ⟨w, hw⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    exact ⟨(i,w), by simp only [List.length_cons, reveal, hi, hw]⟩

/-- Local capacity bound from an actual injection into non-child advice,
an active rank word and the remaining free-subset slot. -/
theorem local_active_capacity (e D b s H : Nat)
    (enc : Fin e → Fin (D*H) × RankWord b s)
    (inj : ∀ x y, enc x = enc y → x = y) :
    e ≤ D*H*b^s := by
  let f : Fin e → Fin (D*H*b^s) :=
    fun x => pack ((enc x).1, wordCode b s (enc x).2)
  apply pigeonhole f
  intro x y h
  have hp := congrArg unpack h
  change unpack (pack ((enc x).1, wordCode b s (enc x).2)) =
    unpack (pack ((enc y).1, wordCode b s (enc y).2)) at hp
  rw [unpack_pack, unpack_pack] at hp
  apply inj
  have hf := congrArg Prod.fst hp
  have hs := congrArg Prod.snd hp
  exact Prod.ext hf (wordCode_injective b s _ _ hs)

/-- Integer s-th raw moment, with graph multiplicities represented by
one list entry per graph. -/
def moment (weights : List Nat) (s : Nat) : Nat :=
  (weights.map (fun a => a^s)).sum

theorem sum_mul_bound {A : Type} (xs : List A) (f g : A → Nat) (d : Nat)
    (localBound : ∀ a, a ∈ xs → f a ≤ d*g a) :
    (xs.map f).sum ≤ d*(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := localBound x (by simp)
    have ht := ih (fun a ha => localBound a (List.mem_cons_of_mem x ha))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- Raw moment bound with a deterministic activity cap outside exceptional
graphs. The exceptional list can include low-activity graphs too. -/
theorem moment_tail (ordinary exceptional : List Nat) (s B J : Nat)
    (good : ∀ b, b ∈ ordinary → b ≤ B)
    (bad : ∀ b, b ∈ exceptional → b ≤ J) :
    moment (ordinary ++ exceptional) s ≤
      ordinary.length*B^s + exceptional.length*J^s := by
  have h (xs : List Nat) (M : Nat) (hb : ∀ b, b ∈ xs → b ≤ M) :
      moment xs s ≤ xs.length*M^s := by
    induction xs with
    | nil => simp [moment]
    | cons x xs ih =>
      have hpow := Nat.pow_le_pow_left (hb x (by simp)) s
      have ht := ih (fun a ha => hb a (List.mem_cons_of_mem x ha))
      simp only [moment, List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_mul, Nat.one_mul] at *
      omega
  have hg := h ordinary B good
  have he := h exceptional J bad
  have hadd (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.sum_cons, ih, Nat.add_assoc]
  simpa [moment, List.map_append, hadd] using Nat.add_le_add hg he

/-- Activity-moment incidence averaging. The local decoder is an actual
injection with rank words, not a preassumed graph-count inequality.
The lower coverage count and regular full graph incidence identity
are exposed as premises. -/
theorem switching_moment {Graph : Type}
    (graphs : List Graph) (b encCount : Graph → Nat)
    (N l s r D B R F : Nat)
    (hNl : l ≤ N) (hsl : s ≤ l) (hF : 0 < F)
    (lower : B*F ≤ 2*l^(r*s)*(graphs.map encCount).sum)
    (regular : graphs.length*choose N l = R*F)
    (encode : ∀ g, g ∈ graphs →
      Fin (encCount g) → Fin (D^s*choose (N-s) (l-s)) × RankWord (b g) s)
    (injective : ∀ g (h : g ∈ graphs) x y,
      encode g h x = encode g h y → x = y) :
    B*graphs.length*N^s ≤
      2*R*(D*l^(r+1))^s*moment (graphs.map b) s := by
  let M := moment (graphs.map b) s
  have hM : M = (graphs.map (fun g => b g ^ s)).sum := by
    simp [M, moment, List.map_map, Function.comp_def]
  have hcap : (graphs.map encCount).sum ≤ D^s*choose (N-s) (l-s)*M := by
    rw [hM]
    apply sum_mul_bound
    intro g hg
    exact local_active_capacity _ _ _ _ _ (encode g hg) (injective g hg)
  have hscaled : B*F ≤ 2*l^(r*s)*(D^s*choose (N-s) (l-s)*M) :=
    Nat.le_trans lower (Nat.mul_le_mul_left _ hcap)
  have hratio := binomial_ratio N l s hNl hsl
  -- Multiply by N^s and the full regularity identity, then cancel
  -- the positive F and positive Pascal count.
  have hpos : 0 < F*choose N l := Nat.mul_pos hF (choose_pos N l hNl)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    B*graphs.length*N^s*(F*choose N l) =
      B*F*N^s*(graphs.length*choose N l) := by ac_rfl
    _ ≤ (2*l^(r*s)*(D^s*choose (N-s) (l-s)*M))*N^s*
        (graphs.length*choose N l) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hscaled)
    _ = (2*l^(r*s)*D^s*M*(graphs.length*choose N l))*
        (N^s*choose (N-s) (l-s)) := by ac_rfl
    _ ≤ (2*l^(r*s)*D^s*M*(graphs.length*choose N l))*
        (l^s*choose N l) := Nat.mul_le_mul_left _ hratio
    _ = 2*R*(D*l^(r+1))^s*M*(F*choose N l) := by
      rw [regular, Nat.mul_pow, ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.pow_add]
      ac_rfl

/-- Full numerical composition with Z369's nonuniform local path
completion estimates. Restriction-incidence totals and graph-incidence
totals are equated, but local counts, activity and path counts all vary. -/
theorem switching_moment_from_paths {Graph : Type}
    (graphs : List Graph) (counts : List Nat) (b encCount : Graph → Nat)
    (N l k s r D R : Nat)
    (hl : 0 < l) (hNl : l ≤ N) (hsl : s ≤ l)
    (localEstimate : ∀ e, e ∈ counts → ∃ p u,
      p ≤ l ∧ u ≤ p*k ∧ u ≤ r*s ∧ 2*p*(p*k) ≤ l ∧
      (l-p)^(p*k-u)*(fact (l-p))^k ≤ e)
    (sameIncidences : counts.sum = (graphs.map encCount).sum)
    (regular : graphs.length*choose N l = R*(fact l)^k)
    (encode : ∀ g, g ∈ graphs →
      Fin (encCount g) → Fin (D^s*choose (N-s) (l-s)) × RankWord (b g) s)
    (injective : ∀ g (h : g ∈ graphs) x y,
      encode g h x = encode g h y → x = y) :
    counts.length*graphs.length*N^s ≤
      2*R*(D*l^(r+1))^s*moment (graphs.map b) s := by
  have hpt : ∀ e, e ∈ counts → (fact l)^k ≤ 2*l^(r*s)*e := by
    intro e he
    obtain ⟨p,u,hp,hu,hlim,hsmall,hext⟩ := localEstimate e he
    have hfrac := completion_fraction l p k u hl hp hu hsmall
    have hpow := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hl hlim)
    exact Nat.le_trans hfrac (Nat.mul_le_mul hpow hext)
  have hsum := scaled_sum counts ((fact l)^k) (2*l^(r*s)) hpt
  rw [sameIncidences] at hsum
  exact switching_moment graphs b encCount N l s r D counts.length R _
    hNl hsl (Nat.pow_pos (fact_positive l)) hsum regular encode injective

end ATG.ActivityMoment
#print axioms ATG.ActivityMoment.switching_moment_from_paths
#print axioms ATG.ActivityMoment.switching_moment
#print axioms ATG.ActivityMoment.reveal_complete
