import GuardedProgramFamilies

namespace ATG.GuardedGateCompiler
open ATG.CoordinateResourcePrograms ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.GuardedPrefixTruthTable PaperI PaperI.Native
noncomputable section

def guardedWord (E : Bits) (H T : Nat) (F : Bits) : Bits :=
  if T≤H then
    match parseMarked .search E,unmark F with
    | some C,some raw => actualWord .search C raw T
    | _,_ => []
  else []

theorem guardedWord_canon (E : Bits) (H T : Nat) (F : Bits) : Canon (guardedWord E H T F) := by
  unfold guardedWord
  split <;> try exact Or.inl rfl
  split <;> try exact Or.inl rfl
  exact Or.inr (by simp [actualWord,packTrace,mark])

theorem guardedWord_correct {E F : Bits} {H T : Nat} {C : Code} {raw : Bits}
    (hT : T≤H) (hE : parseMarked .search E=some C) (hF : unmark F=some raw) :
    checkPackedTrace .search E F T (guardedWord E H T F)=true := by
  rw [show F=mark raw from unmark_exact hF]
  simpa [guardedWord,hT,hE,unmark_mark] using actualWord_checks (F:=raw) T hE

theorem guardedWord_bound (E : Bits) (H T : Nat) (F : Bits) :
    (guardedWord E H T F).length≤21*(E.length+F.length+T+4)^2 := by
  unfold guardedWord
  by_cases hh : T≤H
  · simp only [hh,if_true]
    cases hp : parseMarked .search E
    · simp
    · rename_i C
      cases hf : unmark F
      · simp
      · rename_i raw
        have he := actualWord_checks (F:=raw) T hp
        rw [←unmark_exact hf] at he
        exact checked_packed_length_bound he
  · simp [hh]

theorem canon_unmark_nonempty {F : Bits} (hc : Canon F) (hn : F≠[]) :
    ∃ raw,unmark F=some raw := by
  have he : F.getLast?=some true := hc.resolve_left hn
  rw [List.getLast?_eq_head?_reverse] at he
  unfold unmark
  cases h : F.reverse with
  | nil => simp [h] at he
  | cons a rest =>
    have ha : a=true := by simpa [h] using he
    subst a
    exact ⟨rest.reverse,rfl⟩

theorem raw_bit_mark_prefix (raw : Bits) (i : Nat) (hi : i<raw.length) :
    rawBit i (mark raw) ↔ raw.getD i false=true := by
  simp [rawBit,mark,List.getElem?_append_left hi,List.getD_eq_getElem?_getD]

/-- Query contains output bit w, marked string length l and elapsed t. Table
arity is capped by both polynomial string bound and subpower H. -/
abbrev Query := Nat×Nat×Nat

def tableArity (L H : Nat→Nat) (n : Nat) (q : Query) : Nat :=
  min (H n) (min (L n) (min q.2.2 (q.2.1-1)))

def nativeTable (C : Code) (L H : Nat→Nat) (n : Nat) (q : Query)
    (x : Fin (tableArity L H n q)→Bool) : Bool :=
  traceBit .search C (q.2.1-1) q.2.2 q.1
    (fun i=>if h : i.val<tableArity L H n q then x ⟨i.val,h⟩ else false)

theorem table_actual {E : Bits} {C : Code} (hE : parseMarked .search E=some C)
    (L H : Nat→Nat) (n w t : Nat) (F raw : Bits)
    (hF : F=mark raw) (hL : F.length≤L n) (hT : t≤H n) :
    tableProp (nativeTable C L H n (w,F.length,t)) (fun i=>rawBit i.val F) ↔
      rawBit w (actualWord .search C raw t) := by
  classical
  subst F
  have hr : raw.length≤L n := by simp [mark] at hL; omega
  have hminL : min t raw.length≤L n := (min_le_right _ _).trans hr
  have hminH : min t raw.length≤H n := (min_le_left _ _).trans hT
  have har : tableArity L H n (w,(mark raw).length,t)=min t raw.length := by
    simp [tableArity,mark,min_eq_right hminL,min_eq_right hminH]
  unfold tableProp nativeTable
  have he : (fun i : Fin (min t ((mark raw).length-1)) =>
      if hh : i.val < tableArity L H n (w,(mark raw).length,t) then
        decide (rawBit i.val (mark raw)) else false) =
      (fun i => raw.getD i.val false) := by
    funext i
    have hi : i.val<min t raw.length := by
      have := i.isLt
      simpa [mark] using this
    rw [dif_pos (har.symm ▸ hi),raw_bit_mark_prefix raw i.val (lt_of_lt_of_le hi (min_le_right _ _))]
    cases raw.getD i.val false <;> simp
  rw [he]
  have hEq (l : Nat) (hl : l=raw.length) :
      traceBit .search C l t w (fun i=>raw.getD i.val false)=
      (actualWord .search C raw t).getD w false := by
    subst l
    exact traceBit_correct t w hE
  rw [hEq _ (by simp [mark])]
  rfl

def nativeWordF {m : Nat} {H : Nat→Nat} {t : Nat→List Bool→Nat} {f : Nat→List Bool→Bits}
    (E : Bits) (A : Family m H (fun n X w=>w=t n X))
    (B : Family m H (fun n X w=>rawBit w (f n X)))
    (T L : Nat→Nat) (hT : Growth T) (hL : Growth L)
    (ht : ∀ n X,X.length≤n+2→t n X≤T n)
    (hf : ∀ n X,X.length≤n+2→Canon (f n X) ∧ (f n X).length≤L n) :
    Family m H (fun n X w=>rawBit w (guardedWord E (H n) (t n X) (f n X))) := by
  classical
  cases hp : parseMarked .search E with
  | none =>
    apply (Family.static (fun _ (_:Nat)=>False)).congr
    intro n X hx w
    by_cases h:t n X≤H n <;> simp [guardedWord,hp,h,rawBit]
  | some C =>
    let Lfam := lengthF B L hL hf
    let R := (B.reindex (fun _ (q : Query×Nat)=>q.2)).table
      (tableArity L H) L hL (fun n q=>le_trans (min_le_right _ _) (min_le_left _ _))
      (fun n q=>min_le_left _ _) (nativeTable C L H)
    let M := R.both (Family.static (fun n (q:Query)=>0<q.2.1 ∧ q.2.2≤H n))
    let V := (M.both (Lfam.reindex (fun _ (q : Query)=>q.2.1))).both
      (A.reindex (fun _ (q : Query)=>q.2.2))
    let V' := V.reindex (fun _ (q : (Nat×Nat)×Nat)=>(q.1.1,q.1.2,q.2))
    let W := (V'.any (fun n=>T n+1) (growth_add hT (growth_const 1))).any
      (fun n=>L n+1) (growth_add hL (growth_const 1))
    apply W.congr
    intro n X hx w
    change (∃ l<L n+1, ∃ s<T n+1,
      ((tableProp (nativeTable C L H n (w,l,s)) (fun i=>rawBit i.val (f n X)) ∧
        (0<l ∧ s≤H n)) ∧ l=(f n X).length) ∧ s=t n X) ↔ _
    constructor
    · rintro ⟨l,hl,s,hs,⟨⟨⟨hbit,hpos,hguard⟩,rfl⟩,rfl⟩⟩
      obtain ⟨raw,hraw⟩ := canon_unmark_nonempty (hf n X hx).1 (by
        intro he; simp [he] at hpos)
      rw [guardedWord,if_pos hguard,hp,hraw]
      exact (table_actual hp L H n w (t n X) (f n X) raw (unmark_exact hraw) (hf n X hx).2 hguard).1 hbit
    · intro hbit
      have hguard : t n X≤H n := by
        by_contra hh
        simp [guardedWord,hh,rawBit] at hbit
      cases hraw : unmark (f n X) with
      | none => simp [guardedWord,hguard,hp,hraw,rawBit] at hbit
      | some raw =>
        have he := unmark_exact hraw
        have hpos : 0<(f n X).length := by simp [he,mark]
        rw [guardedWord,if_pos hguard,hp,hraw] at hbit
        refine ⟨(f n X).length,by have := (hf n X hx).2; omega,t n X,by have := ht n X hx; omega,?_,rfl⟩
        exact ⟨⟨(table_actual hp L H n w (t n X) (f n X) raw he (hf n X hx).2 hguard).2 hbit,hpos,hguard⟩,rfl⟩

#print axioms guardedWord_correct
#print axioms guardedWord_bound
#print axioms table_actual
#print axioms nativeWordF
end
end ATG.GuardedGateCompiler
