import TaggedBody2471
import StateSize2465
import PaperIIReverseClock1069

/-! Fixed-degree local time accounting. The polynomial is in the
explicitly paid stage ticks and raw input sizes, not in the size of
the unpaid variable-degree descriptor alone. -/
namespace ATG.PaperII.BatchPhysical2471
open ATG.PaperII.BatchPhysical2451 ATG.PaperII.BatchPhysical2459
open ATG.PaperII.BatchRuntime2443
open ATG.PaperII.BatchState2465
open BatchModel (Raw)
open PCMEnum (Routine routineAt decodeRoutine encodeRoutine)
open PNP.Complexity
noncomputable section
set_option maxHeartbeats 1400000

def StageSize (r:Routine)(m:Nat)(F:Raw)(ij:Pair):Nat:=
  m+F.length+stageTicks r ij m+2

def StageDom (r:Routine)(g:Nat→Raw→Pair→Nat):Prop:=
  ∃ p:Polynomial,∀ m F ij,ij.1<m → ij.2<m →
    g m F ij≤p.eval (StageSize r m F ij)

theorem stageDom_mono (r:Routine){f g:Nat→Raw→Pair→Nat}
    (hg:StageDom r g)(h:∀ m F ij,ij.1<m → ij.2<m → f m F ij≤g m F ij):
    StageDom r f:=by
  obtain ⟨p,hp⟩:=hg
  exact ⟨p,fun m F ij hi hj=>(h m F ij hi hj).trans (hp m F ij hi hj)⟩

theorem stageDom_const (r:Routine)(a:Nat):StageDom r (fun _ _ _=>a):=by
  exact ⟨[a],by intro m F ij hi hj; simp [PNP.Complexity.Polynomial.eval]⟩

theorem stageDom_base (r:Routine):StageDom r (StageSize r):=by
  exact ⟨[0,1],by intro m F ij hi hj; simp [PNP.Complexity.Polynomial.eval]⟩

theorem stageDom_add (r:Routine){f g:Nat→Raw→Pair→Nat}
    (hf:StageDom r f)(hg:StageDom r g):StageDom r (fun m F ij=>f m F ij+g m F ij):=by
  obtain ⟨p,hp⟩:=hf
  obtain ⟨q,hq⟩:=hg
  refine ⟨Polynomial.add p q,?_⟩
  intro m F ij hi hj
  rw [PNP.Complexity.Polynomial.eval_add]
  exact Nat.add_le_add (hp m F ij hi hj) (hq m F ij hi hj)

theorem stageDom_mul (r:Routine){f g:Nat→Raw→Pair→Nat}
    (hf:StageDom r f)(hg:StageDom r g):StageDom r (fun m F ij=>f m F ij*g m F ij):=by
  obtain ⟨p,hp⟩:=hf
  obtain ⟨q,hq⟩:=hg
  refine ⟨Polynomial.mul p q,?_⟩
  intro m F ij hi hj
  rw [PNP.Complexity.Polynomial.eval_mul]
  exact Nat.mul_le_mul (hp m F ij hi hj) (hq m F ij hi hj)

theorem stageDom_eval (r:Routine){f:Nat→Raw→Pair→Nat}(hf:StageDom r f)(p:Polynomial):
    StageDom r (fun m F ij=>p.eval (f m F ij)):=by
  obtain ⟨q,hq⟩:=hf
  refine ⟨Polynomial.compose p q,?_⟩
  intro m F ij hi hj
  rw [PNP.Complexity.Polynomial.eval_compose]
  exact PNP.Complexity.Polynomial.eval_mono p (hq m F ij hi hj)

theorem stageDom_m (r:Routine):StageDom r (fun m _ _=>m):=
  stageDom_mono r (stageDom_base r) (by intro m F ij _ _; unfold StageSize;omega)

theorem stageDom_F (r:Routine):StageDom r (fun _ F _=>F.length):=
  stageDom_mono r (stageDom_base r) (by intro m F ij _ _; unfold StageSize;omega)

theorem stageDom_clock0 (r:Routine):StageDom r (fun m _ ij=>generatorClock ij.1 m):=
  stageDom_mono r (stageDom_base r) (by intro m F ij _ _; unfold StageSize stageTicks;omega)

theorem stageDom_clock1 (r:Routine):StageDom r (fun m _ ij=>generatorClock ij.2 m):=
  stageDom_mono r (stageDom_base r) (by intro m F ij _ _; unfold StageSize stageTicks;omega)

theorem routineAt_size2471 (j:Nat):
    (routineAt j).code.length+(routineAt j).degreeWord.length≤j:=by
  unfold routineAt
  cases h:decodeRoutine (PCMEnum.wordAt j) with
  | none=>simp [PCMEnum.defaultRoutine]
  | some r=>
    have hD: ConePack.decode (PCMEnum.wordAt j)=some [r.code,r.degreeWord]:=by
      unfold decodeRoutine at h
      cases hd:ConePack.decode (PCMEnum.wordAt j) with
      | none=>simp [hd] at h
      | some xs=>
        cases xs with
        | nil=>simp [hd] at h
        | cons a xs=>
          cases xs with
          | nil=>simp [hd] at h
          | cons b xs=>
            cases xs with
            | nil=>
              simp only [hd,Bind.bind,Option.bind,Option.some.injEq] at h
              subst r
              rfl
            | cons c xs=>simp [hd] at h
    have hw:=congrArg List.length (ConePack.decode_sound _ _ hD)
    rw [ConePack.encode_exact] at hw
    simp at hw
    simp only [Option.getD_some]
    have hh:=PCMEnum.wordAt_length j
    omega

theorem stageDom_degree0 (r:Routine):StageDom r (fun _ _ ij=>(routineAt ij.1).degree):=
  stageDom_mono r (stageDom_m r) (by
    intro m F ij hi hj
    have h:=routineAt_size2471 ij.1
    unfold Routine.degree
    omega)

theorem stageDom_degree1 (r:Routine):StageDom r (fun _ _ ij=>(routineAt ij.2).degree):=
  stageDom_mono r (stageDom_m r) (by
    intro m F ij hi hj
    have h:=routineAt_size2471 ij.2
    unfold Routine.degree
    omega)

/-- Paid unary candidate scan with arbitrary already-paid context:
the actual clock machine's bound is polynomial in the stage size. -/
theorem stageDom_paid_clock (r:Routine){b t d x:Nat→Raw→Pair→Nat}
    (hb:StageDom r b)(ht:StageDom r t)(hd:StageDom r d)(hx:StageDom r x)(p:Polynomial):
    StageDom r (fun m F ij=>(t m F ij+1)*
      (p.eval (2*(b m F ij+t m F ij+d m F ij+x m F ij)+9)+1)):=by
  have hS:=stageDom_add r (stageDom_add r (stageDom_add r hb ht) hd) hx
  have hN:=stageDom_add r (stageDom_mul r (stageDom_const r 2) hS) (stageDom_const r 9)
  exact stageDom_mul r (stageDom_add r ht (stageDom_const r 1))
    (stageDom_add r (stageDom_eval r hN p) (stageDom_const r 1))

theorem stageDom_actual_budget (r:Routine)(g:Nat→Raw→Pair→Nat)(h:StageDom r g):
    ∃ C e:Nat,∀ m F ij,ij.1<m→ij.2<m→g m F ij≤stageBudget r C e m F ij:=by
  obtain ⟨p,hp⟩:=h
  refine ⟨ATG.PaperII.ReverseClock1069.mass p,2*p.length,?_⟩
  intro m F ij hi hj
  have hb:=ATG.PaperII.ReverseClock1069.eval_bound p (StageSize r m F ij)
  have hS:2≤StageSize r m F ij:=by unfold StageSize;omega
  have hh:(StageSize r m F ij+2)^p.length≤(StageSize r m F ij)^(2*p.length):=by
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    rw [pow_two]
    have h:=Nat.mul_le_mul_left (StageSize r m F ij) hS
    omega
  unfold stageBudget StageSize at *
  exact (hp m F ij hi hj).trans (hb.trans ((Nat.mul_le_mul_left _ hh).trans (Nat.le_add_right _ _)))

#print axioms routineAt_size2471
#print axioms stageDom_paid_clock
end
end ATG.PaperII.BatchPhysical2471
