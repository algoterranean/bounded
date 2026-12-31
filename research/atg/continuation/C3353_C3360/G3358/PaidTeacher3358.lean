import Std
namespace G3358

theorem expTimeLargeInput (n d C t:Nat)
    (hbase:2^C≤n+2)(ht:t≤2^(C*d)):
    t≤(n+2)^d:=by
  rw [Nat.pow_mul] at ht
  exact Nat.le_trans ht (Nat.pow_le_pow_left hbase d)

theorem natLeTwoPow (d:Nat):d≤2^d:=by
  induction d with
  | zero=>decide
  | succ d ih=>
    rw [Nat.pow_succ]
    have hp:=Nat.two_pow_pos d
    omega

theorem smallInputTime (n d K t:Nat)(hd:K≤d)(ht:t≤K):
    t≤(n+2)^d:=
  Nat.le_trans ht (Nat.le_trans hd (Nat.le_trans (natLeTwoPow d)
    (Nat.pow_le_pow_left (by omega) d)))

-- Base-two paid parameter length 2^d permits an FP referee polynomial
-- in that supplied length, hence exponential in numerical d. For
-- finitely many small inputs the fixed total solver has a uniform
-- constant elapsed bound, independently of source candidate search.
theorem exponentialReferee (n t:Nat→Nat)(valid:Nat→Prop)(C:Nat)
    (ht:∀d,valid d→t d≤2^(C*d))
    (small:∀N,∃K,∀d,valid d→n d<N→t d≤K):
    ∃D,∀d,D≤d→valid d→t d≤(n d+2)^d:=by
  obtain ⟨K,hK⟩:=small (2^C)
  refine ⟨K,?_⟩
  intro d hd hv
  by_cases h:2^C≤n d+2
  · exact expTimeLargeInput (n d) d C (t d) h (ht d hv)
  · exact smallInputTime (n d) d K (t d) hd (hK d hv (by omega))

structure Candidate where
  width:Nat
  valid:Prop
structure Reply where
  elapsed:Nat
  passes:Prop
abbrev Move := Nat→List Reply→Candidate

def Defeat(d:Nat)(c:Candidate)(r:Reply):Prop :=
  ¬c.valid ∨ (r.passes ∧ r.elapsed≤(c.width+2)^d)

def Chrono(d:Nat)(moves:List Move)(pre:List Reply)(rs:List Reply):Prop :=
  match moves,rs with
  | [],[]=>True
  | c::cs,r::rr=>Defeat d (c d pre) r ∧ Chrono d cs (pre++[r]) rr
  | _,_=>False

theorem appendRound(d:Nat)(moves:List Move)(pre rs:List Reply)
    (h:Chrono d moves pre rs)(c:Move)(r:Reply)
    (hc:Defeat d (c d (pre++rs)) r):
    Chrono d (moves++[c]) pre (rs++[r]):=by
  induction moves generalizing pre rs with
  | nil=>
    cases rs with
    | nil=>simpa [Chrono] using hc
    | cons x xs=>exact False.elim h
  | cons x xs ih=>
    cases rs with
    | nil=>exact False.elim h
    | cons y ys=>
      change Defeat d (x d pre) y ∧ Chrono d xs (pre++[y]) ys at h
      change Defeat d (x d pre) y ∧ Chrono d (xs++[c]) (pre++[y]) (ys++[r])
      refine ⟨h.1,ih (pre++[y]) ys h.2 ?_⟩
      simpa [List.append_assoc] using hc

-- R stores the actual external exponential-time generator invariant.
-- Step is supplied by fixed positive universal-search competitor
-- enumeration, not a hypothesis of feasible arbitrary proof extraction.
theorem finitePaidTeacher {R:(Nat→List Reply)→Prop}
    (empty:R (fun _=>[]))
    (step:∀pre:Nat→List Reply,R pre→∀c:Move,
      ∃r:Nat→Reply,R (fun d=>pre d++[r d]) ∧
        (∀d,(c d (pre d)).valid→(r d).passes) ∧
        (∃C,∀d,(c d (pre d)).valid→(r d).elapsed≤2^(C*d)) ∧
        (∀N,∃K,∀d,(c d (pre d)).valid→(c d (pre d)).width<N→(r d).elapsed≤K))
    (moves:List Move):
    ∃answers:Nat→List Reply,R answers∧∃D,∀d,D≤d→Chrono d moves [] (answers d):=by
  have aux:∀l:List Move,∃answers:Nat→List Reply,R answers∧
      ∃D,∀d,D≤d→Chrono d l.reverse [] (answers d):=by
    intro l
    induction l with
    | nil=>exact ⟨fun _=>[],empty,0,fun _ _=>trivial⟩
    | cons c ms ih=>
      rw [List.reverse_cons]
      obtain ⟨pre,hR,K,hpre⟩:=ih
      obtain ⟨r,hR',hpass,⟨C,hbound⟩,hsmall⟩:=step pre hR c
      obtain ⟨D,hD⟩:=exponentialReferee
        (fun d=>(c d (pre d)).width) (fun d=>(r d).elapsed)
        (fun d=>(c d (pre d)).valid) C hbound hsmall
      refine ⟨fun d=>pre d++[r d],hR',max K D,?_⟩
      intro d hd
      have hk:K≤d:=by omega
      have hdd:D≤d:=by omega
      apply appendRound d ms.reverse [] (pre d) (hpre d hk) c (r d)
      simp only [List.nil_append,Defeat]
      classical
      by_cases hv:(c d (pre d)).valid
      · exact Or.inr ⟨hpass d hv,hD d hdd hv⟩
      · exact Or.inl hv
  simpa only [List.reverse_reverse] using aux moves.reverse

-- Literal standard cap specification. Prior G3325 proved the actual
-- capped multiplication loop, with logarithmic iteration budget.
def Paid(B d T:Nat):Prop := min (T+1) (B^d)=T

theorem paidExact(B d T:Nat):Paid B d T↔B^d=T:=by
  unfold Paid
  constructor
  · intro h
    by_cases hh:B^d≤T
    · rwa [Nat.min_eq_right (by omega : B^d≤T+1)] at h
    · rw [Nat.min_eq_left (by omega : T+1≤B^d)] at h
      omega
  · intro h
    rw [h,Nat.min_eq_right (by omega : T≤T+1)]

-- A physical 2^d word and physical B are sufficient inputs to a
-- quasi-polynomial output constructor for B^d. N is combined input
-- size (or any common upper bound on their lengths).
theorem paidTwoQP (B d W N:Nat)(hN:N≠0)(hb:B≤N)(hw:W≤N)
    (hp:Paid 2 d W):
    B^d≤2^((N.log2+1)*(N.log2+1)):=by
  have he:2^d=W:=(paidExact 2 d W).mp hp
  have hd:d≤N.log2:=by
    apply Nat.le_of_not_gt
    intro hh
    have hn:N<2^d:=(Nat.log2_lt hN).mp hh
    omega
  have hB:B≤2^(N.log2+1):=Nat.le_of_lt (Nat.lt_of_le_of_lt hb
    ((Nat.log2_lt hN).mp (by omega)))
  calc
    B^d≤(2^(N.log2+1))^d := Nat.pow_le_pow_left hB d
    _=2^((N.log2+1)*d) := (Nat.pow_mul ..).symm
    _≤2^((N.log2+1)*(N.log2+1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

-- The model-level QP closure and ordinary compiler are supplied
-- externally by actual standard algorithms; this kernel checks the
-- precise implication, not an unconditional existential model claim.
theorem actualTransfer {Good BaseTwo PowTotal:Nat→Prop}{D:Prop}(d:Nat)
    (qp:BaseTwo d→PowTotal d)
    (compiler:Good d→PowTotal d→D)
    (hG:Good d)(hB:BaseTwo d):D:=
  compiler hG (qp hB)

theorem trueBoundary {Good BaseTwo Bad:Nat→Prop}{D:Prop}(d:Nat)
    (part:Bad d↔¬Good d)
    (badPays:Bad d→BaseTwo d)
    (paidGood:Good d→BaseTwo d→D)(hD:¬D):
    Bad d↔BaseTwo d:=
  ⟨badPays,fun hp=>part.mpr (fun hg=>hD (paidGood hg hp))⟩

-- Arithmetic limitation on merely fixed-polynomial-size length closure.
theorem standardPowerGap (a r:Nat)(ha:r<a)(hB:1<2^a):
    (2^a)^r<(2^a)^a:=Nat.pow_lt_pow_right hB ha

-- Base-two payment in FP models pays every FIXED exterior base
-- c via a fixed exterior power of the supplied physical word.
theorem fixedBasePaid(c C d W:Nat)(hc:c≤2^C)(hp:Paid 2 d W):
    c^d≤W^C:=by
  rw [←(paidExact 2 d W).mp hp,←Nat.pow_mul]
  rw [Nat.mul_comm d C]
  exact Nat.le_trans (Nat.pow_le_pow_left hc d) (by simp [Nat.pow_mul])

-- QP-on-paid-word budget can be much larger than degree-d time even
-- at polynomially intermediate raw lengths n=d^2. The inequality is
-- an obstruction to the automatic domination argument, not a lower
-- bound on the actual O or candidate computation.
theorem doubledIndexPow(m:Nat)(hm:3≤m):2*m+1<2^m:=by
  induction m with
  | zero=>omega
  | succ m ih=>
    by_cases hh:3≤m
    · rw [Nat.pow_succ]
      have h:=ih hh
      omega
    · have he:m=2:=by omega
      subst m;decide

theorem intermediateGap(m:Nat)(hm:3≤m):
    let d:=2^m
    (d*d+2)^d < 2^(d*d):=by
  dsimp only
  let d:=2^m
  have hd:0<d:=Nat.two_pow_pos m
  have hbase:d*d+2≤2^(2*m+1):=by
    have he:d*d=2^(m+m):=by
      rw [Nat.pow_add]
    rw [show 2*m+1=m+m+1 by omega,Nat.pow_succ,←he]
    have hp:2≤d*d:=by
      have hd2:2≤d:=by
        have h:=Nat.pow_le_pow_right (by decide : 0<2) (show 1≤m by omega)
        simpa [d] using h
      have hh:=Nat.mul_le_mul hd2 hd2
      omega
    omega
  have hmul:(2*m+1)*d<d*d:=
    Nat.mul_lt_mul_of_pos_right (doubledIndexPow m hm) hd
  calc
    (d*d+2)^d ≤ (2^(2*m+1))^d := Nat.pow_le_pow_left hbase d
    _=2^((2*m+1)*d) := (Nat.pow_mul ..).symm
    _<2^(d*d) := Nat.pow_lt_pow_right (by decide) hmul

#print axioms expTimeLargeInput
#print axioms natLeTwoPow
#print axioms smallInputTime
#print axioms exponentialReferee
#print axioms appendRound
#print axioms finitePaidTeacher
#print axioms paidExact
#print axioms paidTwoQP
#print axioms actualTransfer
#print axioms trueBoundary
#print axioms standardPowerGap
#print axioms fixedBasePaid
#print axioms doubledIndexPow
#print axioms intermediateGap
end G3358
