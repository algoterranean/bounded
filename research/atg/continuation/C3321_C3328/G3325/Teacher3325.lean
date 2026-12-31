import Std
namespace G3325

theorem twicePow (r:Nat)(h:2≤r):2*r≤2^r:=by
  induction r with
  | zero=>omega
  | succ r ih=>
    by_cases hr:2≤r
    · rw [Nat.pow_succ]
      have hi:=ih hr
      omega
    · have he:r=1:=by omega
      subst r;decide

theorem indexPow (r:Nat):r≤2^r:=by
  by_cases h:2≤r
  · have hh:=twicePow r h;omega
  · have he:r=0∨r=1:=by omega
    rcases he with rfl|rfl <;> decide

theorem linearIndexPow (k m:Nat)(h:2*k+4≤m):k*(m+2)≤2^m:=by
  let r:=m-k
  have hr:2≤r:=by dsimp [r];omega
  have hl:m+2≤2*r:=by dsimp [r];omega
  have hs:m=k+r:=by dsimp [r];omega
  have hh:=Nat.mul_le_mul (indexPow k) (Nat.le_trans hl (twicePow r hr))
  rw [←Nat.pow_add,←hs] at hh
  exact hh

theorem polyDominated (k:Nat):∃K,∀d,K≤d→(d+2)^k≤2^d:=by
  refine ⟨2^(2*k+4),?_⟩
  intro d hd
  have hz:d≠0:=by
    have hp:=Nat.two_pow_pos (2*k+4)
    omega
  let m:=d.log2
  have hm:2*k+4≤m:=by
    apply Nat.le_of_not_gt
    intro h
    exact (Nat.not_lt_of_ge hd) ((Nat.log2_lt hz).mp h)
  have hl:2^m≤d:=by
    apply Nat.le_of_not_gt
    intro h
    have he: d.log2 < m := (Nat.log2_lt hz).mpr h
    exact (Nat.lt_irrefl _) he
  have hu:d<2^(m+1):=(Nat.log2_lt hz).mp (by dsimp [m];omega)
  have hh:d+2≤2^(m+2):=by
    rw [show m+2=(m+1)+1 by omega,Nat.pow_succ]
    have hp:=Nat.two_pow_pos (m+1)
    omega
  calc
    (d+2)^k ≤ (2^(m+2))^k := Nat.pow_le_pow_left hh k
    _ = 2^(k*(m+2)) := by rw [←Nat.pow_mul,Nat.mul_comm]
    _ ≤ 2^(2^m) := Nat.pow_le_pow_right (by decide) (linearIndexPow k m hm)
    _ ≤ 2^d := Nat.pow_le_pow_right (by decide) hl

theorem elapsedEventually (n t:Nat→Nat)(k:Nat)(bound:∀d,t d≤(d+2)^k):
    ∃K,∀d,K≤d→t d≤(n d+2)^d:=by
  obtain ⟨K,hK⟩:=polyDominated k
  exact ⟨K,fun d hd=>Nat.le_trans (bound d)
    (Nat.le_trans (hK d hd) (Nat.pow_le_pow_left (by omega) d))⟩

-- Actual finite clock receipt stores (d+1) clipped one-hot rows at
-- elapsed t, never an entire horizon of (n+2)^d.
theorem clippedSize (d t k:Nat)(h:t≤(d+2)^k):
    (d+1)*(t+1)+1≤(d+2)^(k+2):=by
  have hp:1≤(d+2)^k:=Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have hb:t+1≤(d+2)^k*2:=by omega
  have hm:=Nat.mul_le_mul (show d+1≤d+1 by omega) hb
  have hl:(d+1)*((d+2)^k*2)+1≤(d+2)^(k+2):=by
    rw [Nat.pow_add,Nat.pow_succ,Nat.pow_one]
    -- (d+2)^2 exceeds 2(d+1) by at least 1.
    have hx: (d+1)*2+1≤(d+2)*(d+2):=by
      have hh:=Nat.mul_le_mul_right (d+2) (show 2≤d+2 by omega)
      omega
    have hy:=Nat.mul_le_mul_left ((d+2)^k) hx
    rw [Nat.mul_add,Nat.mul_one] at hy
    have he:(d+1)*((d+2)^k*2)= (d+2)^k*((d+1)*2):=by
      rw [←Nat.mul_assoc,Nat.mul_comm (d+1),Nat.mul_assoc]
    rw [he]
    omega
  omega

-- Candidate is arbitrary raw F,w pair; answer can be a physical receipt
-- or a fixed dummy when valuation fails.
structure Candidate where
  width : Nat
  valid : Prop

structure Reply where
  elapsed : Nat
  accepted : Prop

abbrev Move := Nat→List Reply→Candidate

def Defeats (d:Nat)(c:Candidate)(r:Reply):Prop :=
  ¬c.valid ∨ (r.accepted ∧ r.elapsed≤(c.width+2)^d)

-- A prefix of teachers can be compiled as a single algorithm depending
-- only on numerical d. The step premise is supplied externally by
-- Levin simulation and clipped paid first-record construction; the
-- finite recursion below does NOT assume a single winning oracle.
-- Structural proof using prefixwise event. We store defeat predicate
-- recursively in chronological order to avoid ambiguous list indices.
def Chrono (d:Nat) (moves:List Move)(pre:List Reply)(rs:List Reply):Prop :=
  match moves,rs with
  | [],[]=>True
  | c::cs,r::rr=> Defeats d (c d pre) r ∧ Chrono d cs (pre++[r]) rr
  | _,_=>False

theorem chronoAppend (d:Nat)(moves:List Move)(pre rs:List Reply)
    (h:Chrono d moves pre rs)(c:Move)(r:Reply)
    (hc:Defeats d (c d (pre++rs)) r):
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
      change Defeats d (x d pre) y ∧ Chrono d xs (pre++[y]) ys at h
      change Defeats d (x d pre) y ∧ Chrono d (xs++[c]) (pre++[y]) (ys++[r])
      refine ⟨h.1,ih (pre++[y]) ys h.2 ?_⟩
      simpa [List.append_assoc] using hc

-- Reusable induction on ANY finite adaptive roster. Each teacher is a
-- function of d and earlier compiled replies; only a fixed number of
-- rounds is covered. Roster can depend on earlier physical histories.
theorem finiteTeacher {R:(Nat→List Reply)→Prop}
    (empty:R (fun _=>[]))
    (step:∀pre:Nat→List Reply,R pre→∀c:Move,
      ∃r:Nat→Reply, R (fun d=>pre d++[r d]) ∧
        ∃k,∀d,(c d (pre d)).valid→
          (r d).accepted ∧ (r d).elapsed≤(d+2)^k)
    (moves:List Move):
    ∃answers:Nat→List Reply, R answers ∧ ∃K,∀d,K≤d→Chrono d moves [] (answers d):=by
  have aux:∀l:List Move,∃answers:Nat→List Reply, R answers ∧
      ∃K,∀d,K≤d→Chrono d l.reverse [] (answers d):=by
    intro l
    induction l with
    | nil=>exact ⟨fun _=>[],empty,0,fun _ _=>trivial⟩
    | cons c ms ih=>
      rw [List.reverse_cons]
      obtain ⟨pre,hR,K,hpre⟩:=ih
      obtain ⟨r,hR',k,hvalid⟩:=step pre hR c
      obtain ⟨D,hD⟩:=polyDominated k
      refine ⟨fun d=>pre d++[r d],hR',max K D,?_⟩
      intro d hd
      have hk:K≤d:=by omega
      have hdd:D≤d:=by omega
      apply chronoAppend d ms.reverse [] (pre d) (hpre d hk) c (r d)
      simp only [List.nil_append,Defeats]
      classical
      by_cases hv:(c d (pre d)).valid
      · obtain ⟨ha,ht⟩:=hvalid d hv
        exact Or.inr ⟨ha,Nat.le_trans ht (Nat.le_trans (hD d hdd)
          (Nat.pow_le_pow_left (by omega) d))⟩
      · exact Or.inl hv
  simpa only [List.reverse_reverse] using aux moves.reverse

#print axioms twicePow
#print axioms indexPow
#print axioms linearIndexPow
#print axioms polyDominated
#print axioms elapsedEventually
#print axioms clippedSize
#print axioms chronoAppend
#print axioms finiteTeacher
end G3325
