import PaidParser
namespace D2594
open ATG.BinaryPVCut ATG.BinaryPVFormation D2586
def TBound (s j:Nat)(st:TState):Prop:=
  st.mode≤3 ∧ st.name≤j ∧ st.sign≤1 ∧ st.maximum≤j ∧ st.count≤j ∧
  st.clause < 2^(2*j+2) ∧ st.db < (B s)^st.count

theorem tbound_step (s j t:Nat)(st:TState)(h:TBound s j st)(hw:2*j+3≤s.size):
    TBound s (j+1) (tokenStep (B s) st t):=by
  obtain ⟨hm,hj,hs,hn,hk,hc,hq⟩:=h
  have hcl:st.clause < B s:=by
    unfold B
    exact hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hA:st.db+st.clause*(B s)^st.count<(B s)^(st.count+1):=
    G2420.append_bound _ _ _ _ hq hcl
  have hm2:st.clause < 2^(2*(j+1)+2):=hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hB:insert st.clause (2*st.name+st.sign) < 2^(2*(j+1)+2):=by
    rw [insert_or]
    exact Nat.or_lt_two_pow hm2 (Nat.pow_lt_pow_right (by decide) (by omega))
  have hpos:0<2^(2*(j+1)+2):=Nat.two_pow_pos _
  have badok:TBound s (j+1) bad:=by
    simp [TBound,bad,hpos]
  unfold tokenStep
  by_cases h0:st.mode=0
  · by_cases ht:t=0
    · simp [h0,ht,TBound,inside,hpos,hq];omega
    · simp [h0,ht,badok]
  · by_cases h1:st.mode=1
    · by_cases ht1:t=1
      · simp [h0,h1,ht1,TBound,ready,hpos,hA];omega
      · by_cases ht2:t=2
        · simp [h0,h1,ht1,ht2,TBound,naming,hm2,hq];omega
        · by_cases ht3:t=3
          · simp [h0,h1,ht1,ht2,ht3,TBound,naming,hm2,hq];omega
          · simp [h0,h1,ht1,ht2,ht3,badok]
    · by_cases h2:st.mode=2
      · by_cases ht4:t=4
        · simp [h0,h1,h2,ht4,TBound,naming,hm2,hq];omega
        · by_cases ht5:t=5 ∧ 0<st.name
          · simp [h0,h1,h2,ht4,ht5,TBound,inside,hB,hq];omega
          · simp [h0,h1,h2,ht4,ht5,badok]
      · simp [h0,h1,h2,badok]

theorem trace_bound (x s L:Nat)(H:2*L+3≤s.size):
    ∀ j≤L,TBound s j (wordTrace x s j):=by
  intro j
  induction j with
  | zero=>intro _;simp [wordTrace,ready,TBound]
  | succ j ih=>
    intro hj
    exact tbound_step s j _ _ (ih (by omega)) (by omega)

theorem invariant_of_width (x s L:Nat)(H:2*L+3≤s.size):
    paidInvariant x s L:=by
  intro j hj
  obtain ⟨hm,hname,hsg,hmax,hk,hc,hdb⟩:=trace_bound x s L H j hj
  let st:=wordTrace x s j
  change st.mode≤3 at hm
  change st.name≤j at hname
  change st.sign≤1 at hsg
  change st.maximum≤j at hmax
  change st.count≤j at hk
  change st.clause < 2^(2*j+2) at hc
  change st.db < (B s)^st.count at hdb
  have hsize:s.size≤radix s:=by
    unfold radix
    have hv:s.size≤4*s.size*s.size:=by
      have hp:1≤s.size:=by omega
      have hh:s.size*1≤s.size*s.size:=Nat.mul_le_mul_left _ hp
      simp at hh
      have h4:s.size*s.size≤4*(s.size*s.size):=by omega
      rw [Nat.mul_assoc];omega
    have hl:4*s.size*s.size≤2^(4*s.size*s.size):=Nat.le_of_lt (Nat.lt_two_pow_self)
    omega
  have hlt3:3 < radix s:=by
    have hs:s.size≥3:=by omega
    have h4:4*s.size*s.size≥4:=by nlinarith
    have hp:2^4≤radix s:=Nat.pow_le_pow_right (by decide) h4
    omega
  have hc':st.clause < radix s:=by
    unfold radix
    apply hc.trans_le
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  have hd':st.db < radix s:=by
    apply hdb.trans_le
    unfold B radix
    rw [←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_left _ (by omega)
  change allFields s st ∧ st.count≤s.size ∧ 2*st.name+st.sign≤s.size
  refine ⟨?_,by omega,by omega⟩
  change allFields s st
  intro a ha
  simp at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem native_formed_initial_paid {x:Nat}{db:List NativeERSound2537.Clause}
    (h:NativeERSound2537.parseRaw x.bits=some db)(s:Nat)(hwidth:2*x.size+3≤s.size):
    ∃ L,x.size=3*L+1 ∧
      evalCode rawProducer ![x,s,L]=encode s (ready (NativeERSound2537.maxVar db)
        db.length (D2570.pack (B s) (db.map D2570.clauseMask))):=by
  obtain ⟨L,hL,hP⟩:=native_formed_initial h s
  exact ⟨L,hL,hP (invariant_of_width x s L (by omega))⟩

#print axioms tbound_step
#print axioms trace_bound
#print axioms invariant_of_width
#print axioms native_formed_initial_paid
end D2594
