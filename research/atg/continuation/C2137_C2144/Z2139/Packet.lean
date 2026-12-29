import Z2139base
namespace Z2139
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.PaperII
noncomputable section
set_option maxHeartbeats 5000000

def gateCNF (i : Nat) : G → CNF
| .zero => [[neg i]]
| .one => [[pos i]]
| .and a b => [[neg a,neg b,pos i],[pos a,neg i],[pos b,neg i]]
| .xor a b => [[pos a,pos b,neg i],[pos a,neg b,pos i],
                [neg a,pos b,pos i],[neg a,neg b,neg i]]

theorem gateCNF_exact (a : Nat→Bool) (i : Nat) (g : G) :
    Satisfied (gateCNF i g) a ↔ g.clauses a i := by
  cases g with
  | zero => simp [gateCNF,Satisfied,evalClause,neg,G.clauses]
  | one => simp [gateCNF,Satisfied,evalClause,pos,G.clauses]
  | and j k =>
    cases h1:a j <;> cases h2:a k <;> cases h3:a i <;>
      simp [gateCNF,Satisfied,evalClause,pos,neg,G.clauses,andGate,h1,h2,h3]
  | xor j k =>
    cases h1:a j <;> cases h2:a k <;> cases h3:a i <;>
      simp [gateCNF,Satisfied,evalClause,pos,neg,G.clauses,xorGate,h1,h2,h3]

def gatesCNF (i : Nat) : List G→CNF
| []=>[]
| g::gs=>gateCNF i g ++ gatesCNF (i+1) gs

theorem sat_append (f g:CNF) (a:Nat→Bool) :
    Satisfied (f++g) a ↔ Satisfied f a ∧ Satisfied g a := by
  constructor
  · intro h
    exact ⟨fun c hc=>h c (List.mem_append_left _ hc),
      fun c hc=>h c (List.mem_append_right _ hc)⟩
  · rintro ⟨hf,hg⟩ c hc
    rcases List.mem_append.mp hc with h|h
    · exact hf _ h
    · exact hg _ h

theorem gatesCNF_exact (a:Nat→Bool) (i:Nat) (gs:List G) :
    Satisfied (gatesCNF i gs) a ↔ allGates a i gs := by
  induction gs generalizing i with
  | nil=>simp [gatesCNF,Satisfied,allGates]
  | cons g gs ih=>rw [gatesCNF,sat_append,gateCNF_exact,ih,allGates]

theorem sat_prefix_local (f:CNF) (n:Nat)
    (hb:∀ c∈f,∀ l∈c,l.zeroBasedName<n) :
    prefixLocal n (Satisfied f) := by
  intro a b h
  constructor
  · intro hs c hc
    obtain ⟨l,hl,he⟩:=hs c hc
    exact ⟨l,hl,(h _ (hb c hc l hl)).symm.trans he⟩
  · intro hs c hc
    obtain ⟨l,hl,he⟩:=hs c hc
    exact ⟨l,hl,(h _ (hb c hc l hl)).trans he⟩

theorem gate_extension_sat (f:CNF) (n:Nat) (gs:List G)
    (hb:∀ c∈f,∀ l∈c,l.zeroBasedName<n) (hl:legal n gs) :
    (∃ a,Satisfied f a) ↔ ∃ a,Satisfied (f++gatesCNF n gs) a := by
  rw [fresh_extension_sat_iff n gs (Satisfied f) (sat_prefix_local f n hb) hl]
  constructor
  · rintro ⟨a,hf,hg⟩
    exact ⟨a,(sat_append ..).mpr ⟨hf,(gatesCNF_exact ..).mpr hg⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨hf,hg⟩:=(sat_append ..).mp ha
    exact ⟨a,hf,(gatesCNF_exact ..).mp hg⟩

def exactRawRow (bs:List Nat) (rs:List Row) (cap i:Nat) : Prop :=
 let r:=rs.getD i default
 r.result<2^cap ∧
 ((r.tag=0 ∧ r.x<bs.length ∧ r.result=bs.getD r.x 0) ∨
 (r.tag=1 ∧ r.x<i ∧ r.y<i ∧
   (Row.resultAt rs r.x).testBit r.pivot=true ∧
   (Row.resultAt rs r.y).testBit (flipNum r.pivot)=true ∧
   r.result=resolveMask (Row.resultAt rs r.x) (Row.resultAt rs r.y) r.pivot) ∨
 (r.tag=2 ∧ r.x<i ∧ (Row.resultAt rs r.x &&& r.result)=Row.resultAt rs r.x))

theorem exactRawRow_valid (L:NumLaws) (bs:List Nat) (rs:List Row) (cap i:Nat)
 (h:exactRawRow bs rs cap i) : rowValid bs rs cap i := by
 unfold exactRawRow at h
 unfold rowValid
 obtain ⟨hc,h0|h1|h2⟩:=h
 · exact ⟨hc,Or.inl h0⟩
 · obtain ⟨ht,hx,hy,ha,hb,he⟩:=h1
   refine ⟨hc,Or.inr (Or.inl ⟨ht,hx,hy,?_⟩)⟩
   rw [he]
   exact resolve_code_accept L _ _ _ ((bit_test ..).mpr ha) ((bit_test ..).mpr hb)
 · obtain ⟨ht,hx,he⟩:=h2
   refine ⟨hc,Or.inr (Or.inr ⟨ht,hx,?_⟩)⟩
   apply (weak_code_iff L ..).mpr
   intro j hj hbit
   have hh:=congrArg (fun n:Nat=>n.testBit j) he
   simp only [Nat.testBit_and] at hh
   rw [(bit_test ..).mp hbit] at hh
   exact (bit_test ..).mpr (by simpa using hh)

theorem mask_width (c:List Literal) (n:Nat)
 (h:∀ l∈c,l.zeroBasedName<n) : clauseMask c<2^(2*n) := by
 induction c with
 | nil=>simp [clauseMask,Nat.pow_pos]
 | cons l ls ih=>
   rw [clauseMask]
   apply Nat.or_lt_two_pow
   · have hl:l.zeroBasedName<n := h l (by simp)
     have hi:literalIndex l<2*n:=by
       unfold literalIndex
       split <;> omega
     exact Nat.pow_lt_pow_right (by decide) hi
   · exact ih (fun q hq=>h q (by simp[hq]))

def momentWidth (f:CNF) (rs:List Row) (j:Nat) :=
 tapeWidth (rawMasks f) rs [j] ([[]]:CNF)

theorem moment_packet_accept (L:NumLaws) (f:CNF) (rs:List Row) (j n:Nat)
 (hb:∀ c∈f,∀ l∈c,l.zeroBasedName<n)
 (hr:∀ i<rs.length,exactRawRow (rawMasks f) rs (2*n) i)
 (hj:j<rs.length) (he:Row.resultAt rs j=0) :
 let w:=momentWidth f rs j
 evalCode proofCode (a6 (carrier rs.length) w (packFields w.size (rawMasks f))
     (carrier f.length) (packFields w.size (rowFields rs)) (2*n))=1 ∧
 evalCode goalCode (a5 (carrier 1) w (packFields w.size (rowFields rs))
     (carrier rs.length) (packFields w.size (goalFields [j] ([[]]:CNF))))=1 := by
 dsimp only
 let bs:=rawMasks f
 let ks:CNF:=[[]]
 let w:=momentWidth f rs j
 have hw:w≠0:=carrier_nonzero _ (payWidth_pos _)
 have hbf:∀ x∈bs,x<2^w.size:=fun x hx=>paid_fields L _ _ (by simp [bs] at hx; simp [hx])
 have hrf:∀ x∈rowFields rs,x<2^w.size:=fun x hx=>paid_fields L _ _ (by simp[hx])
 have hgf:∀ x∈goalFields [j] ks,x<2^w.size:=fun x hx=>paid_fields L _ _ (by simp [ks] at hx; simp [hx])
 have hcap:∀ x∈bs,x<2^(2*n):=by
   intro x hx
   obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hx
   exact mask_width c n (hb c hc)
 have hv:validRows bs rs (2*n):=fun i hi=>exactRawRow_valid L _ _ _ _ (hr i hi)
 refine ⟨packed_proof_accept L w _ _ _ bs rs hw ?_ (carrier_size L _) hbf hrf hcap hv,
   packed_goal_accept L w _ _ rs [j] ks hw (carrier_size L _) ?_ rfl hrf hgf ?_⟩
 · rw [carrier_size L];simp [bs,rawMasks]
 · rw [carrier_size L];rfl
 · intro i hi
   have h0:i=0:=by simp [ks] at hi;omega
   subst i;exact ⟨hj,he⟩

theorem moment_packet_unsat (L:NumLaws) (f:CNF) (rs:List Row) (j n:Nat)
 (hb:∀ c∈f,∀ l∈c,l.zeroBasedName<n)
 (hr:∀ i<rs.length,exactRawRow (rawMasks f) rs (2*n) i)
 (hj:j<rs.length) (he:Row.resultAt rs j=0) : ¬ ∃ a,Satisfied f a := by
 intro ⟨a,ha⟩
 let w:=momentWidth f rs j
 let ks:CNF:=[[]]
 obtain ⟨hp,hg⟩:=moment_packet_accept L f rs j n hb hr hj he
 have hbc: (carrier f.length).size=f.length:=carrier_size L _
 have hgc: (carrier 1).size=ks.length:=by rw [carrier_size L];rfl
 have hbf:∀ x∈rawMasks f,x<2^w.size:=fun x hx=>paid_fields L _ _ (by simp[hx])
 have hgf:∀ x∈goalFields [j] ks,x<2^w.size:=fun x hx=>paid_fields L _ _ (by simp [ks] at hx; simp [hx])
 have hg0:∀ c∈ks,∀ l∈c,l.zeroBasedName<n:=by simp [ks]
 have hs:=receipt_sat_transport L w (carrier f.length) (carrier rs.length) (carrier 1)
   (packFields w.size (rowFields rs)) n (2*n) f ks [j] a
   hbc hgc rfl hbf hgf hb hg0 hp hg ha
 have hh:=hs [] (by simp [ks])
 simp [evalClause] at hh

theorem gateCNF_bound (i n:Nat) (g:G) (hi:i<n) (hl:g.live i) :
    ∀ c∈gateCNF i g,∀ l∈c,l.zeroBasedName<n := by
  intro c hc l h
  cases g <;> simp [gateCNF,G.live] at hc hl <;>
    rcases hc with rfl|rfl|rfl|rfl <;>
    simp [pos,neg] at h <;> rcases h with rfl|rfl|rfl <;> simp_all <;> omega

theorem gatesCNF_bound (i:Nat) (gs:List G) (hl:legal i gs) :
    ∀ c∈gatesCNF i gs,∀ l∈c,l.zeroBasedName<i+gs.length := by
  induction gs generalizing i with
  | nil=>simp [gatesCNF]
  | cons g gs ih=>
    intro c hc l hm
    rw [gatesCNF,List.mem_append] at hc
    rcases hc with h|h
    · exact gateCNF_bound i _ g (by simp) hl.1 c h l hm
    · have hh:=ih (i+1) hl.2 c h l hm
      simp at hh ⊢
      omega

theorem original_moment_unsat (L:NumLaws) (f:CNF) (gs:List G) (rs:List Row) (j n:Nat)
 (hb:∀ c∈f,∀ l∈c,l.zeroBasedName<n) (hl:legal n gs)
 (hr:∀ i<rs.length,exactRawRow (rawMasks (f++gatesCNF n gs)) rs (2*(n+gs.length)) i)
 (hj:j<rs.length) (he:Row.resultAt rs j=0) : ¬∃ a,Satisfied f a :=
 by
  intro h
  apply moment_packet_unsat L _ _ _ _ ?_ hr hj he ((gate_extension_sat f n gs hb hl).mp h)
  intro c hc l hm
  rcases List.mem_append.mp hc with h|h
  · exact Nat.lt_of_lt_of_le (hb c h l hm) (by omega)
  · exact gatesCNF_bound n gs hl c h l hm

#print axioms gateCNF_exact
#print axioms sat_append
#print axioms gatesCNF_exact
#print axioms sat_prefix_local
#print axioms gate_extension_sat
#print axioms exactRawRow_valid
#print axioms mask_width
#print axioms moment_packet_accept
#print axioms moment_packet_unsat
#print axioms gateCNF_bound
#print axioms gatesCNF_bound
#print axioms original_moment_unsat
end
end Z2139
