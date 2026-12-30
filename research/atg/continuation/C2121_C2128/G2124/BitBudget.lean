import G2124base
namespace ATG.G2124
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.G2084 ATG.G2092 ATG.G2100 ATG.G2108 ATG.G2116 ATG.PaperII
noncomputable section
set_option maxHeartbeats 6000000

theorem size_le_paid (L:NumLaws) (x k:Nat) (h:x<2^k) : x.size≤k := by
 induction k generalizing x with
 | zero=>
   have hx:x=0:=by simpa using h
   subst x
   simp[L.size0]
 | succ k ih=>
   by_cases hx:x=0
   · simp[hx,L.size0]
   · rw[L.half _ hx]
     have hh:x/2<2^k:=by rw[Nat.pow_succ] at h;omega
     have hi:=ih _ hh
     omega

theorem small_lt_power (n:Nat) : n<2^n := by
 induction n with
 | zero=>decide
 | succ n ih=>rw[Nat.pow_succ];omega

theorem bounded_bit_index (a p s:Nat) (ha:a<2^s) (h:B a p=1) : p<s := by
 by_cases hp:p<s
 · exact hp
 · have hh:2^s≤2^p:=Nat.pow_le_pow_right (by decide) (by omega)
   unfold B at h
   rw[Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha hh)] at h
   contradiction

theorem row_mem_fields (rs:List Row) (r:Row) (h:r∈rs) (k:Nat) (hk:k<5):
 r.field k∈rowFields rs := by
 induction rs with
 | nil=>simp at h
 | cons a rs ih=>
   rcases List.mem_cons.mp h with rfl|h
   · have hh:k=0∨k=1∨k=2∨k=3∨k=4:=by omega
     rcases hh with rfl|rfl|rfl|rfl|rfl <;> simp[rowFields,Row.field]
   · simp only [rowFields,List.mem_cons]
     exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ih h)))))

theorem tighten_valid (bs:List Nat) (rs:List Row) (cap s:Nat)
 (h:validRows bs rs cap) (hr:∀ x∈rowFields rs,x<2^s) :
 validRows bs rs s := by
 intro i hi
 have hv:=h i hi
 unfold rowValid at hv ⊢
 have hm:rs.getD i default∈rs:=by
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
   simp
 exact ⟨hr _ (row_mem_fields rs _ hm 0 (by decide)),hv.2⟩

-- The new field width depends on input field width and explicit row count,
-- not on numeric cap, which may be exponentially larger than its encoding.
def budget (s N Bc:Nat) := s+N+Bc+3

def fieldsFit (w:Nat) (rs:List Row) := ∀ x∈rowFields rs,x<2^w

theorem fieldsFit_snoc {w:Nat} {rs:List Row} {r:Row}
 (h:fieldsFit w rs) (hr:∀ k<5,r.field k<2^w) : fieldsFit w (rs++[r]) := by
 induction rs with
 | nil=>
   intro x hx
   simp[rowFields] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl
   · exact hr 0 (by decide)
   · exact hr 1 (by decide)
   · exact hr 2 (by decide)
   · exact hr 3 (by decide)
   · exact hr 4 (by decide)
 | cons a rs ih=>
   intro x hx
   simp only [List.cons_append,rowFields,List.mem_cons] at hx
   rcases hx with rfl|rfl|rfl|rfl|rfl|hx
   · exact h _ (by simp[rowFields])
   · exact h _ (by simp[rowFields])
   · exact h _ (by simp[rowFields])
   · exact h _ (by simp[rowFields])
   · exact h _ (by simp[rowFields])
   · exact ih (fun z hz=>h z (by simp[rowFields,hz])) x hx

theorem valid_result (bs:List Nat) (rs:List Row) (s i:Nat) (h:validRows bs rs s) (hi:i<rs.length) :
 Row.resultAt rs i<2^s := (h i hi).1

theorem canonical_fields (L:NumLaws) (bs:List Nat) (rs:List Row) (s n:Nat) (r:Row) (op:Instr)
 (hn:rs.length≤n) (hv:validRows bs rs s) (he:compileOne bs rs s op=some r) :
 ∀ k<5,r.field k<2^(budget s n bs.length) := by
 have hpow:2^s≤2^(budget s n bs.length):=Nat.pow_le_pow_right (by decide) (by unfold budget;omega)
 have hsmall:∀ a≤s+n+bs.length+2,a<2^(budget s n bs.length):=by
   intro a ha
   exact Nat.lt_of_le_of_lt (by unfold budget;omega : a≤budget s n bs.length) (small_lt_power _)
 intro k hk
 have hf:k=0∨k=1∨k=2∨k=3∨k=4:=by omega
 cases op with
 | premise j=>
   simp only [compileOne] at he
   split at he
   · rename_i hh
     simp at hh
     cases he
     rcases hf with rfl|rfl|rfl|rfl|rfl <;> simp only [Row.field]
     · exact Nat.lt_of_lt_of_le hh.2 hpow
     · exact hsmall _ (by omega)
     · exact hsmall _ (by omega)
     · exact hsmall _ (by omega)
     · exact hsmall _ (by omega)
   · contradiction
 | resolution x y p=>
   simp only [compileOne] at he
   split at he
   · rename_i hh
     simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
     rcases hh with ⟨⟨⟨⟨hx,hy⟩,ha⟩,hb⟩,hc⟩
     have hp:=bounded_bit_index _ _ _ (valid_result bs rs s x hv hx) ha
     cases he
     rcases hf with rfl|rfl|rfl|rfl|rfl <;> simp only [Row.field]
     · exact Nat.lt_of_lt_of_le hc hpow
     · exact hsmall _ (by omega)
     · exact hsmall _ (by omega)
     · exact hsmall _ (by omega)
     · exact hsmall _ (by omega)
   · contradiction
 | weaken x m=>
   simp only [compileOne] at he
   split at he
   · rename_i hh
     simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
     rcases hh with ⟨⟨hx,hc⟩,hw⟩
     cases he
     rcases hf with rfl|rfl|rfl|rfl|rfl <;> simp only [Row.field]
     · exact Nat.lt_of_lt_of_le hc hpow
     · exact hsmall _ (by omega)
     · exact hsmall _ (by omega)
     · exact hsmall _ (by omega)
     · exact hsmall _ (by omega)
   · contradiction

theorem compiled_fields_fit (L:NumLaws) (bs:List Nat) (s n:Nat) (rs out:List Row) (ops:List Instr)
 (hf:fieldsFit (budget s n bs.length) rs) (hv:validRows bs rs s)
 (hn:out.length≤n) (he:compileOps bs s rs ops=some out) :
 fieldsFit (budget s n bs.length) out := by
 induction ops generalizing rs with
 | nil=>simp[compileOps] at he;subst out;exact hf
 | cons op ops ih=>
   unfold compileOps at he
   split at he
   · contradiction
   · rename_i r hr
     have hl:=compileOps_length bs s (rs++[r]) out ops he
     have hle:rs.length≤n:=by simp at hl;omega
     exact ih _ (fieldsFit_snoc hf (canonical_fields L bs rs s n r op hle hv hr))
       (validRows_append _ _ _ _ hv (compileOne_valid L _ _ _ _ _ hr)) he

theorem goal_fit (w:Nat) (js:List Nat) (ks:CNF)
 (hj:∀ x∈js,x<2^w) (hk:∀ c∈ks,clauseMask c<2^w) :
 ∀ x∈goalFields js ks,x<2^w := by
 induction js generalizing ks with
 | nil=>simp[goalFields]
 | cons j js ih=>
   cases ks with
   | nil=>simp[goalFields]
   | cons c cs=>
     intro x hx
     simp only [goalFields,List.mem_cons] at hx
     rcases hx with rfl|rfl|hx
     · exact hj _ (by simp)
     · exact hk _ (by simp)
     · exact ih cs (fun x hx=>hj x (by simp[hx])) (fun x hx=>hk x (by simp[hx])) x hx

-- Concrete output physical (count, width, base, rows, goals) bit lengths,
-- retaining the original cap in the actual checker. The algorithm itself
-- is independent of cap, so validating at the tighter paid width is sound.
theorem fixed_width_compact (L:NumLaws) (w bc lc gc cap:Nat)
 (bs:List Nat) (raw:List Row) (js:List Nat) (ks:CNF)
 (hbc:bc.size=bs.length) (hlc:lc.size=raw.length) (hgc:gc.size=ks.length) (hj:js.length=ks.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields raw,x<2^w.size) (hg:∀ x∈goalFields js ks,x<2^w.size)
 (hcap:∀ x∈bs,x<2^cap)
 (hp:evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields raw)) cap)=1)
 (hq:evalCode goalCode (a5 gc w (packFields w.size (rowFields raw)) lc (packFields w.size (goalFields js ks)))=1) :
 ∃ out:GoalTrace,
 let W:=budget w.size raw.length bs.length
 let nw:=carrier W
 visitGoals raw [] js=some out ∧ out.rows.length≤raw.length ∧ out.calls≤2*raw.length+ks.length ∧
 fieldsFit W out.rows ∧
 evalCode proofCode (a6 (carrier out.rows.length) nw (packFields W bs)
    (carrier bs.length) (packFields W (rowFields out.rows)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) nw (packFields W (rowFields out.rows))
    (carrier out.rows.length) (packFields W (goalFields out.refs ks)))=1 ∧
 (packFields W bs).size≤W*bs.length ∧
 (packFields W (rowFields out.rows)).size≤W*(5*raw.length) ∧
 (packFields W (goalFields out.refs ks)).size≤W*(2*ks.length) := by
 let W:=budget w.size raw.length bs.length
 let nw:=carrier W
 have hw:nw.size=W:=carrier_size L _
 have hv:=packed_proof_reflect L w bc lc cap bs raw hbc hlc hb hr hp
 have hgo:=accepted_goal_reflect L w lc gc raw js ks hlc hgc hj hr hg hq
 have hm:∀ j∈js,j<raw.length:=by
   intro j h
   obtain ⟨i,hi,he⟩:=List.getElem_of_mem h
   have hi':i<ks.length:=by omega
   have hh:=(hgo i hi').1
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,he] at hh
   exact hh
 obtain ⟨out,he,ho⟩:=visitGoals_ok L bs cap raw hv [] js hm
 obtain ⟨alt,hea,hoa⟩:=visitGoals_ok L bs w.size raw (tighten_valid bs raw cap w.size hv hr) [] js hm
 have eq:out=alt:=Option.some.inj (he.symm.trans hea)
 subst alt
 have hlen:=compileOps_length bs cap [] out.rows out.ops ho.1
 have bound:=goal_call_bound ho
 simp at hlen
 have hl:out.rows.length≤raw.length:=by omega
 have hrf:fieldsFit W out.rows:=compiled_fields_fit L bs w.size raw.length [] out.rows out.ops (by simp[fieldsFit,rowFields]) (by simp[validRows]) hl hoa.1
 have href:out.refs.length=ks.length:=ho.2.2.1.trans hj
 have htr:∀ i (hi:i<ks.length),out.refs.getD i 0<out.rows.length ∧
     Row.resultAt out.rows (out.refs.getD i 0)=clauseMask ks[i]:=by
   intro i hi
   have hi':i<js.length:=by omega
   obtain ⟨ha,hb⟩:=ho.2.2.2.1 i hi'
   have hh:=(hgo i hi).2
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'] at hh
   exact ⟨ha,hb.trans hh⟩
 have hpw:2^w.size≤2^W:=Nat.pow_le_pow_right (by decide) (by dsimp[W,budget];omega)
 have hbf:∀ x∈bs,x<2^W:=fun x hx=>Nat.lt_of_lt_of_le (hb x hx) hpw
 have hgf:∀ x∈goalFields out.refs ks,x<2^W:=by
   apply goal_fit
   · intro x hx
     obtain ⟨i,hi,he⟩:=List.getElem_of_mem hx
     have hi':i<ks.length:=by omega
     have hh:=(htr i hi').1
     rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,he] at hh
     simp only [Option.getD_some] at hh
     exact Nat.lt_trans (by dsimp[W,budget];omega : x<W) (small_lt_power W)
   · intro c hc
     obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hc
     obtain ⟨k,hk⟩:=goal_field_mask js ks hj i hi
     exact Nat.lt_of_lt_of_le (hg _ (by rw[←hk];exact List.getElem_mem k)) hpw
 have hvout:=compileOps_valid L bs cap [] out.rows out.ops (by simp[validRows]) ho.1
 have hn:nw≠0:=carrier_nonzero _ (by dsimp[W,budget];omega)
 have hpa:=packed_proof_accept L nw (carrier bs.length) (carrier out.rows.length) cap bs out.rows hn
    (carrier_size L _) (carrier_size L _) (by rw[hw];exact hbf) (by rw[hw];exact hrf) hcap hvout
 have hqa:=packed_goal_accept L nw (carrier out.rows.length) (carrier ks.length) out.rows out.refs ks hn
    (carrier_size L _) (carrier_size L _) href (by rw[hw];exact hrf) (by rw[hw];exact hgf) htr
 rw[hw] at hpa hqa
 refine ⟨out,he,hl,by rw[←hj];exact bound.2.1,hrf,hpa,hqa,?_,?_,?_⟩
 · exact size_le_paid L _ _ (pack_lt _ _ hbf)
 · apply Nat.le_trans (size_le_paid L _ _ (pack_lt _ _ hrf))
   rw[row_fields_length]
   exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)
 · have hs:=size_le_paid L _ _ (pack_lt _ _ hgf)
   rw[goal_fields_length _ _ href] at hs
   exact hs

-- Each mask primitive uses only fixed-width explicit bit words; no
-- exponentiation by the binary numeric cap or source's irrelevant filler.
def maskWord (s a:Nat) : Word := bitWord s (fun i=>decide (B a i=1))
def bitResolve (s:Nat) (a b:Word) (p:Nat):Word :=
 bitWord s (fun i=>(a.getD i false && i != p) || (b.getD i false && i != flipNum p))
def bitWeak (s:Nat) (a b:Word):Bool :=
 ((List.range s).map (fun i=>!a.getD i false || b.getD i false)).all id

theorem maskWord_exact (a b s:Nat) (ha:a<2^s) (hb:b<2^s):
 maskWord s a=maskWord s b ↔ a=b := by
 refine ⟨?_,fun h=>by rw[h]⟩
 intro he
 have hbit:∀ i<s,B a i=B b i:=by
   intro i hi
   have h:=congrArg (fun x:Word=>x.getD i false) he
   unfold maskWord at h
   dsimp only at h
   rw[bitWord_at _ _ _ hi,bitWord_at _ _ _ hi] at h
   have h1:=B_bit a i
   have h2:=B_bit b i
   by_cases h3:B a i=1
   · simp[h3] at h
     omega
   · simp[h3] at h
     omega
 have hh:=low_eq_of_bits a b s hbit
 rwa[Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hh

theorem bitResolve_exact (s a b p:Nat) :
 bitResolve s (maskWord s a) (maskWord s b) p=maskWord s (resolveMask a b p) := by
 unfold bitResolve maskWord bitWord
 apply List.map_congr_left
 intro i hi
 have hi':i<s:=List.mem_range.mp hi
 change ((bitWord s (fun j=>decide (B a j=1))).getD i false && i != p ||
   (bitWord s (fun j=>decide (B b j=1))).getD i false && i != flipNum p)=decide (B (resolveMask a b p) i=1)
 rw[bitWord_at _ _ _ hi',bitWord_at _ _ _ hi',resolve_bits]
 unfold resBit dropped
 have ha:=B_bit a i
 have hb:=B_bit b i
 by_cases h1:i=p <;> by_cases h2:i=flipNum p <;> by_cases h3:B a i=1 <;> by_cases h4:B b i=1 <;>
   simp_all <;> omega

theorem bitResolve_length (s:Nat) (a b:Word) (p:Nat):
 (bitResolve s a b p).length=s := bitWord_length _ _

theorem bitWeak_exact (s a b:Nat) :
 bitWeak s (maskWord s a) (maskWord s b)=true ↔ ∀ i<s,B a i=1→B b i=1 := by
 unfold bitWeak
 rw[List.all_eq_true]
 constructor
 · intro h i hi ha
   have h' := h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
   unfold maskWord at h'
   rw[bitWord_at _ _ _ hi,bitWord_at _ _ _ hi] at h'
   simpa[ha] using h'
 · intro h x hx
   obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
   have hi':i<s:=List.mem_range.mp hi
   unfold maskWord
   rw[bitWord_at _ _ _ hi',bitWord_at _ _ _ hi']
   by_cases ha:B a i=1
   · simp[ha,h i hi' ha]
   · simp[ha]

-- A charged field scan is O(H²), since ≤5N fields of width W,
-- with H=W+G+1. Comparison bound from the actual direct algorithm.
-- This is an arithmetic budget for the explicit bit implementation,
-- not a machine-step theorem for a particular historical TM.
def scanCharge (H cmp calls ex goals:Nat):Nat :=
  13*(H*H)*cmp+100*(H*H)*(calls+ex+goals)
theorem scan_budget (N G H cmp calls ex:Nat)
 (hn:N≤H) (hg:G≤H) (hp:1≤H)
 (hc:cmp≤(3*N+G)*N) (ht:calls≤2*N+G) (he:ex≤N):
 scanCharge H cmp calls ex G≤600*((H*H)*(H*H)) := by
 have hm:cmp≤4*(H*H):=by
   apply Nat.le_trans hc
   have ha:3*N+G≤4*H:=by omega
   have hh:=Nat.mul_le_mul ha hn
   simpa only [Nat.mul_assoc] using hh
 have hsum:calls+ex+G≤5*H:=by omega
 have hH:H≤H*H:=by simpa using Nat.mul_le_mul_left H hp
 have hsum':calls+ex+G≤5*(H*H):=Nat.le_trans hsum (Nat.mul_le_mul_left _ hH)
 have h1:=Nat.mul_le_mul_left (13*(H*H)) hm
 have h2:=Nat.mul_le_mul_left (100*(H*H)) hsum'
 have h3:=Nat.add_le_add h1 h2
 unfold scanCharge
 apply Nat.le_trans h3
 rw[show 13*(H*H)*(4*(H*H))=52*((H*H)*(H*H)) by ac_rfl,
    show 100*(H*H)*(5*(H*H))=500*((H*H)*(H*H)) by ac_rfl]
 omega
#print axioms scan_budget
#print axioms maskWord_exact
#print axioms bitResolve_exact
#print axioms bitResolve_length
#print axioms bitWeak_exact
#print axioms goal_fit
#print axioms fixed_width_compact
#print axioms size_le_paid
#print axioms small_lt_power
#print axioms bounded_bit_index
#print axioms row_mem_fields
#print axioms tighten_valid
#print axioms fieldsFit_snoc
#print axioms valid_result
#print axioms canonical_fields
#print axioms compiled_fields_fit
end
end ATG.G2124
