import PaperIVSeries1083ArenaReference
import PaperIVSeries1078Aperiodic

namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082 ATG.PaperIVSeries1082.Word
open ATG.PaperIVSeries1078
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unnecessarySimpa false

theorem square_width (l a b:Nat)(ha:a<2^refWidth l)(hb:b<2^refWidth l):
 a*b<2^refK l :=by
 have h0:a*b<2^refWidth l*2^refWidth l:=
   Nat.mul_lt_mul_of_lt_of_le ha hb.le (by positivity)
 rw [←pow_add] at h0
 exact h0.trans_le (Nat.pow_le_pow_right (by decide) (by unfold refWidth refK;omega))
theorem small_width (l a:Nat)(h:a<2^refWidth l):a<2^refK l:=
 h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold refWidth refK;omega))
theorem ten_small (l:Nat):10<2^refWidth l:=by
 exact (show 10<2^12 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by unfold refWidth;omega))
theorem index_small (l n:Nat)(hn:n<2^l):2*(n+1)<2^refWidth l:=by
 have hs:n+1≤2^l:=by omega
 have h:2*2^l<2^(l+2):=by
   rw [pow_add]
   have hpos:0<2^l:=by positivity
   norm_num;omega
 exact (lt_of_le_of_lt (Nat.mul_le_mul_left _ hs) h).trans_le
   (Nat.pow_le_pow_right (by decide) (by unfold refWidth;omega))

theorem pow_primary_bounded (l n:Nat)(hn:n<2^l)(w:StageWitness)(hw:w∈checkerWitness n)
 (rs:List PowRow)(hr:rs=w.innerTrace∨rs=w.outerTrace):
 ∀ a∈powerBlock l rs,a<2^refK l:=by
 intro a ha
 obtain ⟨i,hi,h⟩:=List.mem_flatMap.mp ha
 have hrb:∀ r : PowRow, r∈rs → r.exponent<2^refWidth l ∧ r.child<2^refWidth l ∧
     r.square<2^refWidth l ∧ r.value<2^refWidth l:=by
   intro r hm
   have hb:=checker_power_row_binary_fields n w hw r (by rcases hr with rfl|rfl <;> tauto)
   have hs:=checker_size_le n l hn
   refine ⟨Nat.size_le.mp (by unfold refWidth;omega),
     Nat.size_le.mp (by unfold refWidth;omega),
     Nat.size_le.mp (by unfold refWidth;omega),
     Nat.size_le.mp (by unfold refWidth;omega)⟩
 let r:=rs.getD i padPow
 have hvals:r.exponent<2^refWidth l ∧ r.child<2^refWidth l∧r.square<2^refWidth l∧r.value<2^refWidth l:=by
   by_cases hi':i<rs.length
   · apply hrb
     simpa [r,List.getD,List.getElem?_eq_getElem,hi'] using List.getElem_mem hi'
   · have he:r=padPow:=by unfold r;rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi')];rfl
     rw [he];simp only [padPow]
     have ht:=ten_small l
     omega
 simp only [powerPrimary,List.mem_cons,List.not_mem_nil,or_false] at h
 change a=r.exponent∨a=r.child∨a=r.square∨a=r.value∨a=r.child*r.child∨a=r.square*10 at h
 rcases h with h|h|h|h|h|h <;> subst a
 · exact small_width _ _ hvals.1
 · exact small_width _ _ hvals.2.1
 · exact small_width _ _ hvals.2.2.1
 · exact small_width _ _ hvals.2.2.2
 · exact square_width _ _ _ hvals.2.1 hvals.2.1
 · exact square_width _ _ _ hvals.2.2.1 (ten_small _)

theorem stage_primary_bounded (l n:Nat)(hn:n<2^l)(w:StageWitness)(hw:w∈checkerWitness n):
 ∀ a∈stagePrimary l n w,a<2^refK l:=by
 intro a ha
 have hrow:w.row∈(checkerResult n).rows:=by
   obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
   exact hr
 have hb:=(checker_log_binary_resources n).2 w.row hrow
 have hs:=checker_size_le n l hn
 have hp:w.row.p<2^refWidth l:=Nat.size_le.mp (by unfold refWidth;omega)
 have hq:w.row.q<2^refWidth l:=Nat.size_le.mp (by unfold refWidth;omega)
 have hi:w.row.inner<2^refWidth l:=Nat.size_le.mp (by unfold refWidth;omega)
 have ho:w.row.outer<2^refWidth l:=Nat.size_le.mp (by unfold refWidth;omega)
 have hcap:cap n w.row.q<2^refWidth l:=by
   have hqb: w.row.q≤pairBound n:=(checker_rows_bounded n w.row hrow).2.1
   have hc:cap n w.row.q≤capBound n:=by unfold cap capBound;exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hqb) _
   have hsz:=(Nat.size_le_size hc).trans (capBound_bits n)
   apply Nat.size_le.mp;unfold refWidth;omega
 have hn2:=index_small l n hn
 have hn1:n+1<2^refWidth l:=by omega
 have hn0:n<2^refWidth l:=by omega
 have hratio:w.row.outer/w.row.q<2^refWidth l:=(Nat.div_le_self _ _).trans_lt ho
 have hrem:w.row.outer%w.row.q<2^refWidth l:=(Nat.mod_le _ _).trans_lt ho
 have hN:=square_width l n w.row.p hn0 hp
 have hN1:=square_width l (n+1) w.row.p hn1 hp
 simp only [stagePrimary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
 rcases ha with ((h|h|h|h|h|h|h|h|h|h|h|h|h|h|h)|h)|h
 all_goals try subst a
 · exact small_width _ _ hp
 · exact small_width _ _ hq
 · exact small_width _ _ hi
 · exact small_width _ _ ho
 · exact small_width _ _ hcap
 · exact square_width _ _ _ hn2 hq
 · exact small_width _ _ hratio
 · exact small_width _ _ hrem
 · exact square_width _ _ _ hp hratio
 · exact hN
 · exact hN1
 · exact (Nat.div_le_self _ _).trans_lt hN
 · exact (Nat.div_le_self _ _).trans_lt hN1
 · exact (Nat.mod_le _ _).trans_lt hN
 · exact (Nat.mod_le _ _).trans_lt hN1
 · exact pow_primary_bounded _ _ hn w hw _ (Or.inl rfl) _ h
 · exact pow_primary_bounded _ _ hn w hw _ (Or.inr rfl) _ h
theorem ref_primary_bounded (l n:Nat)(hn:n<2^l):
 ∀ a∈refPrimary l n,a<2^refK l:=by
 intro a ha
 have hn2:=index_small l n hn
 have hbit:checkerBit n≤1:=by
   rw [(checker_correct n).2]
   exact mechanical_bit ultraSchedule.slope ultraSchedule.slope_pos.le (ultraSchedule.slope_lt_one rfl rfl).le n
 simp only [refPrimary,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
 rcases ha with (h|h|h|h|h|h|h|h)|h <;> try subst a
 · exact small_width _ _ (by omega)
 · exact small_width _ _ (by omega)
 · exact small_width _ _ hn2
 · exact small_width _ _ (by have ht:=ten_small l;omega)
 · exact small_width _ _ (by have ht:=ten_small l;omega)
 · exact small_width _ _ (by have ht:=ten_small l;omega)
 · exact small_width _ _ (ten_small l)
 · exact small_width _ _ (by have ht:=ten_small l;omega)
 · obtain ⟨w,hw,ha⟩:=List.mem_flatMap.mp h
   exact stage_primary_bounded _ _ hn _ hw _ ha

#print axioms square_width
#print axioms small_width
#print axioms ten_small
#print axioms index_small
#print axioms pow_primary_bounded
#print axioms stage_primary_bounded
#print axioms ref_primary_bounded
end
end ATG.PaperIVSeries1083
