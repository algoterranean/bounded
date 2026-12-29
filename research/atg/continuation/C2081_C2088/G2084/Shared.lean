import Producer
namespace ATG.G2084
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.PaperII
noncomputable section
set_option maxHeartbeats 5000000

theorem getD_append_prefix {α:Type} (xs ys:List α) (i:Nat) (d:α) (h:i<xs.length) :
 (xs++ys).getD i d=xs.getD i d := by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem getD_append_head {α:Type} (xs ys:List α) (a d:α) :
 (xs++a::ys).getD xs.length d=a := by
 rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _)]
 simp

def RowCanonical (r:Row) : Prop :=
 (r.tag=0→r.y=0∧r.pivot=0) ∧ (r.tag=2→r.y=0∧r.pivot=0)
def instructionOf (r:Row) : Instr :=
 if r.tag=0 then .premise r.x else if r.tag=1 then .resolution r.x r.y r.pivot else .weaken r.x r.result

theorem compile_shared_one (L:NumLaws) (bs:List Nat) (cap:Nat) (pre post:List Row) (r:Row)
 (hc:RowCanonical r) (hv:rowValid bs (pre++r::post) cap pre.length) :
 compileOne bs pre cap (instructionOf r)=some r := by
 unfold rowValid at hv
 rw [getD_append_head] at hv
 obtain ⟨hcap,hv⟩:=hv
 rcases hv with hin|hres|hweak
 · have hfields:=hc.1 hin.1
   rcases r with ⟨m,t,x,y,p⟩
   dsimp only at hin hfields hcap ⊢
   obtain ⟨rfl,hj,rfl⟩:=hin
   obtain ⟨rfl,rfl⟩:=hfields
   have hcap':bs[x]<2^cap:=by simpa [List.getD_eq_getElem?_getD,hj] using hcap
   simp [instructionOf,compileOne,hj,hcap']
 · have hx:=hres.2.1
   have hy:=hres.2.2.1
   have hval:=hres.2.2.2
   unfold Row.resultAt at hval
   rw [getD_append_prefix pre (r::post) r.x default hx,getD_append_prefix pre (r::post) r.y default hy] at hval
   have hpiv:= (res_code_iff L ..).mp hval
   have he:=resolution_functional L _ _ _ _ hval
   rcases r with ⟨m,t,x,y,p⟩
   dsimp only at hres hx hy hpiv he hcap ⊢
   rw [hres.1]
   rw [he] at hcap ⊢
   simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hy,Option.getD_some] at hpiv hcap ⊢
   simp [instructionOf,compileOne,Row.resultAt,hx,hy,hpiv.1,hpiv.2.1,hcap]
 · have hx:=hweak.2.1
   have hval:=hweak.2.2
   unfold Row.resultAt at hval
   rw [getD_append_prefix pre (r::post) r.x default hx] at hval
   have hfields:=hc.2 hweak.1
   rcases r with ⟨m,t,x,y,p⟩
   dsimp only at hweak hx hval hfields hcap ⊢
   obtain ⟨rfl,rfl⟩:=hfields
   rw [hweak.1]
   have hv' : evalCode weakCode (a2 pre[x].result m)=1 := by simpa [List.getD_eq_getElem?_getD,hx] using hval
   simp [instructionOf,compileOne,Row.resultAt,hx,hv',hcap]

theorem compile_shared_suffix (L:NumLaws) (bs:List Nat) (cap:Nat) (pre todo:List Row)
 (hv:validRows bs (pre++todo) cap) (hc:∀ r∈todo,RowCanonical r) :
 compileOps bs cap pre (todo.map instructionOf)=some (pre++todo) := by
 induction todo generalizing pre with
 | nil=>simp[compileOps]
 | cons r todo ih=>
   have hr:=compile_shared_one L bs cap pre todo r (hc r (by simp)) (hv pre.length (by simp))
   have hs:validRows bs ((pre++[r])++todo) cap:=by simpa [List.append_assoc] using hv
   have hrest:=ih (pre++[r]) hs (fun r hr=>hc r (by simp[hr]))
   simp only [List.map_cons,compileOps,hr]
   simpa [List.append_assoc] using hrest

theorem compile_shared_exact (L:NumLaws) (bs:List Nat) (cap:Nat) (rs:List Row)
 (hv:validRows bs rs cap) (hc:∀ r∈rs,RowCanonical r) :
 compileOps bs cap [] (rs.map instructionOf)=some rs :=
 compile_shared_suffix L bs cap [] rs hv hc


-- Reflect an actual accepted physical packet to canonical row checks;
-- this is the converse direction of G2068 packed_proof_accept.
theorem packed_proof_reflect (L:NumLaws) (w bc lc cap:Nat) (bs:List Nat) (rs:List Row)
 (hbc:bc.size=bs.length) (hlc:lc.size=rs.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields rs,x<2^w.size)
 (hp:evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields rs)) cap)=1) :
 validRows bs rs cap := by
 have hall:=((proof_code_iff L ..).mp hp).2.2.2.2
 intro i hi
 have hil:i<lc.size:=by omega
 have hv:=((local_flag_iff L ..).mp (hall i hil))
 let r := rs.getD i default
 have h0:=row_pack_fields w rs hr i 0 hi (by decide)
 have h1:=row_pack_fields w rs hr i 1 hi (by decide)
 have h2:=row_pack_fields w rs hr i 2 hi (by decide)
 have h3:=row_pack_fields w rs hr i 3 hi (by decide)
 have h4:=row_pack_fields w rs hr i 4 hi (by decide)
 change row w _ i 0=r.result at h0
 change row w _ i 1=r.tag at h1
 change row w _ i 2=r.x at h2
 change row w _ i 3=r.y at h3
 change row w _ i 4=r.pivot at h4
 rw [h0,h1,h2,h3,h4,hbc] at hv
 obtain ⟨hcap,hv⟩:=hv
 have hc:r.result<2^cap:= by
   have hh:0<2^cap:=Nat.pow_pos (by decide)
   exact ((Nat.div_eq_zero_iff).mp hcap).resolve_left (Nat.ne_of_gt hh)
 refine ⟨hc,?_⟩
 rcases hv with hbase|hres|hweak
 · left
   rw [base_pack_get w bs hb _ hbase.2.1] at hbase
   exact hbase
 · right;left
   have hx:=row_pack_fields w rs hr r.x 0 (Nat.lt_trans hres.2.1 hi) (by decide)
   have hy:=row_pack_fields w rs hr r.y 0 (Nat.lt_trans hres.2.2.1 hi) (by decide)
   rw [hx,hy] at hres
   exact hres
 · right;right
   have hx:=row_pack_fields w rs hr r.x 0 (Nat.lt_trans hweak.2.1 hi) (by decide)
   rw [hx] at hweak
   exact hweak

theorem shared_actual_replay (L:NumLaws) (w bc lc cap:Nat) (bs:List Nat) (rs:List Row)
 (hbc:bc.size=bs.length) (hlc:lc.size=rs.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields rs,x<2^w.size)
 (hcanon:∀ r∈rs,RowCanonical r)
 (hp:evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields rs)) cap)=1) :
 compileOps bs cap [] (rs.map instructionOf)=some rs ∧ (rs.map instructionOf).length=rs.length :=
 ⟨compile_shared_exact L bs cap rs (packed_proof_reflect L w bc lc cap bs rs hbc hlc hb hr hp) hcanon,
 (List.length_map _)⟩

#print axioms getD_append_prefix
#print axioms getD_append_head
#print axioms compile_shared_one
#print axioms compile_shared_suffix
#print axioms compile_shared_exact
#print axioms packed_proof_reflect
#print axioms shared_actual_replay
end
end ATG.G2084
