import Std
namespace ATG.G2236
variable {α:Type} (zero:α) (add:α→α→α)

def sums : List α→List α
 | []=>[zero]
 | a::as=>sums as ++ (sums as).map (add a)

theorem sums_length (L:List α):(sums zero add L).length=2^L.length := by
 induction L with
 | nil=>rfl
 | cons a as ih=>simp[sums,ih,Nat.pow_succ,Nat.mul_two]

theorem zero_in_sums (L:List α):zero∈sums zero add L := by
 induction L with
 | nil=>simp[sums]
 | cons a as ih=>simp[sums,ih]

theorem affine_in_span (b:α)(dirs:List α)(x:α)
 (h:x∈sums zero add dirs):add b x∈sums zero add (b::dirs) := by
 unfold sums
 exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x,h,rfl⟩))

-- Boolean vector addition laws are explicit; no rank oracle.
theorem sum_closed
 (assoc:∀a b c,add (add a b) c=add a (add b c))
 (comm:∀a b,add a b=add b a)
 (zz:∀a,add zero a=a) (cancel:∀a,add a a=zero)
 (L:List α)(x y:α)(hx:x∈sums zero add L)(hy:y∈sums zero add L):
 add x y∈sums zero add L := by
 induction L generalizing x y with
 | nil=>
   simp[sums] at hx hy
   subst x; subst y
   simp[sums,zz]
 | cons a as ih=>
   simp only[sums,List.mem_append,List.mem_map] at hx hy ⊢
   rcases hx with hx|⟨u,hu,rfl⟩ <;> rcases hy with hy|⟨v,hv,rfl⟩
   · exact Or.inl (ih x y hx hy)
   · right
     refine ⟨add x v,ih x v hx hv,?_⟩
     rw[←assoc,comm a x,assoc]
   · right
     exact ⟨add u y,ih u y hu hy,(assoc a u y).symm⟩
   · left
     have hc:add (add a u) (add a v)=add u v := by
       calc
         add (add a u) (add a v) = add (add (add a u) a) v := (assoc _ _ _).symm
         _ = add (add (add a a) u) v := by rw[assoc a u a,comm u a,←assoc a a u]
         _ = add u v := by rw[cancel,zz]
     rw[hc]
     exact ih u v hu hv

theorem sums_subset_closed (U L:List α)
 (contains:∀a∈L,a∈sums zero add U)
 (closed:∀x y,x∈sums zero add U→y∈sums zero add U→add x y∈sums zero add U):
 ∀a∈sums zero add L,a∈sums zero add U := by
 induction L with
 | nil=>intro a ha; simp[sums] at ha; subst a;exact zero_in_sums zero add U
 | cons x xs ih=>
   have hx:=contains x (by simp)
   have hh:=ih (fun a ha=>contains a (by simp[ha]))
   intro a ha
   simp only[sums,List.mem_append,List.mem_map] at ha
   rcases ha with h|⟨y,hy,rfl⟩
   · exact hh a h
   · exact closed x y hx (hh y hy)

theorem nodup_subset_len [BEq α][LawfulBEq α] (a b:List α)
 (hn:a.Nodup)(h:∀x∈a,x∈b):a.length≤b.length := by
 induction a generalizing b with
 | nil=>simp
 | cons x xs ih=>
   have hx:=h x (by simp)
   have hh:∀z∈xs,z∈b.erase x := by
     intro z hz
     have hne:z≠x := by
       intro he;subst z
       exact (List.nodup_cons.mp hn).1 hz
     exact (List.mem_erase_of_ne hne).mpr (h z (by simp[hz]))
   have hlen:=ih (b.erase x) (List.nodup_cons.mp hn).2 hh
   rw[List.length_erase_of_mem hx] at hlen
   simp only[List.length_cons]
   have hp:0<b.length := List.length_pos_of_mem hx
   omega

-- Distinct all subset-sums is binary linear independence. A list of r
-- generators gives <=2^r possible values even if its own sums collide.
theorem rank_receipt_sound [BEq α][LawfulBEq α] (U L:List α)
 (defect:U.length<L.length)
 (contains:∀a∈L,a∈sums zero add U)
 (closed:∀x y,x∈sums zero add U→y∈sums zero add U→add x y∈sums zero add U):
 ¬(sums zero add L).Nodup := by
 intro h
 have hle:=nodup_subset_len (sums zero add L) (sums zero add U) h
   (sums_subset_closed zero add U L contains closed)
 rw[sums_length,sums_length] at hle
 have hl: L.length≤U.length:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp hle
 omega

theorem affine_choice_receipt (U dirs:List α)(b x:α)
 (hb:b∈sums zero add U)
 (hd:∀a∈dirs,a∈sums zero add U)
 (closed:∀x y,x∈sums zero add U→y∈sums zero add U→add x y∈sums zero add U)
 (hx:x∈sums zero add dirs):add b x∈sums zero add U :=
 closed b x hb (sums_subset_closed zero add U dirs hd closed x hx)

theorem rank_receipt_group [BEq α][LawfulBEq α] (U L:List α)
 (assoc:∀a b c,add (add a b) c=add a (add b c))
 (comm:∀a b,add a b=add b a)
 (zz:∀a,add zero a=a) (cancel:∀a,add a a=zero)
 (defect:U.length<L.length)
 (contains:∀a∈L,a∈sums zero add U):
 ¬(sums zero add L).Nodup :=
 rank_receipt_sound zero add U L defect contains
 (fun x y hx hy=>sum_closed zero add assoc comm zz cancel U x y hx hy)

#print axioms sums_length
#print axioms zero_in_sums
#print axioms affine_in_span
#print axioms sum_closed
#print axioms sums_subset_closed
#print axioms nodup_subset_len
#print axioms rank_receipt_sound
#print axioms affine_choice_receipt
#print axioms rank_receipt_group
end ATG.G2236
