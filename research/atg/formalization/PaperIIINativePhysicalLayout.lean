import PaperIIINativeSelectorDNF

namespace ATGPaperIIINativePhysicalLayout
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def sumM (M : Model) : List M.Num→M.Num
  | []=>M.zero
  | a::as=>M.add a (sumM M as)

def Located (M : Model) : List M.Num→M.Num→Nat→M.Num→Prop
  | [],_,_,_=>False
  | a::_,x,0,v=>x=v ∧ strict M v a
  | a::as,x,k+1,v=>∃ y,x=M.add a y ∧ Located M as y k v

variable {M : Model} (BF : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include BF HV s

theorem located_bound (L : List M.Num) (x : M.Num) (k : Nat) (v : M.Num)
    (h : Located M L x k v) : strict M x (sumM M L) := by
  induction L generalizing x k with
  | nil => exact False.elim h
  | cons a as ih =>
    cases k with
    | zero =>
      obtain ⟨rfl,h⟩ := h
      exact strict_le_trans BF HV s _ _ _ h (BF.B8 _ _)
    | succ k =>
      obtain ⟨y,rfl,hy⟩ := h
      exact add_strict_left BF HV s _ _ _ (ih _ _ hy)

theorem located_unique (L : List M.Num) (x : M.Num) (k l : Nat) (v w : M.Num)
    (h : Located M L x k v) (h' : Located M L x l w) : k=l ∧ v=w := by
  induction L generalizing x k l with
  | nil=>exact False.elim h
  | cons a as ih=>
    cases k <;> cases l
    · exact ⟨rfl,h.1.symm.trans h'.1⟩
    · obtain ⟨rfl,hv⟩ := h
      obtain ⟨y,he,hy⟩ := h'
      exact False.elim (hv.2 (BF.B7 _ _ hv.1 (he.symm ▸ BF.B8 _ _)))
    · obtain ⟨rfl,hw⟩ := h'
      obtain ⟨y,he,hy⟩ := h
      exact False.elim (hw.2 (BF.B7 _ _ hw.1 (he.symm ▸ BF.B8 _ _)))
    · obtain ⟨y,he,hy⟩ := h
      obtain ⟨z,he',hz⟩ := h'
      have eq := add_cancel_left BF HV s _ _ _ (he.symm.trans he')
      subst z
      obtain ⟨hkl,hvw⟩ := ih y _ _ hy hz
      exact ⟨congrArg Nat.succ hkl,hvw⟩

theorem located_complete (L : List M.Num) (x : M.Num) (hx : strict M x (sumM M L)) :
    ∃ k v,Located M L x k v := by
  classical
  induction L generalizing x with
  | nil=>exact False.elim (hx.2 (BF.B7 _ _ hx.1 (BF.B9 _)))
  | cons a as ih=>
    by_cases h : strict M x a
    · exact ⟨0,x,rfl,h⟩
    · have h' : M.le a x := by
        rcases BF.B10 a x with h'|h'
        · exact h'
        · exact Classical.byContradiction (fun he=>
          h ⟨h',fun eq=>he (eq ▸ le_refl BF _)⟩)
      obtain ⟨y,he⟩ := (le_difference BF HV s a x).mp h'
      have hy : strict M y (sumM M as) := by
        rw [←he] at hx
        exact strict_cancel_add_left BF HV s _ _ _ hx
      obtain ⟨k,v,hk⟩ := ih y hy
      exact ⟨k+1,v,y,he.symm,hk⟩

def segments (M : Model) (q n T : M.Num) : List M.Num :=
  [M.add q (nv M 2),M.add n (nv M 2),M.mul (nv M 2) (suc M T),
    M.mul (nv M 4) (suc M T),suc M T,suc M T]

theorem segments_size (q n T : M.Num) : sumM M (segments M q n T)=rowSizeM M q n T := by
  unfold segments rowSizeM headBaseM
  simp only [sumM,BF.B3,add_assoc BF HV s]
  have h : M.mul (nv M 2) (suc M T)=M.add (suc M T) (suc M T) := by
    change M.mul (suc M (suc M M.zero)) (suc M T)=_
    rw [suc_mul BF HV s,suc_mul BF HV s,zero_mul BF HV s,zero_add BF HV s]
  rw [h]

inductive Field (M : Model) where
  | state (c : M.Num)
  | input (h : M.Num)
  | head (j h : M.Num)
  | cell (j h b : M.Num)
  | outLen (l : M.Num)
  | outBit (l : M.Num)

def Well (M : Model) (q n T : M.Num) : Field M→Prop
  | .state c=>M.le c (suc M q)
  | .input h=>M.le h (suc M n)
  | .head j h=>M.le j M.one ∧ M.le h T
  | .cell j h b=>M.le j M.one ∧ M.le h T ∧ M.le b M.one
  | .outLen l | .outBit l=>M.le l T

def addr (M : Model) (q n T : M.Num) : Field M→M.Num
  | .state c=>c
  | .input h=>inCol M q h
  | .head j h=>headCol M q n T j h
  | .cell j h b=>M.add (cellCol M q n T j h) b
  | .outLen l=>outLenCol M q n T l
  | .outBit l=>outBitCol M q n T l

def tag (f : Field M) : Nat :=
  match f with | .state _=>0 | .input _=>1 | .head _ _=>2 | .cell _ _ _=>3 | .outLen _=>4 | .outBit _=>5

def inner (M : Model) (T : M.Num) : Field M→M.Num
  | .state c | .input c | .outLen c | .outBit c=>c
  | .head j h=>M.add (M.mul j (suc M T)) h
  | .cell j h b=>M.add (M.mul (nv M 2) (M.add (M.mul j (suc M T)) h)) b

theorem width_suc (a : M.Num) : M.add a (nv M 2)=suc M (suc M a) := by
  change M.add a (suc M (suc M M.zero))=_
  rw [BF.B4,BF.B4,BF.B3]

theorem head_inner_bound (T j h : M.Num) (hj : M.le j M.one) (hh : M.le h T) :
    strict M (M.add (M.mul j (suc M T)) h) (M.mul (nv M 2) (suc M T)) := by
  have H := rect_inside_general BF HV s j M.one h (suc M T) hj ((BF.B11 _ _).mp hh)
  rw [← nv_one BF HV s] at H
  exact H

theorem cell_inner_bound (T j h b : M.Num) (hj : M.le j M.one) (hh : M.le h T) (hb : M.le b M.one) :
    strict M (M.add (M.mul (nv M 2) (M.add (M.mul j (suc M T)) h)) b)
      (M.mul (nv M 4) (suc M T)) := by
  let a := M.add (M.mul j (suc M T)) h
  have ha := head_inner_bound BF HV s T j h hj hh
  have hb' : strict M b (nv M 2) := by rw [← nv_one BF HV s] at hb; exact (BF.B11 _ _).mp hb
  have hh' := rect_inside_general BF HV s a a b (nv M 2) (le_refl BF _) hb'
  have hm := mul_mono BF HV s _ _ (nv M 2) (suc_le_of_strict BF _ _ ha)
  rw [mul_assoc BF HV s,mul_comm BF HV s (suc M T) (nv M 2),← mul_assoc BF HV s,nv_mul BF] at hm
  rw [mul_comm BF HV s (nv M 2) a]
  exact strict_le_trans BF HV s _ _ _ hh' hm

theorem field_located (q n T : M.Num) (f : Field M) (h : Well M q n T f) :
    Located M (segments M q n T) (addr M q n T f) (tag f) (inner M T f) := by
  let A:=M.add q (nv M 2)
  let B:=M.add n (nv M 2)
  let H:=M.mul (nv M 2) (suc M T)
  let D:=M.mul (nv M 4) (suc M T)
  cases f with
  | state c => exact ⟨rfl,by rw [width_suc BF HV s]; exact (BF.B11 _ _).mp h⟩
  | input x => exact ⟨x,rfl,rfl,by rw [width_suc BF HV s]; exact (BF.B11 _ _).mp h⟩
  | head j x =>
    let v := M.add (M.mul j (suc M T)) x
    refine ⟨M.add B v,?_,v,rfl,rfl,head_inner_bound BF HV s T j x h.1 h.2⟩
    exact add_assoc BF HV s _ _ _
  | cell j x b =>
    let v := M.add (M.mul (nv M 2) (M.add (M.mul j (suc M T)) x)) b
    refine ⟨M.add B (M.add H v),?_,M.add H v,rfl,v,rfl,rfl,cell_inner_bound BF HV s T j x b h.1 h.2.1 h.2.2⟩
    simp only [addr,cellCol,cellBaseM,headBaseM,v,A,B,H,add_assoc BF HV s]
  | outLen x =>
    refine ⟨M.add B (M.add H (M.add D x)),?_,M.add H (M.add D x),rfl,M.add D x,rfl,x,rfl,rfl,(BF.B11 _ _).mp h⟩
    simp only [addr,outLenCol,outBaseM,cellBaseM,headBaseM,A,B,H,D,add_assoc BF HV s]
  | outBit x =>
    refine ⟨M.add B (M.add H (M.add D (M.add (suc M T) x))),?_,M.add H (M.add D (M.add (suc M T) x)),rfl,
      M.add D (M.add (suc M T) x),rfl,M.add (suc M T) x,rfl,x,rfl,rfl,(BF.B11 _ _).mp h⟩
    simp only [addr,outBitCol,outBaseM,cellBaseM,headBaseM,A,B,H,D,add_assoc BF HV s]

theorem field_inside (q n T : M.Num) (f : Field M) (h : Well M q n T f) :
    strict M (addr M q n T f) (rowSizeM M q n T) := by
  rw [← segments_size BF HV s]
  exact located_bound BF HV s _ _ _ _ (field_located BF HV s q n T f h)

theorem field_injective (q n T : M.Num) (f g : Field M) (hf : Well M q n T f) (hg : Well M q n T g)
    (he : addr M q n T f=addr M q n T g) : f=g := by
  have hF := field_located BF HV s q n T f hf
  have hG := field_located BF HV s q n T g hg
  rw [he] at hF
  obtain ⟨ht,hi⟩ := located_unique BF HV s _ _ _ _ _ _ hF hG
  cases f <;> cases g <;> simp only [tag] at ht <;> try contradiction
  all_goals try first | exact congrArg Field.state hi | exact congrArg Field.input hi | exact congrArg Field.outLen hi | exact congrArg Field.outBit hi
  · rename_i j x j' x'
    have h := rect_unique_general BF HV s j j' x x' (suc M T)
      ((BF.B11 _ _).mp hf.2) ((BF.B11 _ _).mp hg.2) hi
    obtain ⟨rfl,rfl⟩ := h
    rfl
  · rename_i j x b j' x' b'
    have hb : strict M b (nv M 2) := by
      have h := hf.2.2; rw [← nv_one BF HV s] at h; exact (BF.B11 _ _).mp h
    have hb' : strict M b' (nv M 2) := by
      have h := hg.2.2; rw [← nv_one BF HV s] at h; exact (BF.B11 _ _).mp h
    change M.add (M.mul (nv M 2) (M.add (M.mul j (suc M T)) x)) b =
      M.add (M.mul (nv M 2) (M.add (M.mul j' (suc M T)) x')) b' at hi
    rw [mul_comm BF HV s (nv M 2) _,mul_comm BF HV s (nv M 2) _] at hi
    obtain ⟨e1,rfl⟩ := rect_unique BF HV s _ _ _ _ 2 hb hb' hi
    obtain ⟨rfl,rfl⟩ := rect_unique_general BF HV s j j' x x' (suc M T)
      ((BF.B11 _ _).mp hf.2.1) ((BF.B11 _ _).mp hg.2.1) e1
    rfl

end ATGPaperIIINativePhysicalLayout
#print axioms ATGPaperIIINativePhysicalLayout.located_bound
#print axioms ATGPaperIIINativePhysicalLayout.located_unique
#print axioms ATGPaperIIINativePhysicalLayout.located_complete
#print axioms ATGPaperIIINativePhysicalLayout.segments_size
#print axioms ATGPaperIIINativePhysicalLayout.width_suc
#print axioms ATGPaperIIINativePhysicalLayout.head_inner_bound
#print axioms ATGPaperIIINativePhysicalLayout.cell_inner_bound
#print axioms ATGPaperIIINativePhysicalLayout.field_located
#print axioms ATGPaperIIINativePhysicalLayout.field_inside
#print axioms ATGPaperIIINativePhysicalLayout.field_injective
