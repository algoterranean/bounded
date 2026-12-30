import Meta2609
import RowUnique2609
namespace ATG.PAResearch.R2609
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585 ATG.PAResearch.R2601
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def sameKey (G:ArenaTables A)(i j:A.α):Prop :=
  opAt A P G i=opAt A P G j∧leftAt A P G i=leftAt A P G j∧
    rightAt A P G i=rightAt A P G j∧varAt A P G i=varAt A P G j

def NoDuplicate (G:ArenaTables A)(K:A.α):Prop :=
  ∀i,ltP A i K→∀j,ltP A j i→¬sameKey A P G i j

def sameBetaD (a c i j:PATerm):DFormula :=
  .ex (dand (dbeta (liftT a) (liftT c) (liftT i) (.var 0))
             (dbeta (liftT a) (liftT c) (liftT j) (.var 0)))

theorem sameBetaD_eval (ρ:A.Env)(a c i j:PATerm):
    feval E ρ (sameBetaD a c i j)↔
      beta E (teval E ρ a) (teval E ρ c) (teval E ρ i)=
      beta E (teval E ρ a) (teval E ρ c) (teval E ρ j):=by
  unfold sameBetaD
  change (∃v,feval E (push v ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.liftT_eval]
  exact ⟨fun ⟨v,h,h'⟩=>h.symm.trans h',fun h=>⟨_,rfl,h⟩⟩

-- Free K, G-table pairs, bound i,j. Four normalized key components
-- are exactly the original key tuple once inactive slots are zero.
def keyD : DFormula :=
  dand (sameBetaD (.var 3) (.var 4) (.var 1) (.var 0))
    (dand (sameBetaD (.var 5) (.var 6) (.var 1) (.var 0))
      (dand (sameBetaD (.var 7) (.var 8) (.var 1) (.var 0))
            (sameBetaD (.var 9) (.var 10) (.var 1) (.var 0))))

def hashD : DFormula :=
  dallBelow (.var 0) (dallBelow (.var 0) (.neg keyD))

theorem hashD_eval (G:ArenaTables A)(K:A.α):
    feval E (push K (tableEnv A G)) hashD↔NoDuplicate A P G K:=by
  unfold hashD NoDuplicate
  rw [Arithmetic.dallBelow_eval E H]
  have he(i:A.α):feval E (push i (push K (tableEnv A G))) (dallBelow (.var 0) (.neg keyD))↔
      ∀j,ltP A j i→¬sameKey A P G i j:=by
    rw [Arithmetic.dallBelow_eval E H]
    have hh(j:A.α):feval E (push j (push i (push K (tableEnv A G)))) (.neg keyD)↔¬sameKey A P G i j:=by
      change ¬feval E _ keyD↔_
      unfold keyD sameKey
      simp only [Arithmetic.dand_eval,sameBetaD_eval A P]
      rfl
    simp only [hh]
    rfl
  simp only [he]
  rfl

def SizeCap (K cap a c:A.α):Prop :=
  ∀i,ltP A i K→leP A (beta E a c (A.succ i)) cap

def sizeCapD : DFormula :=
  dallBelow (.var 0)
    (.ex (dand (dbeta (.var 4) (.var 5) (.succ (.var 1)) (.var 0))
               (dle (.var 0) (.var 3))))

def sizeCapEnv (K cap a c:A.α):A.Env
  | 0=>K | 1=>cap | 2=>a | _=>c

theorem sizeCapD_eval (K cap a c:A.α):
    feval E (sizeCapEnv A K cap a c) sizeCapD↔SizeCap A P K cap a c:=by
  unfold sizeCapD SizeCap
  rw [Arithmetic.dallBelow_eval E H]
  constructor
  · intro h i hi
    obtain ⟨z,hz⟩:=h i hi
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H] at hz
    exact hz.1 ▸ hz.2
  · intro h i hi
    refine ⟨beta E a c (A.succ i),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H]
    exact ⟨rfl,h i hi⟩

-- Original hash key uses opcode and two raw argument positions. For parsed
-- nodes normalize to (op,l,r,v), with unused fields zero. This predicate
-- describes that normalization, not an arbitrary new key.
def RawKeyNorm (op x y l r v:A.α):Prop :=
  ((op=numA A 0∨op=numA A 1)∧x=A.zero∧y=A.zero∧l=A.zero∧r=A.zero∧v=A.zero)∨
  (op=numA A 2∧x=v∧y=A.zero∧l=A.zero∧r=A.zero)∨
  (op=numA A 3∧l=A.succ x∧y=A.zero∧r=A.zero∧v=A.zero)∨
  ((op=numA A 4∨op=numA A 5∨op=numA A 6∨op=numA A 7)∧l=A.succ x∧r=A.succ y∧v=A.zero)

theorem row_has_raw_key (w b i u r op l rr v:A.α)
    (h:ArenaRow A P w b i u r op l rr v):
    ∃x y,RawKeyNorm A op x y l rr v:=by
  obtain ⟨p,hp,hr⟩:=h
  rcases hr with ⟨ho,hl,hr,hv,he⟩|⟨ho,hv,hn,hl,hr⟩|⟨ho,j,hj,hlt,hl,hr,hv⟩|⟨ho,q,j,k,hj,hk,hjl,hkl,hl,hr,hv⟩
  · exact ⟨A.zero,A.zero,Or.inl ⟨ho,rfl,rfl,hl,hr,hv⟩⟩
  · exact ⟨v,A.zero,Or.inr (Or.inl ⟨ho,rfl,rfl,hl,hr⟩)⟩
  · exact ⟨j,A.zero,Or.inr (Or.inr (Or.inl ⟨ho,hl,rfl,hr,hv⟩))⟩
  · exact ⟨j,k,Or.inr (Or.inr (Or.inr ⟨ho,hl,hr,hv⟩))⟩

-- For identical opcode, normalized equality is equivalent to original raw
-- pair equality. One can check hash uniqueness on normalized four-tuples.
include P in
theorem raw_key_equality (op x y l r v x' y' l' r' v':A.α)
    (h:RawKeyNorm A op x y l r v)(h':RawKeyNorm A op x' y' l' r' v'):
    (l=l'∧r=r'∧v=v')↔(x=x'∧y=y'):=by
  rcases h with ⟨ho,hx,hy,hl,hr,hv⟩|⟨ho,hx,hy,hl,hr⟩|⟨ho,hl,hy,hr,hv⟩|⟨ho,hl,hr,hv⟩ <;>
    rcases h' with ⟨ho',hx',hy',hl',hr',hv'⟩|⟨ho',hx',hy',hl',hr'⟩|⟨ho',hl',hy',hr',hv'⟩|⟨ho',hl',hr',hv'⟩
  all_goals try
    first
    | rcases ho with h|h <;> rcases ho' with h'|h'|h'|h' <;>
      have hh:=(num_tag_eq A P _ _).mp (h.symm.trans h') <;> omega
    | rcases ho with h|h|h|h <;> rcases ho' with h'|h' <;>
      have hh:=(num_tag_eq A P _ _).mp (h.symm.trans h') <;> omega
    | rcases ho with h|h|h|h <;> have hh:=(num_tag_eq A P _ _).mp (h.symm.trans ho') <;> omega
    | rcases ho' with h|h|h|h <;> have hh:=(num_tag_eq A P _ _).mp (ho.symm.trans h) <;> omega
    | rcases ho with h|h <;> have hh:=(num_tag_eq A P _ _).mp (h.symm.trans ho') <;> omega
    | rcases ho' with h|h <;> have hh:=(num_tag_eq A P _ _).mp (ho.symm.trans h) <;> omega
    | have hh:=(num_tag_eq A P _ _).mp (ho.symm.trans ho'); omega
  all_goals try simp [hx,hy,hl,hr,hv,hx',hy',hl',hr',hv']
  all_goals try simp [hx,hy,hl,hr,hx',hy',hl',hr']
  all_goals try
    rw [hl,hl',hy,hy',hr,hr',hv,hv']
    simp
    exact ⟨(C0).inj _ _,congrArg A.succ⟩
  all_goals try
    rw [hl,hl',hr,hr',hv,hv']
    simp
    exact ⟨fun h=>⟨(C0).inj _ _ h.1,(C0).inj _ _ h.2⟩,
      fun h=>⟨congrArg A.succ h.1,congrArg A.succ h.2⟩⟩

#print axioms hashD_eval
#print axioms sizeCapD_eval
#print axioms raw_key_equality
end ATG.PAResearch.R2609
