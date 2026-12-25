import CanonicalStrings
import Mathlib.Data.Nat.Size

/-! Actual binary-length cut of the ordinary Nat ultrapower, rather than
the two-sorted unary numerical cut. Its elements are precisely the binary
integers whose canonical representation lies in the existing string cut. -/
namespace ATG.BinaryPVCut
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
noncomputable section
set_option maxHeartbeats 800000

def rep (x:M):Nat→Nat := Classical.choose (exists_seq x)
theorem rep_exact (x:M):ofSeq (rep x)=x:=Classical.choose_spec (exists_seq x)

def sizeM (x:M):M:=ofSeq (fun i=>(rep x i).size)
theorem sizeM_seq (f:Nat→Nat):sizeM (ofSeq f)=ofSeq (fun i=>(f i).size):=by
  apply (seq_eq _ _).mpr
  exact ((seq_eq _ _).mp (rep_exact (ofSeq f))).mono (fun i hi=>congrArg Nat.size hi)

def BNum := {x:M // Poly (sizeM x)}
def Retained (f:Nat→Nat):Prop:=Poly (ofSeq (fun i=>(f i).size))

theorem retained_iff (f:Nat→Nat):Retained f↔Poly (sizeM (ofSeq f)):=by rw [sizeM_seq];rfl

def ofRetained (f:Nat→Nat)(hf:Retained f):BNum:=⟨ofSeq f,(retained_iff f).mp hf⟩
theorem retained_rep (x:BNum):Retained (rep x.val):=by
  apply (retained_iff _).mpr
  rw [rep_exact]
  exact x.property

theorem retained_const (n:Nat):Retained (fun _=>n):=std_poly n.size

theorem retained_size_le {f:Nat→Nat} {b:Nat→Nat}
    (hb:Poly (ofSeq b))(h:∀ᶠ i in (U:Filter Nat),(f i).size≤b i):Retained f:=
  poly_initial hb ((leM_seq _ _).mpr h)

theorem retained_down {f g:Nat→Nat} (hg:Retained g)
    (h:∀ᶠ i in (U:Filter Nat),f i≤g i):Retained f:=
  retained_size_le hg (h.mono (fun _ h=>Nat.size_le_size h))

theorem size_succ_bound (n:Nat):(n+1).size≤n.size+1:=by
  apply Nat.size_le.mpr
  have h:=Nat.lt_size_self n
  rw [pow_succ]
  have hp:0<2^n.size:=Nat.two_pow_pos _
  omega

theorem size_add_bound (x y:Nat):(x+y).size≤x.size+y.size+1:=by
  apply Nat.size_le.mpr
  have hx:=Nat.lt_size_self x
  have hy:=Nat.lt_size_self y
  have hax:2^x.size≤2^(x.size+y.size):=Nat.pow_le_pow_right (by decide) (by omega)
  have hay:2^y.size≤2^(x.size+y.size):=Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ]
  omega

theorem size_mul_bound (x y:Nat):(x*y).size≤x.size+y.size:=by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self x) (Nat.le_of_lt (Nat.lt_size_self y))
    (Nat.two_pow_pos _)

theorem retained_succ {f:Nat→Nat}(hf:Retained f):Retained (fun i=>f i+1):=by
  apply retained_size_le (b:=fun i=>(f i).size+1)
  · rw [←addM_seq]
    exact poly_add hf (std_poly 1)
  · exact Filter.Eventually.of_forall fun i=>size_succ_bound (f i)

theorem retained_add {f g:Nat→Nat}(hf:Retained f)(hg:Retained g):Retained (fun i=>f i+g i):=by
  apply retained_size_le (b:=fun i=>(f i).size+(g i).size+1)
  · rw [←addM_seq,←addM_seq];exact poly_add (poly_add hf hg) (std_poly 1)
  · exact Filter.Eventually.of_forall fun i=>size_add_bound (f i) (g i)

theorem retained_mul {f g:Nat→Nat}(hf:Retained f)(hg:Retained g):Retained (fun i=>f i*g i):=by
  apply retained_size_le (b:=fun i=>(f i).size+(g i).size)
  · rw [←addM_seq];exact poly_add hf hg
  · exact Filter.Eventually.of_forall fun i=>size_mul_bound (f i) (g i)

theorem size_self_le (n:Nat):n.size≤n:=by
  apply Nat.size_le.mpr
  exact Nat.lt_two_pow_self

theorem retained_len {f:Nat→Nat}(hf:Retained f):Retained (fun i=>(f i).size):=
  retained_down hf (Filter.Eventually.of_forall fun i=>size_self_le (f i))

def msp (x k:Nat):Nat:=x / 2^k
def smash (x y:Nat):Nat:=2^(x.size*y.size)
theorem retained_msp {f g:Nat→Nat}(hf:Retained f):Retained (fun i=>msp (f i) (g i)):=
  retained_down hf (Filter.Eventually.of_forall fun i=>Nat.div_le_self _ _)
theorem retained_smash {f g:Nat→Nat}(hf:Retained f)(hg:Retained g):Retained (fun i=>smash (f i) (g i)):=by
  apply retained_size_le (b:=fun i=>(f i).size*(g i).size+1)
  · rw [←addM_seq,←mulM_seq];exact poly_add (poly_mul hf hg) (std_poly 1)
  · exact Filter.Eventually.of_forall fun i=>by simp [smash,Nat.size_pow]

/-- Exact pointwise lift for arbitrary finite-arity functions, independent
of selected representatives. -/
def lift {n:Nat}(f:(Fin n→Nat)→Nat)(x:Fin n→M):M:=
  ofSeq (fun i=>f (fun j=>rep (x j) i))

theorem lift_seq {n:Nat}(f:(Fin n→Nat)→Nat)(x:Fin n→Nat→Nat):
    lift f (fun j=>ofSeq (x j))=ofSeq (fun i=>f (fun j=>x j i)):=by
  have h:∀ j:Fin n,∀ᶠ i in (U:Filter Nat),rep (ofSeq (x j)) i=x j i:=
    fun j=>(seq_eq _ _).mp (rep_exact (ofSeq (x j)))
  have ha:∀ᶠ i in (U:Filter Nat),∀ j:Fin n,rep (ofSeq (x j)) i=x j i:=
    Filter.eventually_all.mpr h
  apply (seq_eq _ _).mpr
  exact ha.mono (fun i hi=>congrArg f (funext hi))

def Good {n:Nat}(f:(Fin n→Nat)→Nat):Prop:=
  ∀ x:Fin n→Nat→Nat,(∀ j,Retained (x j))→Retained (fun i=>f (fun j=>x j i))

def applyGood {n:Nat}(f:(Fin n→Nat)→Nat)(hf:Good f)(x:Fin n→BNum):BNum:=
  ofRetained (fun i=>f (fun j=>rep (x j).val i)) (hf _ (fun j=>retained_rep (x j)))

theorem applyGood_seq {n:Nat}(f:(Fin n→Nat)→Nat)(hf:Good f)
    (x:Fin n→Nat→Nat)(hx:∀ j,Retained (x j)):
    (applyGood f hf (fun j=>ofRetained (x j) (hx j))).val=ofSeq (fun i=>f (fun j=>x j i)):=
  lift_seq f x

theorem good_var {n:Nat}(j:Fin n):Good (fun x=>x j):=fun x hx=>hx j

theorem good_comp {m n:Nat}(f:(Fin n→Nat)→Nat)(g:Fin n→(Fin m→Nat)→Nat)
    (hf:Good f)(hg:∀ j,Good (g j)):Good (fun x=>f (fun j=>g j x)):=by
  intro x hx
  exact hf (fun j i=>g j (fun k=>x k i)) (fun j=>hg j x hx)

theorem good_bounded {n:Nat}(f b:(Fin n→Nat)→Nat)(hb:Good b)
    (h:∀ x,f x≤b x):Good f:=by
  intro x hx
  exact retained_down (hb x hx) (Filter.Eventually.of_forall fun i=>h (fun j=>x j i))

/-- Actual standard binary-string inverse. -/
def decodeBits : List Bool→Nat
  | []=>0
  | b::r=>2*decodeBits r+b.toNat

theorem decode_bits (n:Nat):decodeBits n.bits=n:=by
  induction n using Nat.binaryRec' with
  | zero=>simp [decodeBits]
  | bit b n hn ih=>
    rw [Nat.bits_append_bit _ _ hn,decodeBits,ih,Nat.bit_val]

theorem bits_canon (n:Nat):Canon n.bits:=by
  induction n using Nat.binaryRec' with
  | zero=>simp [Canon]
  | bit b n hn ih=>
    rw [Nat.bits_append_bit _ _ hn]
    cases h:n.bits with
    | nil=>
      have h0:n=0:=by have he:=decode_bits n;rw [h] at he;simpa [decodeBits] using he.symm
      simp [Canon,hn h0]
    | cons a l=>simp [Canon,h] at ih ⊢;exact ih

theorem decode_canon_bits (l:List Bool)(h:Canon l):(decodeBits l).bits=l:=by
  induction l with
  | nil=>simp [decodeBits]
  | cons b l ih=>
    cases l with
    | nil=>
      have hb:b=true:=by simpa [Canon] using h
      subst b
      simp [decodeBits,Nat.one_bits]
    | cons a r=>
      have hc:Canon (a::r):=by simp [Canon] at h ⊢;exact h
      have he:=ih hc
      have hn:decodeBits (a::r)≠0:=by intro hz;rw [hz,Nat.zero_bits] at he;contradiction
      rw [decodeBits,←Nat.bit_val]
      rw [Nat.bits_append_bit _ _ (by intro hh;exact (hn hh).elim),he]

def bitsM (x:M):S:=ofStrings (fun i=>(rep x i).bits)

theorem bitsM_seq (f:Nat→Nat):bitsM (ofSeq f)=ofStrings (fun i=>(f i).bits):=by
  apply (str_seq_eq _ _).mpr
  exact ((seq_eq _ _).mp (rep_exact (ofSeq f))).mono (fun i hi=>congrArg Nat.bits hi)

theorem bitsM_len (x:M):Len (bitsM x)=sizeM x:=by
  unfold bitsM sizeM
  change ofSeq (fun i=>(rep x i).bits.length)=_
  congr 1
  funext i;exact Nat.size_eq_bits_len _

theorem bitsM_canon (x:M):CanonS (bitsM x):=
  (canonS_rep _).mpr (Filter.Eventually.of_forall fun i=>bits_canon _)

def toStr (x:BNum):CStr:=
  ⟨bitsM x.val,bitsM_canon _,by rw [bitsM_len];exact x.property⟩

theorem toStr_injective:Function.Injective toStr:=by
  intro x y h
  apply Subtype.ext
  have he:bitsM x.val=bitsM y.val:=congrArg Subtype.val h
  have hh:∀ᶠ i in (U:Filter Nat),(rep x.val i).bits=(rep y.val i).bits:=(str_seq_eq _ _).mp he
  have hk:(ofSeq (rep x.val))=ofSeq (rep y.val):=(seq_eq _ _).mpr (hh.mono fun i hi=>by
    have he:=congrArg decodeBits hi
    rwa [decode_bits,decode_bits] at he)
  rwa [rep_exact,rep_exact] at hk

theorem toStr_surjective:Function.Surjective toStr:=by
  intro s
  obtain ⟨f,hf⟩:=Quotient.exists_rep s.val
  change ofStrings f=s.val at hf
  have hc:∀ᶠ i in (U:Filter Nat),Canon (f i):=(canonS_rep _).mp (by rw [hf];exact s.property.1)
  let g:=fun i=>decodeBits (f i)
  have hp:Retained g:=by
    have hh:Poly (Len (ofStrings f)):=by rw [hf];exact s.property.2
    apply retained_size_le hh
    exact hc.mono fun i hi=>by
      rw [←Nat.size_eq_bits_len,decode_canon_bits _ hi]
  refine ⟨ofRetained g hp,Subtype.ext ?_⟩
  change bitsM (ofSeq g)=s.val
  rw [bitsM_seq,←hf]
  exact (str_seq_eq _ _).mpr (hc.mono fun i hi=>decode_canon_bits _ hi)

#print axioms retained_smash
#print axioms lift_seq
#print axioms good_comp
#print axioms good_bounded
#print axioms decode_bits
#print axioms decode_canon_bits
#print axioms toStr_injective
#print axioms toStr_surjective
end
end ATG.BinaryPVCut
