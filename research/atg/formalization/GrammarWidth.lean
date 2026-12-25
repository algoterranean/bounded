import GrammarField

/-! Literal bounded certificate for the exact MSB field width
w = floor(log2 q)+1. All power values used in the certificate fit 2q. -/
namespace ATG.GrammarWidth
open ATG.TwoSorted ATG.GrammarRecords ATG.GrammarField
open ATG.NonstandardStrings ATG.CanonicalStrings

def WidthLocal (q w z : Nat) (C : List Bool) : Prop :=
  0<q ∧ 0<w ∧ q<z ∧ z≤2*q ∧
  rawBit (addr (2*q) 0 1) C ∧ rawBit (addr (2*q) w z) C ∧
  (∀ t≤w, ∃ x≤2*q, ∀ j≤2*q, rawBit (addr (2*q) t j) C ↔ j=x) ∧
  (∀ t<w, ∀ x≤2*q, ∀ y≤2*q,
    rawBit (addr (2*q) t x) C → rawBit (addr (2*q) (t+1) y) C → y=2*x)

/-- Free number slots q=0,w=1,z=2, string slot C=0. -/
def widthMatrix : Formula :=
  .and (V0.lt .zero (.var 0))
    (.and (V0.lt .zero (.var 1))
      (.and (V0.lt (.var 0) (.var 2))
        (.and (.le (.var 2) (.add (.var 0) (.var 0)))
          (.and (.bit (row (.add (.var 0) (.var 0)) .zero .one) 0)
            (.and (.bit (row (.add (.var 0) (.var 0)) (.var 1) (.var 2)) 0)
              (.and
                (.allLE (.var 1) (.someLE (.add (.var 1) (.var 1))
                  (.allLE (.add (.var 2) (.var 2))
                    (V0.iffB (.bit (row (.add (.var 3) (.var 3)) (.var 2) (.var 0)) 0)
                      (.eq (.var 0) (.var 1))))))
                (.allLE (.var 1) (.implies (V0.lt (.var 0) (.var 2))
                  (.allLE (.add (.var 1) (.var 1)) (.allLE (.add (.var 2) (.var 2))
                    (.implies (.and
                      (.bit (row (.add (.var 3) (.var 3)) (.var 2) (.var 1)) 0)
                      (.bit (row (.add (.var 3) (.var 3)) (.add (.var 2) .one) (.var 0)) 0))
                      (.eq (.var 0) (.add (.var 1) (.var 1))))))))))))))

def numEnv (q w z : Nat) : NEnv stdModel :=
  fun j=> if j=0 then q else if j=1 then w else z

theorem widthMatrix_standard (q w z : Nat) (C : List Bool) :
    Eval stdModel (numEnv q w z) (fun _=>C) widthMatrix ↔ WidthLocal q w z C := by
  simp only [widthMatrix,V0.lt,V0.iffB,Eval,row,evalTerm,stdModel,push,numEnv,if_pos,Nat.one_ne_zero,if_false]
  unfold WidthLocal addr
  constructor
  · rintro ⟨hq,hw,hz,hcap,h0,he,hr,hs⟩
    refine ⟨Nat.lt_iff_le_and_ne.mpr hq,Nat.lt_iff_le_and_ne.mpr hw,
      Nat.lt_iff_le_and_ne.mpr hz,?_,?_,?_,?_,?_⟩
    · change z≤q+q at hcap; omega
    · simpa [show 2*q=q+q by omega] using h0
    · simpa [show 2*q=q+q by omega] using he
    · intro t ht
      obtain ⟨x,hx,h⟩ := hr t ht
      have hx' : x≤2*q := by change x≤q+q at hx; omega
      refine ⟨x,hx',fun j hj=>?_⟩
      have h' := h j (by change j≤q+q; omega)
      simpa [show 2*q=q+q by omega] using (show (_ ↔ _) from ⟨h'.1,h'.2⟩)
    · intro t ht x hx y hy ha hb
      have h := hs t (Nat.le_of_lt ht) (Nat.lt_iff_le_and_ne.mp ht) x
        (by change x≤q+q; omega) y (by change y≤q+q; omega)
        ⟨by simpa [show 2*q=q+q by omega] using ha,
          by simpa [show 2*q=q+q by omega] using hb⟩
      change y=x+x at h
      omega
  · rintro ⟨hq,hw,hz,hcap,h0,he,hr,hs⟩
    refine ⟨Nat.lt_iff_le_and_ne.mp hq,Nat.lt_iff_le_and_ne.mp hw,
      Nat.lt_iff_le_and_ne.mp hz,?_,?_,?_,?_,?_⟩
    · change z≤q+q; omega
    · simpa [show 2*q=q+q by omega] using h0
    · simpa [show 2*q=q+q by omega] using he
    · intro t ht
      obtain ⟨x,hx,h⟩ := hr t ht
      refine ⟨x,by change x≤q+q; omega,fun j hj=>?_⟩
      have hh := h j (by change j≤q+q at hj; omega)
      rw [show 2*q=q+q by omega] at hh
      exact ⟨hh.mp,hh.mpr⟩
    · intro t ht ht' x hx y hy h
      have hh := hs t (Nat.lt_iff_le_and_ne.mpr ht') x
        (by change x≤q+q at hx; omega) y (by change y≤q+q at hy; omega)
        (by simpa [show 2*q=q+q by omega] using h.1)
        (by simpa [show 2*q=q+q by omega] using h.2)
      change y=x+x
      omega

theorem WidthLocal.correct {q w z : Nat} {C : List Bool} (h : WidthLocal q w z C) :
    0<q ∧ w=width q ∧ z=2^w := by
  obtain ⟨hq,hw,hz,hcap,h0,he,hr,hs⟩ := h
  have hp : ∀ t≤w,2^t≤2*q ∧ rawBit (addr (2*q) t (2^t)) C := by
    intro t
    induction t with
    | zero => intro ht; exact ⟨by simp; omega,h0⟩
    | succ t ih =>
      intro ht
      obtain ⟨hx,hxb⟩ := ih (by omega)
      obtain ⟨y,hy,hrow⟩ := hr (t+1) ht
      have hyb := (hrow y hy).mpr rfl
      have heq := hs t (by omega) _ hx _ hy hxb hyb
      have heq' : y=2^(t+1) := by rw [Nat.pow_succ]; omega
      rw [← heq']
      exact ⟨hy,hyb⟩
  obtain ⟨hf,hfb⟩ := hp w (Nat.le_refl _)
  obtain ⟨y,hy,hh⟩ := hr w (Nat.le_refl _)
  have heq := ((hh z hcap).mp he).trans ((hh _ hf).mp hfb).symm
  refine ⟨hq,?_,heq⟩
  have hh' : 2^(w-1)≤q ∧ q<2^((w-1)+1) := by
    have hwe : w-1+1=w := by omega
    rw [heq] at hz
    have he2 : z=2^(w-1)*2 := by
      calc z=2^w := heq
        _=2^(w-1+1) := congrArg (fun a : Nat=>2^a) hwe.symm
        _=2^(w-1)*2 := Nat.pow_succ _ _
    constructor
    · omega
    · rw [hwe]; exact hz
  have hlog := (Nat.log2_eq_iff (by omega : q≠0)).mpr hh'
  unfold width
  omega

noncomputable def widthTable (q w : Nat) : List Bool := by
  classical
  exact trim (List.ofFn fun j : Fin ((w+1)*(2*q+1)) =>
    if ∃ t≤w,j.val=addr (2*q) t (2^t) then true else false)

theorem widthTable_length (q w : Nat) :
    (widthTable q w).length≤(w+1)*(2*q+1) := by
  unfold widthTable
  exact (trim_length _).trans (le_of_eq List.length_ofFn)

theorem widthTable_bit (q w t x : Nat) (hw : 2^w≤2*q) (ht : t≤w) (hx : x≤2*q) :
    rawBit (addr (2*q) t x) (widthTable q w) ↔ x=2^t := by
  classical
  have hb : addr (2*q) t x<(w+1)*(2*q+1) := by
    have he := Nat.mul_le_mul_right (2*q+1) ht
    change t*(2*q+1)+x<(w+1)*(2*q+1)
    calc t*(2*q+1)+x < t*(2*q+1)+(2*q+1) := Nat.add_lt_add_left (by omega) _
      _ ≤ w*(2*q+1)+(2*q+1) := Nat.add_le_add_right he _
      _ = (w+1)*(2*q+1) := (Nat.succ_mul _ _).symm
  unfold widthTable
  rw [trim_bit]
  unfold rawBit
  rw [List.getElem?_ofFn]
  simp only [hb,dif_pos,Option.getD_some]
  simp
  constructor
  · rintro ⟨u,hu,he⟩
    have hp := (Nat.pow_le_pow_right (by decide : 0<2) hu).trans hw
    obtain ⟨rfl,he'⟩ := addr_injective hx hp he
    exact he'
  · intro he
    exact ⟨t,ht,by rw [he]⟩

theorem widthTable_valid (q : Nat) (hq : 0<q) :
    WidthLocal q (width q) (2^(width q)) (widthTable q (width q)) := by
  have hw : 0<width q := by unfold width; omega
  have hh := (Nat.log2_eq_iff (by omega : q≠0)).mp rfl
  have hz : q<2^(width q) := hh.2
  have hcap : 2^(width q)≤2*q := by unfold width; rw [Nat.pow_succ]; omega
  have hp (t : Nat) (ht : t≤width q) := (Nat.pow_le_pow_right (by decide : 0<2) ht).trans hcap
  have hf (t x : Nat) (ht : t≤width q) (hx : x≤2*q) :=
    widthTable_bit q (width q) t x hcap ht hx
  refine ⟨hq,hw,hz,hcap,?_ ,?_ ,?_ ,?_⟩
  · exact (hf 0 1 (by omega) (by omega)).mpr rfl
  · exact (hf _ _ (Nat.le_refl _) hcap).mpr rfl
  · intro t ht
    exact ⟨2^t,hp t ht,fun j hj=>hf t j ht hj⟩
  · intro t ht x hx y hy hx' hy'
    have h1 := (hf t x (by omega) hx).mp hx'
    have h2 := (hf (t+1) y (by omega) hy).mp hy'
    rw [h1,h2,Nat.pow_succ]
    omega

theorem widthMatrix_exists_iff (q w z : Nat) :
    (∃ C : List Bool,Canon C ∧ C.length≤(w+1)*(2*q+1) ∧
      Eval stdModel (numEnv q w z) (fun _=>C) widthMatrix) ↔
      0<q ∧ w=width q ∧ z=2^w := by
  constructor
  · rintro ⟨C,_,_,h⟩
    exact ((widthMatrix_standard _ _ _ _).mp h).correct
  · rintro ⟨hq,rfl,rfl⟩
    exact ⟨widthTable q (width q),trim_canon _,widthTable_length _ _,
      (widthMatrix_standard _ _ _ _).mpr (widthTable_valid _ hq)⟩

#print axioms widthMatrix_standard
#print axioms WidthLocal.correct
#print axioms widthTable_length
#print axioms widthTable_bit
#print axioms widthTable_valid
#print axioms widthMatrix_exists_iff
end ATG.GrammarWidth
