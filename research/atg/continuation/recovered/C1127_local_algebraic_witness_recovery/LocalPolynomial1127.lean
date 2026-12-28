import Lean
namespace LocalPolynomial1127

-- A recursively indexed Boolean vector and the reduced multilinear ANF.
-- node a b means a(x_tail) + x_head*b(x_tail) over F_2.
inductive Vec : Nat→Type where
 | nil : Vec 0
 | cons : Bool→Vec n→Vec (n+1)
 deriving DecidableEq, Repr

inductive Poly : Nat→Type where
 | leaf : Bool→Poly 0
 | node : Poly n→Poly n→Poly (n+1)
 deriving DecidableEq, Repr

def eval : {n : Nat}→Poly n→Vec n→Bool
 | _,.leaf a,.nil => a
 | _,.node p0 p1,.cons x xs => eval p0 xs != (x && eval p1 xs)

def plus : {n : Nat}→Poly n→Poly n→Poly n
 | _,.leaf a,.leaf b => .leaf (a != b)
 | _,.node a b,.node c d => .node (plus a c) (plus b d)

def Zero {n} (p : Poly n) : Prop := ∀ x : Vec n,eval p x=false

def Low : {n : Nat}→Poly n→Nat→Prop
 | _,.leaf _,_ => True
 | _,.node a b,d => Low a d ∧
     (if d=0 then Zero b else Low b (d-1))

def distance : {n : Nat}→Vec n→Vec n→Nat
 | _,.nil,.nil=>0
 | _,.cons a as,.cons b bs => (if a=b then 0 else 1)+distance as bs

def weight : {n : Nat}→Vec n→Nat
 | _,.nil=>0
 | _,.cons a as=> (if a then 1 else 0)+weight as

def zeros : (n : Nat)→Vec n
 | 0=>.nil
 | n+1=>.cons false (zeros n)

theorem distance_zeros {n} (x : Vec n) : distance x (zeros n)=weight x := by
  induction x with
  | nil=>rfl
  | cons b x ih=> cases b <;> simp [distance,zeros,weight,ih]

theorem distance_symm {n} (x y : Vec n) : distance x y=distance y x := by
  induction x with
  | nil=>cases y; rfl
  | cons a xs ih=>
    cases y with
    | cons b ys=>cases a <;> cases b <;> simp [distance,ih]

theorem distance_triangle {n} (x y z : Vec n) :
 distance x z≤distance x y+distance y z := by
  induction x with
  | nil=>cases y;cases z;decide
  | cons a xs ih=>
    cases y with
    | cons b ys=>
      cases z with
      | cons c zs=>
        have hh:=ih ys zs
        cases a <;> cases b <;> cases c <;> simp [distance] at * <;> omega

theorem eval_plus {n} (p q : Poly n) (x : Vec n) :
 eval (plus p q) x=(eval p x != eval q x) := by
  induction p with
  | leaf a=>cases q with | leaf b=>cases x; rfl
  | node a b iha ihb=>
    cases q with
    | node c d=>
      cases x with
      | cons t xs=>
        simp only [plus,eval,iha,ihb]
        cases t <;> cases eval a xs <;> cases eval b xs <;>
          cases eval c xs <;> cases eval d xs <;> decide

theorem zero_parts {n} (a b : Poly n) (h : Zero (.node a b)) : Zero a ∧ Zero b := by
  constructor
  · intro x
    have hh:=h (.cons false x)
    simpa [eval] using hh
  · intro x
    have h0 : eval a x=false := by simpa [eval] using h (.cons false x)
    have h1:=h (.cons true x)
    simpa [eval,h0] using h1

theorem zero_low {n} (p : Poly n) (d : Nat) (h : Zero p) : Low p d := by
  induction p generalizing d with
  | leaf=>trivial
  | node a b iha ihb=>
    have hh:=zero_parts _ _ h
    simp only [Low]
    refine ⟨iha _ hh.1,?_⟩
    split
    · exact hh.2
    · exact ihb _ hh.2

theorem low_mono {n} (p : Poly n) {d e : Nat} (hde : d≤e) (h : Low p d) :
 Low p e := by
  induction p generalizing d e with
  | leaf=>trivial
  | node a b iha ihb=>
    simp only [Low] at h ⊢
    refine ⟨iha hde h.1,?_⟩
    by_cases he : e=0
    · have hd : d=0:=by omega
      simpa [he,hd] using h.2
    · rw [if_neg he]
      by_cases hd : d=0
      · have hz : Zero b:=by simpa [hd] using h.2
        exact zero_low _ _ hz
      · exact ihb (d:=d-1) (e:=e-1) (by omega) (by simpa [hd] using h.2)

theorem zero_plus {n} (p q : Poly n) (hp : Zero p) (hq : Zero q) : Zero (plus p q) := by
  intro x
  rw [eval_plus,hp x,hq x]
  rfl

theorem low_plus {n} (p q : Poly n) (d : Nat) (hp : Low p d) (hq : Low q d) :
 Low (plus p q) d := by
  induction p generalizing d with
  | leaf a=>cases q;trivial
  | node a b iha ihb=>
    cases q with
    | node c e=>
      simp only [plus,Low] at hp hq ⊢
      refine ⟨iha _ _ hp.1 hq.1,?_⟩
      by_cases hd : d=0
      · simpa [hd] using zero_plus b e (by simpa [hd] using hp.2) (by simpa [hd] using hq.2)
      · rw [if_neg hd]
        exact ihb _ _ (by simpa [hd] using hp.2) (by simpa [hd] using hq.2)

-- Main deterministic hitting theorem, with no representation coefficients
-- supplied to the algorithm. Every translated radius-d Hamming ball hits.
theorem translated_hit {n : Nat} (p : Poly n) (d : Nat) (c : Vec n)
 (hl : Low p d) (hn : ∃ x,eval p x=true) :
 ∃ x,eval p x=true ∧ distance x c≤d := by
  induction n generalizing d with
  | zero=>
    cases p with
    | leaf b=>
      cases c
      obtain ⟨x,hx⟩:=hn
      cases x
      exact ⟨.nil,hx,Nat.zero_le _⟩
  | succ n ih=>
    cases p with
    | node a b=>
      cases c with
      | cons t c=>
        simp only [Low] at hl
        by_cases hd : d=0
        · have hb : Zero b := by simpa [hd] using hl.2
          obtain ⟨x,hx⟩:=hn
          cases x with
          | cons h xs=>
            have ha : eval a xs=true:=by simpa [eval,hb xs] using hx
            obtain ⟨y,hy,hdy⟩:=ih a d c hl.1 ⟨xs,ha⟩
            refine ⟨.cons t y,?_ ,?_⟩
            · simp [eval,hb y,hy]
            · simpa [distance] using hdy
        · have hb : Low b (d-1):=by simpa [hd] using hl.2
          have hb' : Low b d:=low_mono _ (by omega) hb
          cases t
          · by_cases ha : ∃ x,eval a x=true
            · obtain ⟨y,hy,hdy⟩:=ih a d c hl.1 ha
              exact ⟨.cons false y,by simpa [eval],by simpa [distance] using hdy⟩
            · have ha0 : Zero a:=fun x=>Bool.eq_false_iff.mpr (fun ht=>ha ⟨x,ht⟩)
              obtain ⟨x,hx⟩:=hn
              cases x with
              | cons h xs=>
                have hbx : eval b xs=true:=by
                  cases h <;> simp [eval,ha0 xs] at hx ⊢
                  exact hx
                obtain ⟨y,hy,hdy⟩:=ih b (d-1) c hb ⟨xs,hbx⟩
                refine ⟨.cons true y,by simp [eval,ha0 y,hy],?_⟩
                simp [distance]
                omega
          · by_cases hs : ∃ x,eval (plus a b) x=true
            · obtain ⟨y,hy,hdy⟩:=ih (plus a b) d c (low_plus _ _ _ hl.1 hb') hs
              refine ⟨.cons true y,?_ ,by simpa [distance] using hdy⟩
              simpa [eval,eval_plus] using hy
            · have hz : Zero (plus a b):=fun x=>Bool.eq_false_iff.mpr (fun ht=>hs ⟨x,ht⟩)
              have heq : ∀ x,eval a x=eval b x:=by
                intro x
                have hh:=hz x
                rw [eval_plus] at hh
                simpa using hh
              obtain ⟨x,hx⟩:=hn
              cases x with
              | cons h xs=>
                have hbx : eval b xs=true:=by
                  cases h <;> simp [eval,heq xs] at hx ⊢
                  exact hx
                obtain ⟨y,hy,hdy⟩:=ih b (d-1) c hb ⟨xs,hbx⟩
                refine ⟨.cons false y,by simp [eval,heq y,hy],?_⟩
                simp [distance]
                omega

theorem low_weight_hit {n} (p : Poly n) (d : Nat) (hl : Low p d)
 (hn : ∃ x,eval p x=true) : ∃ x,eval p x=true ∧ weight x≤d := by
  obtain ⟨x,hx,hw⟩:=translated_hit p d (zeros n) hl hn
  exact ⟨x,hx,by simpa [distance_zeros] using hw⟩

theorem balls_disjoint {n} (a b x : Vec n) (d : Nat)
 (hab : 2*d<distance a b) (hax : distance x a≤d) (hbx : distance x b≤d) : False := by
  have h:=distance_triangle a x b
  rw [distance_symm a x] at h
  omega

-- Pigeonhole support without any external combinatorics library.
theorem nodup_subset_length {α : Type} [DecidableEq α] (xs ys : List α)
 (hn : xs.Nodup) (hsub : ∀ x∈xs,x∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih=>
    have hnod := List.nodup_cons.mp hn
    have hx : x∈ys := hsub x (by simp)
    have h' : ∀ z∈xs,z∈ys.erase x := by
      intro z hz
      have hne : z≠x := by
        intro he
        apply hnod.1
        simpa [he] using hz
      exact (List.mem_erase_of_ne hne).mpr (hsub _ (by simp [hz]))
    have hh := ih (ys.erase x) hnod.2 h'
    rw [List.length_erase_of_mem hx] at hh
    have hh' : 0<ys.length := List.length_pos_of_mem hx
    simp
    omega

theorem one_sided_robust_hit {n : Nat} (p : Poly n) (d : Nat) (g : Vec n→Bool)
 (cs bad : List (Vec n)) (hl : Low p d) (hn : ∃ x,eval p x=true)
 (hsep : cs.Pairwise (fun a b=>2*d<distance a b))
 (hcount : bad.length<cs.length)
 (herr : ∀ x,eval p x=true→g x=false→x∈bad) :
 ∃ c∈cs,∃ x,distance x c≤d ∧ g x=true := by
  classical
  let hit : Vec n→Vec n := fun c=>Classical.choose (translated_hit p d c hl hn)
  have hex : ∀ c, eval p (hit c)=true ∧ distance (hit c) c≤d := fun c=>Classical.choose_spec (translated_hit p d c hl hn)
  by_cases h : ∃ c∈cs,∃ x,distance x c≤d ∧ g x=true
  · exact h
  · exfalso
    have hb : ∀ c∈cs,hit c∈bad := by
      intro c hc
      apply herr _ (hex c).1
      apply Bool.eq_false_iff.mpr
      intro he
      apply h
      exact ⟨c,hc,hit c,(hex c).2,he⟩
    have hnod : (cs.map hit).Nodup := by
      apply List.nodup_iff_pairwise_ne.mpr
      apply List.Pairwise.map hit _ hsep
      intro a b hs he
      exact balls_disjoint a b (hit a) d hs (hex a).2 (he ▸ (hex b).2)
    have hsub : ∀ x∈cs.map hit,x∈bad := by
      intro x hx
      obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hx
      exact hb c hc
    have hlen := nodup_subset_length _ _ hnod hsub
    simp at hlen
    omega


theorem robust_translated_hit {n : Nat} (p : Poly n) (d : Nat) (g : Vec n→Bool)
 (cs bad : List (Vec n)) (hl : Low p d) (hn : ∃ x,eval p x=true)
 (hsep : cs.Pairwise (fun a b=>2*d<distance a b))
 (hcount : bad.length<cs.length)
 (herr : ∀ x,g x≠eval p x→x∈bad) :
 ∃ c∈cs,∃ x,distance x c≤d ∧ g x=true := by
  apply one_sided_robust_hit _ _ _ _ _ hl hn hsep hcount
  intro x hp hg
  apply herr
  simp [hp,hg]

-- List implementation of repetition-code centers.
def listDist : List Bool→List Bool→Nat
 | a::as,b::bs => (if a=b then 0 else 1)+listDist as bs
 | _,_ =>0

def repeated (r : Nat) (bs : List Bool) : List Bool :=
 bs.flatMap (fun b=>List.replicate r b)

theorem listDist_append (a b as bs : List Bool) (h : a.length=b.length) :
 listDist (a++as) (b++bs)=listDist a b+listDist as bs := by
  induction a generalizing b with
  | nil=>cases b <;> simp_all [listDist]
  | cons x xs ih=>
    cases b with
    | nil=>simp at h
    | cons y ys=>
      have hh : xs.length=ys.length:=by simpa using h
      simp only [List.cons_append,listDist,ih _ hh]
      omega

theorem replicate_distance (r : Nat) (a b : Bool) :
 listDist (List.replicate r a) (List.replicate r b) = if a=b then 0 else r := by
  induction r with
  | zero=>cases a <;> cases b <;> rfl
  | succ r ih=>cases a <;> cases b <;> simp [List.replicate_succ,listDist,ih] <;> omega

theorem repetition_distance (a b : List Bool) (r : Nat) :
 listDist (repeated r a) (repeated r b)=r*listDist a b := by
  induction a generalizing b with
  | nil=>cases b <;> simp [repeated,listDist]
  | cons x xs ih=>
    cases b with
    | nil=>simp [repeated,listDist]
    | cons y ys=>
      change listDist (List.replicate r x++repeated r xs) (List.replicate r y++repeated r ys)=_
      rw [listDist_append _ _ _ _ (by simp),replicate_distance,ih]
      cases x <;> cases y <;> simp [listDist,Nat.mul_add,Nat.mul_comm,Nat.add_comm]

theorem listDist_zero_eq (a b : List Bool) (hl : a.length=b.length)
 (h : listDist a b=0) : a=b := by
  induction a generalizing b with
  | nil=>cases b <;> simp_all
  | cons x xs ih=>
    cases b with
    | nil=>simp at hl
    | cons y ys=>
      have hlen : xs.length=ys.length:=by simpa using hl
      simp only [listDist] at h
      have ht : listDist xs ys=0:=by omega
      have he : x=y:=by by_cases he:x=y <;> simp_all
      rw [he,ih _ hlen ht]

theorem repetition_separation (a b : List Bool) (d : Nat)
 (hl : a.length=b.length) (hne : a≠b) :
 2*d<listDist (repeated (2*d+1) a) (repeated (2*d+1) b) := by
  have hd : 1≤listDist a b:=by
    by_cases h:listDist a b=0
    · exact False.elim (hne (listDist_zero_eq _ _ hl h))
    · omega
  rw [repetition_distance]
  have hh:=Nat.mul_le_mul_left (2*d+1) hd
  simp at hh
  omega

-- Enumerate the constructive search domain; the proof of the hit itself
-- may use choice but the actual algorithm just traverses this list.
def ball : {n : Nat}→Vec n→Nat→List (Vec n)
 | _,.nil,_=>[.nil]
 | _,.cons b cs,d=>
    (ball cs d).map (.cons b) ++
      (if d=0 then [] else (ball cs (d-1)).map (.cons (!b)))

theorem ball_exact {n} (c x : Vec n) (d : Nat) :
 x∈ball c d ↔ distance x c≤d := by
  induction c generalizing d with
  | nil=>cases x; simp [ball,distance]
  | cons b cs ih=>
    cases x with
    | cons a xs=>
      simp only [ball,List.mem_append,List.mem_map,distance]
      by_cases hd : d=0
      · simp [hd,ih]
        cases a <;> cases b <;> simp_all [distance]
      · simp [hd,ih]
        cases a <;> cases b <;> simp_all <;> omega

theorem repeated_length (r : Nat) (bs : List Bool) :
 (repeated r bs).length=r*bs.length := by
  induction bs with
  | nil=>simp [repeated]
  | cons b bs ih=>
    change (List.replicate r b++repeated r bs).length=_
    rw [List.length_append,List.length_replicate,ih,List.length_cons,Nat.mul_succ]
    omega

def paddedCenter (r q : Nat) (bs : List Bool) : List Bool :=
 repeated r bs++List.replicate (q-(repeated r bs).length) false

theorem center_length (r q : Nat) (bs : List Bool) (h : r*bs.length≤q) :
 (paddedCenter r q bs).length=q := by
  simp [paddedCenter,repeated_length]
  omega

theorem center_separation (a b : List Bool) (d q : Nat)
 (hl : a.length=b.length) (hne : a≠b) :
 2*d<listDist (paddedCenter (2*d+1) q a) (paddedCenter (2*d+1) q b) := by
  unfold paddedCenter
  rw [listDist_append _ _ _ _ (by simp [repeated_length,hl])]
  have h:=repetition_separation a b d hl hne
  omega

-- Reduced polynomial coefficients are all zero iff the function is zero.
def coefficientsZero : {n : Nat}→Poly n→Prop
 | _,.leaf b=>b=false
 | _,.node a b=>coefficientsZero a ∧ coefficientsZero b

theorem coefficients_zero_iff {n} (p : Poly n) : coefficientsZero p ↔ Zero p := by
  induction p with
  | leaf b=>
    constructor
    · intro h x
      cases x
      exact h
    · intro h
      exact h .nil
  | node a b iha ihb=>
    rw [coefficientsZero,iha,ihb]
    constructor
    · rintro ⟨ha,hb⟩ x
      cases x with
      | cons t xs=>simp [eval,ha xs,hb xs]
    · exact zero_parts _ _

def syntacticLow : {n : Nat}→Poly n→Nat→Prop
 | _,.leaf _,_=>True
 | _,.node a b,d=>syntacticLow a d ∧
    (if d=0 then coefficientsZero b else syntacticLow b (d-1))

theorem low_syntactic_iff {n} (p : Poly n) (d : Nat) : syntacticLow p d ↔ Low p d := by
  induction p generalizing d with
  | leaf=>rfl
  | node a b iha ihb=>
    simp only [syntacticLow,Low,iha]
    by_cases hd : d=0
    · simp [hd,coefficients_zero_iff]
    · simp [hd,ihb]

theorem ball_zero_count {n} (c : Vec n) : (ball c 0).length=1 := by
  induction c with
  | nil=>rfl
  | cons b cs ih=>simp [ball,ih]

theorem ball_count_bound {n} (c : Vec n) (d : Nat) :
 (ball c d).length≤(n+1)^(d+1) := by
  induction c generalizing d with
  | nil=>simp [ball]
  | @cons n b cs ih=>
    by_cases hd : d=0
    · rw [hd,ball_zero_count]
      simp
    · have h1:=ih d
      have h2:=ih (d-1)
      have hde : d-1+1=d:=by omega
      rw [hde] at h2
      simp only [ball,if_neg hd,List.length_append,List.length_map]
      calc
        _ ≤ (n+1)^(d+1)+(n+1)^d:=Nat.add_le_add h1 h2
        _ = (n+1)^d*(n+2):=by rw [Nat.pow_succ,←Nat.mul_succ]
        _ ≤ (n+2)^d*(n+2):=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
        _ = _ := by rw [Nat.pow_succ]

-- Classical Reed-Muller minimum-weight bound, proved on the same
-- reduced ANF representation. This also justifies a second robust hit
-- using degree-plus-log(error budget) coordinate subcubes.
def allVec : (n : Nat)→List (Vec n)
 | 0=>[Vec.nil]
 | n+1=>(allVec n).map (.cons false)++(allVec n).map (.cons true)

theorem allVec_mem {n} (x : Vec n) : x∈allVec n := by
  induction x with
  | nil=>simp [allVec]
  | cons b xs ih=>
    cases b <;> simp [allVec,ih]

def positives {n} (p : Poly n) : Nat := ((allVec n).filter (eval p)).length

theorem positives_nonzero {n} (p : Poly n) (h : ∃ x,eval p x=true) : 1≤positives p := by
  obtain ⟨x,hx⟩:=h
  have hm : x∈(allVec n).filter (eval p) := List.mem_filter.mpr ⟨allVec_mem x,hx⟩
  exact List.length_pos_of_mem hm

theorem positives_congr {n} (p q : Poly n) (h : ∀ x,eval p x=eval q x) :
 positives p=positives q := by
  unfold positives
  have he : eval p=eval q:=funext h
  rw [he]

theorem positives_node {n} (a b : Poly n) :
 positives (.node a b)=positives a+positives (plus a b) := by
  unfold positives
  rw [show allVec (n+1)=(allVec n).map (.cons false)++(allVec n).map (.cons true) by rfl]
  rw [List.filter_append,List.length_append]
  have ha : List.filter (eval (.node a b)) (List.map (Vec.cons false) (allVec n))=
    ((allVec n).filter (eval a)).map (Vec.cons false) := by
    rw [List.filter_map]
    have he : eval (.node a b) ∘ Vec.cons false = eval a := by
      funext x
      simp [Function.comp_def,eval]
    rw [he]
  have hb : List.filter (eval (.node a b)) (List.map (Vec.cons true) (allVec n))=
    ((allVec n).filter (eval (plus a b))).map (Vec.cons true) := by
    rw [List.filter_map]
    have he : eval (.node a b) ∘ Vec.cons true = eval (plus a b) := by
      funext x
      simp [Function.comp_def,eval,eval_plus]
    rw [he]
  rw [ha,hb,List.length_map,List.length_map]

theorem filter_count_xor {α : Type} (xs : List α) (f g : α→Bool) :
 (xs.filter g).length ≤ (xs.filter f).length+(xs.filter (fun x=>f x != g x)).length := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    cases hf : f x <;> cases hg : g x <;> simp [List.filter_cons,hf,hg] at * <;> omega

theorem positives_xor_bound {n} (a b : Poly n) :
 positives b≤positives a+positives (plus a b) := by
  unfold positives
  have h := filter_count_xor (allVec n) (eval a) (eval b)
  have he : eval (plus a b)=fun x=>eval a x != eval b x:=funext (eval_plus a b)
  simpa [he] using h

theorem minimum_weight {n} (p : Poly n) (d : Nat) (hl : Low p d)
 (hn : ∃ x,eval p x=true) : 2^(n-d)≤positives p := by
  induction n generalizing d with
  | zero=>simpa using positives_nonzero p hn
  | succ n ih=>
    by_cases hdmax : n+1≤d
    · have he : n+1-d=0:=by omega
      rw [he]
      exact positives_nonzero _ hn
    · cases p with
      | node a b=>
        simp only [Low] at hl
        by_cases hb : Zero b
        · have ha : ∃ x,eval a x=true := by
            obtain ⟨x,hx⟩:=hn
            cases x with | cons t xs=> exact ⟨xs,by simpa [eval,hb xs] using hx⟩
          have h0 := ih a d hl.1 ha
          have hplus : positives (plus a b)=positives a := positives_congr _ _ (by
            intro x; rw [eval_plus,hb x]; simp)
          rw [positives_node,hplus]
          have he : n+1-d=(n-d)+1:=by omega
          rw [he,Nat.pow_succ]
          omega
        · have hdb : d≠0 := by
            intro hd
            exact hb (by simpa [hd] using hl.2)
          have hnB : ∃ x,eval b x=true := by
            classical
            by_cases h : ∃ x,eval b x=true
            · exact h
            · exact False.elim (hb (fun x=>Bool.eq_false_iff.mpr (fun hx=>h ⟨x,hx⟩)))
          have hB : Low b (d-1):=by simpa [hdb] using hl.2
          have h1 := ih b (d-1) hB hnB
          have he : n+1-d=n-(d-1):=by omega
          rw [he,positives_node]
          exact Nat.le_trans h1 (positives_xor_bound _ _)

-- Coordinate subcubes through zero. A 'keep' consumes a free bit;
-- a 'skip' fixes this coordinate to zero.
inductive Pick : Nat→Nat→Type where
 | nil : Pick 0 0
 | skip : Pick n k→Pick (n+1) k
 | keep : Pick n k→Pick (n+1) (k+1)

def embed : {n k : Nat}→Pick n k→Vec k→Vec n
 | _,_,.nil,.nil => .nil
 | _,_,.skip s,y => .cons false (embed s y)
 | _,_,.keep s,.cons b y => .cons b (embed s y)

def restrict : {n k : Nat}→Pick n k→Poly n→Poly k
 | _,_,.nil,.leaf a => .leaf a
 | _,_,.skip s,.node a _ => restrict s a
 | _,_,.keep s,.node a b => .node (restrict s a) (restrict s b)

theorem restrict_eval {n k} (s : Pick n k) (p : Poly n) (y : Vec k) :
 eval (restrict s p) y=eval p (embed s y) := by
  induction s with
  | nil=>cases p;cases y;rfl
  | skip s ih=>cases p with | node a b=>simp [restrict,embed,eval,ih]
  | keep s ih=>
    cases p with
    | node a b=>
      cases y with
      | cons t ys=>simp [restrict,embed,eval,ih]

theorem restrict_low {n k} (s : Pick n k) (p : Poly n) (d : Nat) (h : Low p d) :
 Low (restrict s p) d := by
  induction s generalizing d with
  | nil=>cases p;trivial
  | skip s ih=>
    cases p with
    | node a b=>exact ih a d h.1
  | keep s ih=>
    cases p with
    | node a b=>
      simp only [restrict,Low] at h ⊢
      refine ⟨ih a d h.1,?_⟩
      by_cases hd : d=0
      · rw [if_pos hd]
        have hb : Zero b:=by simpa [hd] using h.2
        intro x
        rw [restrict_eval]
        exact hb _
      · rw [if_neg hd]
        exact ih b (d-1) (by simpa [hd] using h.2)

theorem embed_injective {n k} (s : Pick n k) (x y : Vec k)
 (h : embed s x=embed s y) : x=y := by
  induction s with
  | nil=>cases x;cases y;rfl
  | skip s ih=>apply ih;simpa [embed] using h
  | keep s ih=>
    cases x with
    | cons a xs=>
      cases y with
      | cons b ys=>
        simp [embed] at h
        rw [h.1,ih _ _ h.2]

theorem weight_le_dim {n} (x : Vec n) : weight x≤n := by
  induction x with
  | nil=>exact Nat.zero_le _
  | cons b xs ih=>cases b <;> simp [weight] <;> omega

theorem support_cover {n} (x : Vec n) (k : Nat)
 (hw : weight x≤k) (hk : k≤n) :
 ∃ s : Pick n k,∃ y : Vec k,embed s y=x := by
  induction x generalizing k with
  | nil=>
    have h0:k=0:=by omega
    subst k
    exact ⟨.nil,.nil,rfl⟩
  | @cons n b xs ih=>
    cases b
    · by_cases hkn : k≤n
      · obtain ⟨s,y,he⟩:=ih k (by simpa [weight] using hw) hkn
        exact ⟨.skip s,y,by simp [embed,he]⟩
      · have heq:k=n+1:=by omega
        subst k
        obtain ⟨s,y,he⟩:=ih n (weight_le_dim xs) (Nat.le_refl n)
        exact ⟨.keep s,.cons false y,by simp [embed,he]⟩
    · cases k with
      | zero=>simp [weight] at hw
      | succ k=>
        obtain ⟨s,y,he⟩:=ih k (by simp [weight] at hw; omega) (by omega)
        exact ⟨.keep s,.cons true y,by simp [embed,he]⟩

theorem allVec_nodup (n : Nat) : (allVec n).Nodup := by
  induction n with
  | zero=>simp [allVec]
  | succ n ih=>
    rw [allVec,List.nodup_append]
    have h : (allVec n).Pairwise (fun x y=>x≠y) := List.nodup_iff_pairwise_ne.mp ih
    refine ⟨List.nodup_iff_pairwise_ne.mpr (List.Pairwise.map _ ?_ h),
      List.nodup_iff_pairwise_ne.mpr (List.Pairwise.map _ ?_ h),?_⟩
    · intro a b hne he
      exact hne (Vec.cons.inj he).2
    · intro a b hne he
      exact hne (Vec.cons.inj he).2
    · intro a ha b hb he
      obtain ⟨x,_,rfl⟩:=List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩:=List.mem_map.mp hb
      cases he

-- Stronger robust method: any chosen (d+b)-coordinate subcube containing
-- one low-weight P-hit holds at least 2^b P-hits, too many to corrupt.
theorem robust_restricted_hit {n k} (s : Pick n k) (p : Poly n) (g : Vec n→Bool)
 (d : Nat) (bad : List (Vec n)) (hl : Low p d)
 (hn : ∃ y,eval p (embed s y)=true)
 (hcount : bad.length<2^(k-d))
 (herr : ∀ x,eval p x=true→g x=false→x∈bad) :
 ∃ y,g (embed s y)=true := by
  have hlow := restrict_low s p d hl
  obtain ⟨y,hy⟩:=hn
  have hnon : ∃ y,eval (restrict s p) y=true := ⟨y,by simpa [restrict_eval] using hy⟩
  have hmin := minimum_weight (restrict s p) d hlow hnon
  let ys := (allVec k).filter (eval (restrict s p))
  have hnod : ys.Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    exact List.Pairwise.filter _ (List.nodup_iff_pairwise_ne.mp (allVec_nodup _))
  have hi : (ys.map (embed s)).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.Pairwise.map (embed s) _ (List.nodup_iff_pairwise_ne.mp hnod)
    intro a b hne he
    exact hne (embed_injective _ _ _ he)
  by_cases he : ∃ y,g (embed s y)=true
  · exact he
  · exfalso
    have hsub : ∀ x∈ys.map (embed s),x∈bad := by
      intro x hx
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx
      apply herr
      · rw [←restrict_eval]
        exact (List.mem_filter.mp hz).2
      · exact Bool.eq_false_iff.mpr (fun ht=>he ⟨z,ht⟩)
    have hlen := nodup_subset_length _ _ hi hsub
    rw [List.length_map] at hlen
    change 2^(k-d)≤ys.length at hmin
    omega

theorem robust_origin_subcube {n} (p : Poly n) (g : Vec n→Bool) (d b : Nat)
 (bad : List (Vec n)) (hl : Low p d) (hn : ∃ x,eval p x=true)
 (hk : d+b≤n) (hcount : bad.length<2^b)
 (herr : ∀ x,eval p x=true→g x=false→x∈bad) :
 ∃ s : Pick n (d+b),∃ y,g (embed s y)=true := by
  obtain ⟨x,hx,hw⟩:=low_weight_hit p d hl hn
  obtain ⟨s,y,he⟩:=support_cover x (d+b) (by omega) hk
  refine ⟨s,?_⟩
  have heq : d+b-d=b:=by omega
  exact robust_restricted_hit s p g d bad hl ⟨y,he ▸ hx⟩ (by simpa [heq] using hcount) herr

#print axioms distance_zeros
#print axioms distance_symm
#print axioms zero_plus
#print axioms distance_triangle
#print axioms eval_plus
#print axioms zero_parts
#print axioms zero_low
#print axioms low_mono
#print axioms low_plus
#print axioms translated_hit
#print axioms low_weight_hit
#print axioms balls_disjoint
#print axioms nodup_subset_length
#print axioms one_sided_robust_hit
#print axioms robust_translated_hit
#print axioms listDist_append
#print axioms replicate_distance
#print axioms repetition_distance
#print axioms listDist_zero_eq
#print axioms repetition_separation
#print axioms ball_exact
#print axioms repeated_length
#print axioms center_length
#print axioms center_separation
#print axioms coefficients_zero_iff
#print axioms low_syntactic_iff
#print axioms ball_zero_count
#print axioms ball_count_bound
#print axioms allVec_mem
#print axioms positives_nonzero
#print axioms positives_congr
#print axioms positives_node
#print axioms filter_count_xor
#print axioms positives_xor_bound
#print axioms minimum_weight
#print axioms restrict_eval
#print axioms restrict_low
#print axioms embed_injective
#print axioms weight_le_dim
#print axioms support_cover
#print axioms allVec_nodup
#print axioms robust_restricted_hit
#print axioms robust_origin_subcube
end LocalPolynomial1127
