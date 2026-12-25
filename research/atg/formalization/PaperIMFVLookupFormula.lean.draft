import PaperIMFVPathDigit
import PaperIMFVHostRead

/-! Explicit old-language bounded predicates for path digits and the
reverse interval endpoint lookup. The supplied row bits are the only
count information used. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNExponentStd
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def digitAt (B : Nat) (cap x e z : E) : P := fun d=>
  subBound (fun i=>if i=0 then cap d else if i=1 then x d else if i=2 then e d else z d) id (digitGraph B)

theorem digitAt_standard (B : Nat) (hB:0<B) (cap x e z : E) (d : Nat)
    (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (digitAt B cap x e z d) ↔
      2^(show Nat from evalTerm listModel n s (e d))≤(show Nat from evalTerm listModel n s (cap d)) ∧
      (show Nat from evalTerm listModel n s (z d))=((show Nat from evalTerm listModel n s (x d))/2^(show Nat from evalTerm listModel n s (e d)))%B := by
  unfold digitAt
  rw [eval_subBound]
  have hn : subNEnv listModel n s (fun i=>if i=0 then cap d else if i=1 then x d else if i=2 then e d else z d)=
      digitEnv (evalTerm listModel n s (cap d)) (evalTerm listModel n s (x d)) (evalTerm listModel n s (e d)) (evalTerm listModel n s (z d)) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> simp [digitEnv,subNEnv,h0,h1,h2]
  rw [hn]
  exact digit_graph_exact B _ _ _ _ hB s

def minimumEq (a b c : E) : P :=
  NativeFormula.or (NativeFormula.and (le a b) (eq c a))
    (NativeFormula.and (le b a) (eq c b))

/-- Input modular row array is string 0. Free numbers cap,j,h,l,k.
For fixed q, the target difference is checked by a bounded residue
quotient. No exponent term, division term, or count function symbol. -/
def intervalLookupBody (q : Nat) : Formula :=
  let cap:=free 0
  let j:=free 1
  let h:=free 2
  let l:=free 3
  let k:=free 4
  (existsN cap fun p=>NativeFormula.and (GraphAt cnExp h p)
    (existsN j fun u=>NativeFormula.and (minimumEq j l u)
      (existsN j fun v=>NativeFormula.and (minimumEq j (add l p) v)
        (existsN (numeral q) fun a=>NativeFormula.and (lt a (numeral q))
          (NativeFormula.and (bit (add (mul u (numeral q)) a) 0)
            (existsN (numeral q) fun b=>NativeFormula.and (lt b (numeral q))
              (NativeFormula.and (bit (add (mul v (numeral q)) b) 0)
                (existsN (numeral 2) fun c=>NativeFormula.and (lt k (numeral q))
                  (eq (add b (numeral q)) (add a (add (mul c (numeral q)) k))))))))))) 0

def lookupEnv (cap j h l k : Nat) : NEnv listModel :=
  fun i=>if i=0 then cap else if i=1 then j else if i=2 then h else if i=3 then l else k

theorem intervalLookupBody_standard (q cap j h l k : Nat) (Z : List Bool)
    (hq:0<q) (hk:k<q) (hp:2^h≤cap) :
    Eval listModel (lookupEnv cap j h l k) (fun _=>Z) (intervalLookupBody q)↔intervalLookup q Z j h l k=true := by
  simp only [intervalLookupBody,minimumEq,NativeFormula.and,NativeFormula.or,existsN,lt,eq,le,bit,free,add,mul,numeral,
    Eval,evalTerm,push,lookupEnv,listModel,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide]
  simp only [intervalLookup,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hP,hpow,u,hu,hU,v,hv,hV,a,_,⟨ha,hane⟩,hA,b,_,⟨hb,hbne⟩,hB,c,hc,_,he⟩
    have hP' : p=2^h := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hpow)
    subst p
    have hu':u=min j l := by
      rcases hU with ⟨h,rfl⟩|⟨h,rfl⟩
      · exact (min_eq_left h).symm
      · exact (min_eq_right h).symm
    have hv':v=min j (l+2^h) := by
      rcases hV with ⟨h,rfl⟩|⟨h,rfl⟩
      · exact (min_eq_left h).symm
      · exact (min_eq_right h).symm
    subst u;subst v
    have ha':a<q := by change a≤q at ha;omega
    have hb':b<q := by change b≤q at hb;omega
    have he':b+q=a+(c*q+k) := he
    have ht:b+q-a=c*q+k := by omega
    have hmod:(b+q-a)%q=k := by rw [ht,Nat.mul_comm c q,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
    exact ⟨a,ha',b,hb',⟨hA,hB⟩,hmod⟩
  · rintro ⟨a,ha,b,hb,⟨hA,hB⟩,hmod⟩
    let c:=(b+q-a)/q
    have hc:c≤2 := by
      have hd:=Nat.mod_add_div (b+q-a) q
      change (b+q-a)%q+q*c=b+q-a at hd
      have hh:q*c<2*q := by omega
      have hc':q*c/q<2 := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hh)
      rw [Nat.mul_div_cancel_left _ hq] at hc'
      omega
    have he:b+q=a+(c*q+k) := by
      have hD:=Nat.mod_add_div (b+q-a) q
      change (b+q-a)%q+q*c=b+q-a at hD
      rw [hmod,Nat.mul_comm q c] at hD;omega
    have hu : ((j≤l∧min j l=j)∨(l≤j∧min j l=l)) := by
      by_cases h:j≤l
      · exact Or.inl ⟨h,min_eq_left h⟩
      · exact Or.inr ⟨by omega,min_eq_right (by omega)⟩
    have hv : ((j≤l+2^h∧min j (l+2^h)=j)∨(l+2^h≤j∧min j (l+2^h)=l+2^h)) := by
      by_cases h:j≤l+2^h
      · exact Or.inl ⟨h,min_eq_left h⟩
      · exact Or.inr ⟨by omega,min_eq_right (by omega)⟩
    refine ⟨2^h,hp,?_,min j l,Nat.min_le_left _ _,hu,min j (l+2^h),Nat.min_le_left _ _,hv,a,ha.le,⟨ha.le,ha.ne⟩,hA,
      b,hb.le,⟨hb.le,hb.ne⟩,hB,c,hc,⟨hk.le,hk.ne⟩,he⟩
    exact (graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ _).mpr rfl)

#print axioms digitAt_standard
#print axioms intervalLookupBody_standard
end
end PaperI.MFV
