import Std
/-! Proof-specific selector cofactoring over the exact abstract
mixing/absorption equations used by L1469. Boolean masks may be mixed
elements; no standard-value purity assumption is made. -/
namespace ATG.PaperII.Cofactor1513

inductive Term {ι:Type} (arity:ι→Nat) where
  | atom : Nat→Term arity
  | app : (f:ι)→(Fin (arity f)→Term arity)→Term arity
  | sel : Nat→Term arity→Term arity→Term arity

variable {ι α:Type} {arity:ι→Nat}

structure Alg (arity:ι→Nat) (α:Type) where
  atom:Nat→α
  mask:Nat→α
  op:(f:ι)→(Fin (arity f)→α)→α
  M:α→α→α→α
  diag:∀ b x,M (mask b) x x=x
  left:∀ b x y z,M (mask b) (M (mask b) x y) z=M (mask b) x z
  right:∀ b x y z,M (mask b) x (M (mask b) y z)=M (mask b) x z
  mixOp:∀ b f (x y:Fin (arity f)→α),
    M (mask b) (op f x) (op f y)=op f (fun i=>M (mask b) (x i) (y i))
  mixSel:∀ b c d x y z w,
    M (mask b) (M c x y) (M d z w)=
      M (M (mask b) c d) (M (mask b) x z) (M (mask b) y w)

def eval (G:Alg arity α):Term arity→α
  | .atom j=>G.atom j
  | .app f ts=>G.op f (fun i=>eval G (ts i))
  | .sel j t u=>G.M (G.mask j) (eval G t) (eval G u)

/-- Treat the actual original mask expression as an opaque value. The
conditional's DATA branches, including arbitrary old and s applications,
are the recursive children. -/
def cofactor (b:Nat) (c:Bool):Term arity→Term arity
  | .atom j=>.atom j
  | .app f ts=>.app f (fun i=>cofactor b c (ts i))
  | .sel j t u=>if j=b then (if c then cofactor b c t else cofactor b c u)
    else .sel j (cofactor b c t) (cofactor b c u)

theorem same_mask_mix (G:Alg arity α) (b j:Nat) (x y z w:α):
    G.M (G.mask b) (G.M (G.mask j) x y) (G.M (G.mask j) z w)=
      G.M (G.mask j) (G.M (G.mask b) x z) (G.M (G.mask b) y w):=by
  rw [G.mixSel,G.diag]

/-- Exact one-mask normalization, valid even on mixed Boolean
idempotents of a separating candidate E algebra. -/
theorem factor_one (G:Alg arity α) (b:Nat) (t:Term arity):
    eval G t=G.M (G.mask b) (eval G (cofactor b true t)) (eval G (cofactor b false t)):=by
  induction t with
  | atom j=>simp [eval,cofactor,G.diag]
  | app f ts ih=>
    simp only [eval,cofactor]
    rw [G.mixOp]
    congr 1
    funext i
    exact ih i
  | sel j t u ht hu=>
    by_cases h:j=b
    · subst j
      simp [eval,cofactor]
      rw [ht,hu,G.left,G.right]
    · simp [eval,cofactor,h]
      rw [same_mask_mix]
      rw [←ht,←hu]

def expand : List Nat→Term arity→Term arity
  | [],t=>t
  | b::bs,t=>.sel b (expand bs (cofactor b true t)) (expand bs (cofactor b false t))

theorem expand_exact (G:Alg arity α) (bs:List Nat) (t:Term arity):
    eval G (expand bs t)=eval G t:=by
  induction bs generalizing t with
  | nil=>rfl
  | cons b bs ih=>
    simp only [expand,eval,ih]
    exact (factor_one G b t).symm

/-- Leaf lists of the exact expanded selector tree, without inspecting
any mask values or choosing a successful branch. -/
def leaves : List Nat→Term arity→List (Term arity)
  | [],t=>[t]
  | b::bs,t=>leaves bs (cofactor b true t)++leaves bs (cofactor b false t)

theorem leaves_length (bs:List Nat) (t:Term arity):(leaves bs t).length=2^bs.length:=by
  induction bs generalizing t with
  | nil=>rfl
  | cons b bs ih=>simp [leaves,ih,Nat.pow_succ,Nat.mul_two]

/-- On pure-mask standard structures, actual output belongs to the
finite menu of cofactor evaluations. The expansion equality itself
above did not assume purity. -/
theorem menu (G:Alg arity α) (pure:∀ b x y,G.M (G.mask b) x y=x∨G.M (G.mask b) x y=y)
    (bs:List Nat) (t:Term arity):∃ l∈leaves bs t,eval G t=eval G l:=by
  induction bs generalizing t with
  | nil=>exact ⟨t,by simp [leaves],rfl⟩
  | cons b bs ih=>
    have h:=factor_one G b t
    rcases pure b (eval G (cofactor b true t)) (eval G (cofactor b false t)) with hL|hR
    · obtain ⟨l,hl,he⟩:=ih (cofactor b true t)
      exact ⟨l,by simp [leaves,hl],h.trans (hL.trans he)⟩
    · obtain ⟨l,hl,he⟩:=ih (cofactor b false t)
      exact ⟨l,by simp [leaves,hl],h.trans (hR.trans he)⟩

/-- Cover all active (data-tree) conditional masks; source expressions
inside the mask labels themselves remain arbitrary and opaque. -/
def covered (bs:List Nat):Term arity→Prop
  | .atom _=>True
  | .app _ ts=>∀ i,covered bs (ts i)
  | .sel j t u=>j∈bs ∧ covered bs t ∧ covered bs u

/-- Syntactic provenance: all data atoms and old-operation names are
static. The mask occurrence is not a data dependency. In particular
fresh s can be declared nonstatic and still occur inside mask terms. -/
def clean (sa:Nat→Prop) (so:ι→Prop):Term arity→Prop
  | .atom j=>sa j
  | .app f ts=>so f ∧ ∀ i,clean sa so (ts i)
  | .sel _ t u=>clean sa so t ∧ clean sa so u

theorem cofactor_covered (b:Nat) (bs:List Nat) (c:Bool) (t:Term arity)
    (h:covered (b::bs) t):covered bs (cofactor b c t):=by
  induction t with
  | atom j=>trivial
  | app f ts ih=>intro i;exact ih i (h i)
  | sel j t u ht hu=>
    obtain ⟨hj,hL,hR⟩:=h
    by_cases he:j=b
    · cases c <;> simp [cofactor,he,ht hL,hu hR]
    · have hj':j∈bs:=by simpa [he] using hj
      simp [cofactor,covered,he,hj',ht hL,hu hR]

theorem cofactor_clean (b:Nat) (c:Bool) (t:Term arity) (sa:Nat→Prop) (so:ι→Prop)
    (h:clean sa so t):clean sa so (cofactor b c t):=by
  induction t with
  | atom j=>exact h
  | app f ts ih=>exact ⟨h.1,fun i=>ih i (h.2 i)⟩
  | sel j t u ht hu=>
    by_cases he:j=b
    · cases c <;> simp [cofactor,he,ht h.1,hu h.2]
    · simp [cofactor,clean,he,ht h.1,hu h.2]

theorem leaf_static (bs:List Nat) (t l:Term arity) (sa:Nat→Prop) (so:ι→Prop)
    (hcover:covered bs t) (hclean:clean sa so t) (hl:l∈leaves bs t):
    covered [] l ∧ clean sa so l:=by
  induction bs generalizing t with
  | nil=>
    have he:l=t:=by simpa [leaves] using hl
    subst l
    exact ⟨hcover,hclean⟩
  | cons b bs ih=>
    simp only [leaves,List.mem_append] at hl
    rcases hl with hl|hl
    · exact ih _ (cofactor_covered _ _ _ _ hcover) (cofactor_clean _ _ _ _ _ hclean) hl
    · exact ih _ (cofactor_covered _ _ _ _ hcover) (cofactor_clean _ _ _ _ _ hclean) hl

theorem eval_static (G H:Alg arity α) (t:Term arity) (sa:Nat→Prop) (so:ι→Prop)
    (ha:∀ j,sa j→G.atom j=H.atom j)
    (hf:∀ f,so f→G.op f=H.op f)
    (hc:covered [] t) (hs:clean sa so t):eval G t=eval H t:=by
  induction t with
  | atom j=>exact ha j hs
  | app f ts ih=>
    change G.op f (fun i=>eval G (ts i))=H.op f (fun i=>eval H (ts i))
    rw [hf f hs.1]
    congr 1
    funext i
    exact ih i (hc i) (hs.2 i)
  | sel j t u ht hu=>have h:j∈([]:List Nat):=hc.1;contradiction

/-- Fixed shared static interpretation supplies one finite formula menu
for ALL pure candidate expansions, irrespective of dynamic masks. -/
theorem common_menu (G H:Alg arity α) (bs:List Nat) (t:Term arity)
    (sa:Nat→Prop) (so:ι→Prop) (ha:∀ j,sa j→G.atom j=H.atom j)
    (hf:∀ f,so f→G.op f=H.op f)
    (hpure:∀ b x y,H.M (H.mask b) x y=x∨H.M (H.mask b) x y=y)
    (hc:covered bs t) (hs:clean sa so t):
    ∃ l∈leaves bs t,eval H t=eval G l:=by
  obtain ⟨l,hl,he⟩:=menu H hpure bs t
  obtain ⟨hlc,hls⟩:=leaf_static bs t l sa so hc hs hl
  exact ⟨l,hl,he.trans (eval_static G H l sa so ha hf hlc hls).symm⟩

/-- Sharper proof-source test: only actual cofactor leaves need static
data, not the entire unreduced syntax (shared-mask absorption may remove
dynamic data branches). -/
theorem common_menu_leaves (G H:Alg arity α) (bs:List Nat) (t:Term arity)
    (sa:Nat→Prop) (so:ι→Prop) (ha:∀ j,sa j→G.atom j=H.atom j)
    (hf:∀ f,so f→G.op f=H.op f)
    (hpure:∀ b x y,H.M (H.mask b) x y=x∨H.M (H.mask b) x y=y)
    (h:∀ l∈leaves bs t,covered [] l ∧ clean sa so l):
    ∃ l∈leaves bs t,eval H t=eval G l:=by
  obtain ⟨l,hl,he⟩:=menu H hpure bs t
  obtain ⟨hlc,hls⟩:=h l hl
  exact ⟨l,hl,he.trans (eval_static G H l sa so ha hf hlc hls).symm⟩

/-- Actual Q-mixing reduction: a fixed challenge may contain arbitrary
source data, even if only the formula coordinate is normalized. -/
theorem Q_pair_mix {α:Type} (M:α→α→α) (pair:α→α→α) (s:α→α)
    (Q:α→α→α→α) (a w x y one:α)
    (diag:∀ z,M z z=z)
    (pairmix:∀ x y u v,pair (M x y) (M u v)=M (pair x u) (pair y v))
    (smix:∀ p q,s (M p q)=M (s p) (s q))
    (qmix:∀ a b p q r t,Q (M a b) (M p q) (M r t)=M (Q a p r) (Q b q t))
    (hx:Q a (pair x w) (s (pair x w))=one)
    (hy:Q a (pair y w) (s (pair y w))=one):
    Q a (pair (M x y) w) (s (pair (M x y) w))=one:=by
  have hp:pair (M x y) w=M (pair x w) (pair y w):=by
    rw [←pairmix,diag]
  rw [hp,smix,← diag a,qmix,hx,hy,diag]

/-- Actual equational proof reduction, not just evaluation in pure
standard candidates: the mixed formula query follows from ALL leaf Q
equations at the same arbitrary challenge. -/
theorem Q_from_leaves (G:Alg arity α) (pair:α→α→α) (s:α→α)
    (Q:α→α→α→α) (a w one:α)
    (pairmix:∀ b x y u v,pair (G.M (G.mask b) x y) (G.M (G.mask b) u v)=
       G.M (G.mask b) (pair x u) (pair y v))
    (smix:∀ b p q,s (G.M (G.mask b) p q)=G.M (G.mask b) (s p) (s q))
    (qmix:∀ b x y p q r t,Q (G.M (G.mask b) x y) (G.M (G.mask b) p q) (G.M (G.mask b) r t)=
       G.M (G.mask b) (Q x p r) (Q y q t))
    (bs:List Nat) (t:Term arity)
    (h:∀ l∈leaves bs t,Q a (pair (eval G l) w) (s (pair (eval G l) w))=one):
    Q a (pair (eval G t) w) (s (pair (eval G t) w))=one:=by
  induction bs generalizing t with
  | nil=>exact h t (by simp [leaves])
  | cons b bs ih=>
    have hL:=ih (cofactor b true t) (fun l hl=>h l (by simp [leaves,hl]))
    have hR:=ih (cofactor b false t) (fun l hl=>h l (by simp [leaves,hl]))
    rw [factor_one G b t]
    exact Q_pair_mix (G.M (G.mask b)) pair s Q a w _ _ one
      (G.diag b) (pairmix b) (smix b) (qmix b) hL hR

#print axioms factor_one
#print axioms expand_exact
#print axioms menu
#print axioms Q_pair_mix
#print axioms common_menu
#print axioms common_menu_leaves
#print axioms Q_from_leaves
end ATG.PaperII.Cofactor1513
