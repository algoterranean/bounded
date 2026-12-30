import Std
namespace ATG.Clique.R2625

def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | a::as => a.flatMap fun x => (choices as).map (x::·)

def cardProduct : List (List α) → Nat
  | [] => 1
  | a::as => a.length * cardProduct as

theorem flatMap_uniform_length (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx:=h x (by simp)
    have hxs : ∀ y ∈ xs, (f y).length=n := by intro y hy;exact h y (by simp [hy])
    simp [List.flatMap_cons,hx,ih hxs,Nat.add_mul,Nat.add_comm]

/-- Actual Cartesian set of accepted local completions: one row per petal. -/
theorem choices_card : ∀ (rows : List (List α)), (choices rows).length = cardProduct rows
  | [] => rfl
  | a::as => by
    unfold choices cardProduct
    rw [flatMap_uniform_length a _ (choices as).length (by intro x hx;simp)]
    rw [choices_card as]

def weight (xs:List α) (f:α→Nat) := (xs.map f).sum

theorem weight_append (xs ys:List α) (f:α→Nat) :
    weight (xs++ys) f=weight xs f+weight ys f:=by
  induction xs with
  | nil=>simp [weight]
  | cons x xs ih=>
    change f x+weight (xs++ys) f=(f x+weight xs f)+weight ys f
    rw [ih,Nat.add_assoc]

theorem weight_mul (xs:List α) (f:α→Nat)(c:Nat) :
    weight xs (fun x=>c*f x)=c*weight xs f:=by
  induction xs with
  | nil=>simp [weight]
  | cons x xs ih=>
    change c*f x+weight xs (fun x=>c*f x)=c*(f x+weight xs f)
    rw [ih,Nat.mul_add]

theorem weight_add (xs:List α) (f h:α→Nat) :
    weight xs (fun x=>f x+h x)=weight xs f+weight xs h:=by
  induction xs with
  | nil=>simp [weight]
  | cons x xs ih=>
    change (f x+h x)+weight xs (fun x=>f x+h x)=(f x+weight xs f)+(h x+weight xs h)
    rw [ih];omega

/-- Sum of products with one factor split into disjoint next-color fibers. -/
theorem split_factor (colors:List α)(rows:List β)(left:β→Nat)(right:β→α→Nat) :
    weight rows (fun b=>left b*weight colors (right b)) =
    weight colors (fun c=>weight rows (fun b=>left b*right b c)):=by
  induction rows with
  | nil=>
    induction colors with
    | nil=>rfl
    | cons c cs ih=>
      change 0=0+weight cs (fun c=>weight ([]:List β) (fun b=>left b*right b c))
      rw [Nat.zero_add];exact ih
  | cons b bs ih=>
    change left b*weight colors (right b)+weight bs (fun b=>left b*weight colors (right b))=_
    rw [ih,←weight_mul,←weight_add]
    rfl

/-- Product of all actual petal-completion lists factors conditional on core. -/
theorem fiber_count (cores:List α) (petals:α→List (List β)) :
    weight cores (fun c=>(choices (petals c)).length)=weight cores (fun c=>cardProduct (petals c)):=by
  simp [choices_card,weight]

theorem weight_lower (xs:List α)(f:α→Nat)(b:Nat)
    (h:∀ x∈xs,b≤f x):xs.length*b≤weight xs f:=by
  induction xs with
  | nil=>simp [weight]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (by intro y hy;exact h y (by simp [hy]))
    change (xs.length+1)*b≤f x+weight xs f
    rw [Nat.add_mul,Nat.one_mul];omega

/-- Deterministic cheapest-color step exists, with exact integer bound. -/
theorem cheapest_step (xs:List α)(f:α→Nat)(hne:xs≠[]) :
    ∃ x∈xs, xs.length*f x≤weight xs f:=by
  induction xs with
  | nil=>contradiction
  | cons a as ih=>
    by_cases h:∀ x∈as, f a≤f x
    · exact ⟨a,by simp,weight_lower (a::as) f (f a) (by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl|hx
        · exact Nat.le_refl _
        · exact h x hx)⟩
    · have hn:as≠[]:=by intro he;subst he; simp at h
      obtain ⟨x,hx,hbound⟩:=ih hn
      by_cases ha:f a≤f x
      · have hl:as.length*f a≤weight as f:=Nat.le_trans (Nat.mul_le_mul_left _ ha) hbound
        exact ⟨a,by simp,by
          change (as.length+1)*f a≤f a+weight as f
          rw [Nat.add_mul,Nat.one_mul];omega⟩
      · exact ⟨x,by simp [hx],by
          change (as.length+1)*f x≤f a+weight as f
          rw [Nat.add_mul,Nat.one_mul];omega⟩

/-- Exact conditional-weight invariant: with D=g^(unassigned), the chosen
    smallest next branch maintains an integer gap W<D. -/
theorem preserve_gap (g D W next:Nat)(hg:0<g)(hW:W<g*D)
    (hchoose:g*next≤W):next<D :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hchoose hW)

theorem terminal_zero (W:Nat)(h:W<1):W=0:=by omega

/-- Fixed-denominator score: one branch has weight at most the old score. -/
theorem fixed_scale_choose (colors:List α)(f:α→Nat)(W:Nat)(hne:colors≠[])
    (h:weight colors f=colors.length*W):∃ c∈colors,f c≤W:=by
  obtain ⟨c,hc,hcW⟩:=cheapest_step colors f hne
  have hpos:0<colors.length:=by
    cases colors with
    | nil=>contradiction
    | cons a as=>simp
  rw [h] at hcW
  exact ⟨c,hc,(Nat.le_of_mul_le_mul_left hcW hpos)⟩

theorem fixed_scale_terminal (bad:List Bool)(D:Nat)(hD:0<D)
    (h:weight bad (fun b=>if b then D else 0)<D):∀ b∈bad,b=false:=by
  induction bad with
  | nil=>simp
  | cons b bs ih=>
    have h' : (if b then D else 0)+weight bs (fun b=>if b then D else 0)<D:=h
    have hb:b=false:=by
      cases b <;> simp_all <;> omega
    have ht:weight bs (fun b=>if b then D else 0)<D:=by simpa [hb] using h'
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl|hc
    · exact hb
    · exact ih ht c hc

#print axioms choices_card
#print axioms split_factor
#print axioms fiber_count
#print axioms cheapest_step
#print axioms preserve_gap
#print axioms terminal_zero
#print axioms fixed_scale_choose
#print axioms fixed_scale_terminal
end ATG.Clique.R2625
