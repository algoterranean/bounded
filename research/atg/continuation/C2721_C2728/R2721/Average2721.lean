import Frontier2721
namespace R2721
variable {S : Type}
theorem count_append (a b : List S) (f:S→Bool) :
    yesCount (a++b) f=yesCount a f+yesCount b f := by simp [yesCount,List.filter_append]

theorem total_bound (blocks : List (List S)) (f:S→Bool) (B:Nat)
    (h : ∀ b∈blocks,yesCount b f≤B) :
    yesCount blocks.flatten f≤blocks.length*B := by
  induction blocks with
  | nil => simp [yesCount]
  | cons b bs ih =>
    have hb := h b (by simp)
    have hr := ih (fun v hv => h v (by simp [hv]))
    simp only [List.flatten_cons,count_append,List.length_cons,Nat.succ_mul]
    omega

theorem max_block (blocks : List (List S)) (f:S→Bool) (hne : blocks≠[]) :
    ∃ b∈blocks,∀ a∈blocks,yesCount a f≤yesCount b f := by
  induction blocks with
  | nil => contradiction
  | cons b bs ih =>
    by_cases he:bs=[]
    · subst bs; exact ⟨b,by simp,by simp⟩
    · obtain ⟨a,ha,hm⟩:=ih he
      by_cases hb:yesCount b f≤yesCount a f
      · refine ⟨a,by simp [ha],?_⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl|hx
        · exact hb
        · exact hm x hx
      · refine ⟨b,by simp,?_⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl|hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (hm x hx) (by omega)

/-- Choose both the fallback bit and an outside-coordinate slice without
separately preserving its error fraction and its density. If all blocks are
equal size, this inequality is exactly the required normalized advantage. -/
theorem choose_slice (blocks : List (List S)) (on H:S→Bool) (known:Bool)
    (hne : blocks≠[])
    (h : 2*yesCount blocks.flatten on≤3*yesCount blocks.flatten (fun x=>on x && (known==H x))) :
    ∃ r : Bool,∃ block∈blocks,
      3*blocks.flatten.length+yesCount blocks.flatten on ≤
      6*(blocks.length*yesCount block (fun x=>hybrid on known r x==H x)) := by
  obtain ⟨r,hr⟩:=hybrid_advantage_twoThird blocks.flatten on H known h
  let f := fun x=>hybrid on known r x==H x
  obtain ⟨b,hb,hm⟩:=max_block blocks f hne
  have ht := total_bound blocks f _ hm
  exact ⟨r,b,hb,Nat.le_trans hr (Nat.mul_le_mul_left 6 ht)⟩

#print axioms count_append
#print axioms total_bound
#print axioms max_block
#print axioms choose_slice
end R2721
