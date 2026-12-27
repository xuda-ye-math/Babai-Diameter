import BabaiDiameter.Escape.Translate

/-! Escape a zero locus with a word of length at most the translate dimension. -/
set_option autoImplicit false
namespace BabaiDiameter.Escape
open Module Submodule
variable {G K I : Type*} [Group G] [Field K] [Fintype I]

omit [Group G] in
theorem span_bound (v : I → G → K) :
    finrank K (span K (Set.range v)) ≤ Fintype.card I := by
  classical
  apply (finrank_span_le_card (R:=K) _).trans
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

variable [Finite G]

omit [Group G] in
theorem stabilize (W : ℕ → Submodule K (G → K)) (inc : Monotone W)
    {d : ℕ} (bound : finrank K (W (d+1)) ≤ d) :
    ∃ j ≤ d, W (j+1) ≤ W j := by
  by_contra! strict
  have step : ∀ i ≤ d+1, i ≤ finrank K (W i) := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro hi
      have lt : W i < W (i+1) := lt_of_le_not_ge (inc (Nat.le_succ _))
        (strict i (Nat.le_of_succ_le_succ hi))
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hi)).trans_lt
        (finrank_lt_finrank_of_lt lt))
  exact (Nat.not_succ_le_self _) ((step _ le_rfl).trans bound)

theorem short (V : BallSystem G) {t : ℝ} (tp : 0 ≤ t)
    (gen : Subgroup.closure (V.sets t : Set G) = ⊤)
    (v : I → G → K) (f : G → K)
    (bound : ∀ g : G, shift g f ∈ span K (Set.range v))
    {g : G} (good : f g ≠ 0) :
    ∃ h ∈ V.sets (Fintype.card I * t), f h ≠ 0 := by
  let B := fun j : ℕ => V.sets (j*t)
  let W := fun j : ℕ => span K ((fun x => shift x f) '' (B j : Set G))
  have inc : Monotone W := by
    intro i j hij
    exact span_mono (Set.image_mono (Finset.coe_subset.mpr
      (V.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) tp))))
  have le (j) : W j ≤ span K (Set.range v) := by
    apply span_le.mpr
    rintro _ ⟨x,_,rfl⟩
    exact bound x
  obtain ⟨j,hj,stable⟩ := stabilize W inc
    ((finrank_mono (le (Fintype.card I+1))).trans (span_bound v))
  have base (s : G) (hs : s ∈ V.sets t) : Preserves (W j) s := by
    apply span_preserved
    rintro _ ⟨x,hx,rfl⟩
    rw [← product]
    apply stable
    apply subset_span
    refine ⟨x*s,?_,rfl⟩
    change x*s ∈ V.sets (((j+1:ℕ):ℝ)*t)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact V.mul (by positivity) tp hx hs
  have mem : f ∈ W j := by
    apply subset_span
    exact ⟨1,V.one (by positivity),identity f⟩
  have fg := all_shifts gen (fun s hs => ⟨base s hs,base _ (V.inv hs)⟩) g f mem
  by_contra! no
  have z : shift g f 1 = 0 := by
    apply vanish (x:=1) _ (inc hj fg)
    rintro _ ⟨x,hx,rfl⟩
    change f (x*1) = 0
    rw [mul_one]
    exact no x hx
  rw [shift,mul_one] at z
  exact good z

end BabaiDiameter.Escape
