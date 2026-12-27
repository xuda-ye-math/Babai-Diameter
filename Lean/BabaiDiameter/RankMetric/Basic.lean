import BabaiDiameter.Linear.Cover

/-! Elementary inequalities for the rank metric on endomorphisms. -/
set_option autoImplicit false
namespace BabaiDiameter.RankMetric
open Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

noncomputable def rk (A : End K V) : ℝ := finrank K (LinearMap.range A)

theorem zero : rk (0 : End K V) = 0 := by rw [rk,LinearMap.range_zero]; simp

theorem identity : rk (1 : End K V) = finrank K V := by
  unfold rk
  rw [show (1 : End K V) = LinearMap.id from rfl,LinearMap.range_id]
  simp

theorem scale (A : End K V) {c : K} (nc : c ≠ 0) : rk (c • A) = rk A := by
  rw [rk,LinearMap.range_smul _ _ nc,rk]

theorem scale_le (c : K) (A : End K V) : rk (c • A) ≤ rk A := by
  by_cases h : c = 0
  · rw [h,zero_smul,zero]
    exact Nat.cast_nonneg _
  exact (scale A h).le

theorem neg (A : End K V) : rk (-A) = rk A := by
  simpa only [neg_one_smul] using scale A (neg_ne_zero.mpr one_ne_zero : (-1:K) ≠ 0)

theorem swap (A B : End K V) : rk (A-B) = rk (B-A) := by
  rw [← neg,neg_sub]

variable [FiniteDimensional K V]

theorem add (A B : End K V) : rk (A+B) ≤ rk A + rk B := by
  have le := finrank_mono (LinearMap.range_add_le A B)
  have eq := finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  unfold rk
  exact_mod_cast le.trans ((Nat.le_add_right _ _).trans eq.le)

theorem sub (A B : End K V) : rk (A-B) ≤ rk A + rk B := by
  rw [sub_eq_add_neg]
  exact (add _ _).trans_eq (by rw [neg])

theorem triangle (A B C : End K V) : rk (A-C) ≤ rk (A-B) + rk (B-C) :=
  (sub_add_sub_cancel A B C) ▸ add (A-B) (B-C)

theorem mul_left (A B : End K V) : rk (A*B) ≤ rk B := by
  change (finrank K (LinearMap.range (A.comp B)):ℝ) ≤ _
  rw [LinearMap.range_comp]
  exact Nat.cast_le.mpr (finrank_map_le _ _)

theorem mul_right (A B : End K V) : rk (A*B) ≤ rk A := by
  apply Nat.cast_le.mpr
  apply finrank_mono
  rintro _ ⟨v,rfl⟩
  exact ⟨B v,rfl⟩

end BabaiDiameter.RankMetric
