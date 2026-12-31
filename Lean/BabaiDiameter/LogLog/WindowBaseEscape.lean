import BabaiDiameter.Foundations.Balls

/-! Escaping a finite set by a short product of generators of a subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window.Base
open Vtlean.NonVN Matrix

variable {G : Type} [Group G] {S T : Finset G} {y : G}

theorem growth {m : ℕ} (hy : y ∈ Subgroup.closure (T : Set G))
    (miss : y ∉ ball T (m : ℝ)) : m < (ball T (m : ℝ)).card := by
  induction m with
  | zero => exact Finset.card_pos.mpr ⟨1, one_ball _ _⟩
  | succ m ih =>
    rw [Nat.cast_succ] at miss ⊢
    have inc : ball T (m : ℝ) ⊆ ball T ((m : ℝ) + 1) := ball_mono (by linarith)
    have strict : ball T (m : ℝ) ⊂ ball T ((m : ℝ) + 1) := by
      refine ⟨inc, fun back => miss (inc ?_)⟩
      clear miss ih
      induction hy using Subgroup.closure_induction_right with
      | one => exact one_ball _ _
      | mul_right x _ s hs ok =>
        exact back (mem_ball_mul (Nat.cast_nonneg _) zero_le_one ok (subset_ball le_rfl hs))
      | mul_inv_cancel x _ s hs ok =>
        exact back (mem_ball_mul (Nat.cast_nonneg _) zero_le_one ok (mem_ball_inv (subset_ball le_rfl hs)))
    exact lt_of_le_of_lt (ih (fun h => miss (inc h))) (Finset.card_lt_card strict)

theorem short_escape (hy : y ∈ Subgroup.closure (T : Set G)) (miss : y ∉ S) :
    ∃ z ∈ ball T (S.card : ℝ), z ∉ S := by
  by_contra! all
  have sub : ball T (S.card : ℝ) ⊆ S := fun _ hz => all _ hz
  exact (growth hy (fun h => miss (sub h))).not_ge (Finset.card_le_card sub)

variable [Fintype G]

theorem perturb (w v : G → ℝ) (g : G) :
    displacement v g ≤ displacement w g + 2 * l2Norm (w - v) := by
  let D := fun u : G → ℝ => (u ∘ Equiv.mulLeft g⁻¹) - u
  have eq : D v = D w - D (w - v) := by
    funext x
    simp only [D, Pi.sub_apply, Function.comp_apply]
    ring
  change l2Norm (D v) ≤ l2Norm (D w) + _
  rw [eq]
  apply (l2Norm_sub_le _ _).trans
  apply add_le_add le_rfl
  exact (l2Norm_sub_le ((w - v) ∘ Equiv.mulLeft g⁻¹) (w - v)).trans_eq (by
    rw [l2Norm_comp_equiv, two_mul])

theorem escape_cost {v w : G → ℝ} {r : ℝ} (nn : 0 ≤ r)
    (steps : ∀ t ∈ T, displacement w t ≤ r)
    (near : l2Norm (w - v) ≤ 1 / 4) (detect : ∀ g, displacement v g < 1 → g ∈ S)
    (hy : y ∈ Subgroup.closure (T : Set G)) (miss : y ∉ S) :
    1 / 2 ≤ (S.card : ℝ) * r := by
  obtain ⟨z, hz, out⟩ := short_escape hy miss
  obtain ⟨l, letters, len, rfl⟩ := (mem_ball_iff (Nat.cast_nonneg _)).mp hz
  have low : 1 ≤ displacement v l.prod := le_of_not_gt fun lt => out (detect _ lt)
  have bound := (displacement_word (S := (T : Set G)) steps l letters).trans
    (mul_le_mul_of_nonneg_right len nn)
  linarith only [low, bound, perturb w v l.prod, near]

end BabaiDiameter.LogLog.Window.Base
