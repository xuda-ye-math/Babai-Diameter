import BabaiDiameter.LogLog.PackingHitCost

/-! Heavy transitions of a random permutation and of its commutator with independent samples. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open scoped Classical commutatorElement

open Hit

set_option maxRecDepth 4096 in
theorem hit {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {B : ℝ} (bp : 10^30 ≤ B) :
    ∃ σ : Law (Finset I), (∀ e : Equiv.Perm I, σ.map (fun S => S.image e) = σ) ∧
    σ.ex (fun S => (S.card:ℝ)) ≤ 3*(Fintype.card I:ℝ)/B^10 ∧
    ∀ {G : Type} [Group G] [Fintype G] (p : G →* Equiv.Perm I) (μ : Law G),
    σ.ex (fun S => μ.ex (fun x => ((Finset.univ.filter fun i =>
      ∃ j, 1/B^200 < prediction p μ S x i j).card:ℝ))) ≤ (Fintype.card I:ℝ)/B^8 →
    heavy p B μ ≤ (Fintype.card I:ℝ)/B^6 ∧ ∀ ν : Law G,
      heavy p B ((μ.prod (ν.prod ν)).map (fun t => ⁅t.1⁻¹*t.2.1*t.1,t.2.2⁆)) ≤
        2*heavy p B ν + (Fintype.card I:ℝ)/B^6 := by
  have big : 1 ≤ B := by linarith only [bp]
  have pos : 0 < B := zero_lt_one.trans_le big
  have tp : 0 < 1/B^10 := one_div_pos.mpr (pow_pos pos 10)
  have lt : 1/B^10 ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ big) |>.trans
    (one_div_one.le)
  refine ⟨(trials I (1/B^10)).map union,invariant _,?_,?_⟩
  · simpa only [mul_one_div] using union_card (I := I) tp.le lt
  intro G _ _ p μ h
  rw [← exception_sum] at h
  have a : 0 < 1/B^100 := one_div_pos.mpr (pow_pos pos 100)
  have b : 0 ≤ 1/B^200 := (one_div_pos.mpr (pow_pos pos 200)).le
  let n := (Fintype.card I:ℝ)
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have base : 1/(1/B^100)*(1/B^200) ≤ 4/B^8 := by
    rw [list_cost bp]
    exact (div_le_div_of_nonneg_left zero_le_one (pow_pos pos 8)
      (pow_le_pow_right₀ big (show (8:ℕ) ≤ 100 by decide))).trans
        (div_le_div_of_nonneg_right (by norm_num) (pow_pos pos 8).le)
  constructor
  · refine (initial p μ a b (1/B^10)).trans ((add_le_add ?_
      (mul_le_mul_of_nonneg_left base nn)).trans (absorb bp nn))
    exact h.trans (le_mul_of_one_le_left (div_nonneg nn (pow_pos pos 8).le) (by norm_num))
  · intro ν
    refine (transition p μ ν a b tp lt).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_left h (by norm_num))
      (mul_le_mul_of_nonneg_left (cost bp) nn)).trans (absorb bp nn))

end BabaiDiameter.LogLog.Packing
