import BabaiDiameter.Radial.Scalar
import BabaiDiameter.Radial.Vectors
import BabaiDiameter.Smoothing.Action

/-! One step of the radial potential estimate, invariant under predictable rotations. -/
set_option autoImplicit false
namespace BabaiDiameter.Radial
open Matrix
variable {α I G : Type*} [Fintype I] [Fintype α] {μ : Law α} {f : α → I → ℂ}
  {p B s σ : ℝ}

structure Step (μ : Law α) (f : α → I → ℂ) (p B : ℝ) : Prop where
  zero : mean μ f = 0
  unit : energy μ f = 1
  bound : ∀ x, l2Norm (f x) ≤ B
  variance : ∀ y, (μ.ex fun x => dot y (f x)^2) ≤ l2Norm y^2/p

theorem Step.normalize (hs : 0 < σ) (hz : mean μ f = 0) (he : energy μ f = σ^2)
    (hb : ∀ x, l2Norm (f x) ≤ B*σ)
    (hv : ∀ y, (μ.ex fun x => dot y (f x)^2) ≤ σ^2*(l2Norm y^2/p)) :
    Step μ (fun x => σ⁻¹ • f x) p B where
  zero := by
    have eq : mean μ (fun x => σ⁻¹ • f x) = σ⁻¹ • mean μ f := by
      unfold mean
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _
    rw [eq,hz,smul_zero]
  unit := by
    simp only [energy,l2Norm_real_smul,abs_of_pos (inv_pos.mpr hs),mul_pow,Law.ex_const_mul]
    change (σ⁻¹)^2 * energy μ f = 1
    rw [he,← mul_pow,inv_mul_cancel₀ hs.ne',one_pow]
  bound := by
    intro x
    rw [l2Norm_real_smul,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs,mul_comm]
    exact hb x
  variance := by
    intro y
    simp only [dot_smul,mul_pow,Law.ex_const_mul,inv_pow]
    exact (inv_mul_le_iff₀ (by positivity : 0 < σ^2)).mpr (hv y)

theorem Step.rotate [Group G] [DecidableEq I] (h : Step μ f p B)
    (U : UnitaryAction G I) (g : G) : Step μ (fun x => U.rep g *ᵥ f x) p B where
  zero := by rw [mean_mulVec,h.zero,mulVec_zero]
  unit := by simp only [energy,l2Norm_unitary_mulVec (U.unitary g)]; exact h.unit
  bound x := by rw [l2Norm_unitary_mulVec (U.unitary g)]; exact h.bound x
  variance y := by
    simp only [dot_adjoint,← U.rep_inv]
    simpa only [l2Norm_unitary_mulVec (U.unitary g⁻¹)] using h.variance (U.rep g⁻¹ *ᵥ y)

theorem Step.potential_le (h : Step μ f p B) (hp : 128 ≤ p) (hb : 1 ≤ B)
    (hs : 2^16*p^2*B^2 ≤ s) (y : I → ℂ) :
    (μ.ex fun x => potential (p/256) s (l2Norm (y+f x)^2)) ≤
      potential (p/256) (s+1) (l2Norm y^2) := by
  have sp := (scale_control hp hb hs).1
  have dp := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le sp) (sq_nonneg (l2Norm y))
  have h₀ : (μ.ex fun x => dot y (f x)) = 0 := by
    rw [← dot_mean,h.zero]
    simp [dot]
  have hz := relative_moments hp hb hs (sq_nonneg (l2Norm y)) h₀
    (g:=fun x => l2Norm (f x)) h.unit (h.variance y) fun x => ⟨l2Norm_nonneg _,h.bound x⟩
  refine le_trans (le_of_eq (μ.ex_congr ?_)) (ex_step hp sp (sq_nonneg (l2Norm y))
    (fun x => relative_small hp hb hs (l2Norm_nonneg y) (l2Norm_nonneg _) (h.bound x)
      (dot_abs _ _)) hz.1 hz.2)
  intro x
  rw [add_sq,mul_div_cancel₀ _ dp.ne',add_assoc]

end BabaiDiameter.Radial
