import BabaiDiameter.LogLog.QuantumRowsPositive

/-! Pairwise distances of the phase vectors after a change of the
representation, and positivity of the associated Gaussian. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace RowGeometry

variable {G I J : Type}

theorem upper_triangle [Fintype J] (u v x y : J → ℂ) :
    l2Norm (u-v)-l2Norm (x-y) ≤ l2Norm (u-x)+l2Norm (v-y) := by
  have h : u-v = (x-y) + ((u-x)-(v-y)) := by abel
  apply sub_le_iff_le_add'.mpr
  rw [h]
  exact (l2Norm_add_le _ _).trans (add_le_add_right (l2Norm_sub_le _ _) _)

theorem triangle [Fintype J] (u v x y : J → ℂ) :
    |l2Norm (u-v)-l2Norm (x-y)| ≤ l2Norm (u-x)+l2Norm (v-y) := by
  apply abs_sub_le_iff.mpr
  refine ⟨upper_triangle _ _ _ _,?_⟩
  rw [l2Norm_sub_comm u x,l2Norm_sub_comm v y]
  exact upper_triangle _ _ _ _

end RowGeometry

open RowGeometry in
theorem rows {G I : Type} [Fintype G] [Fintype I] [DecidableEq I]
    (μ : Law G) (ρ : Matrix I I ℂ) (st : State ρ) (a b : I → G → ℂ) {δ : ℝ}
    (le : (CFC.sqrt (avg μ (fun x => project (diagonal (fun i => a i x)*CFC.sqrt ρ))) -
      CFC.sqrt (avg μ (fun x => project (diagonal (fun i => b i x)*CFC.sqrt ρ)))).frobeniusNorm^2 ≤ δ) :
    ∃ e : I → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, (ρ i i).re*(e i)^2) ≤ δ ∧
      ∀ i j, 0 < (ρ i i).re → 0 < (ρ j j).re →
      |phaseDistance μ (a i) (a j)-phaseDistance μ (b i) (b j)| ≤ e i+e j := by
  refine ⟨fun i => l2Norm (coordinates μ ρ a i-coordinates μ ρ b i),
    fun _ => l2Norm_nonneg _,?_,?_⟩
  · have h := pull_cost st (CFC.sqrt (phaseState μ ρ a)-CFC.sqrt (phaseState μ ρ b))
    rw [Matrix.mul_sub] at h
    exact h.trans le
  intro i j pi' pj
  rw [pair_distance μ st a i j pi' pj,pair_distance μ st b i j pi' pj]
  exact RowGeometry.triangle _ _ _ _

open RowGeometry in
theorem phaseDistance_psd {G I : Type} [Fintype G] [Fintype I]
    (μ : Law G) (a : I → G → ℂ) (k : ℝ) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i*c j*Real.exp (-(phaseDistance μ (a i) (a j))^2*k^80) := by
  let H := phaseGram μ a
  have p : 0 ≤ 2*k^80 := by positivity
  let w (i : I) := c i*Real.exp (-(H i i)*k^80)
  apply (exp_quadratic ((phaseGram_pos μ a).smul p) w).trans_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [phaseGram_distance,Matrix.smul_apply,smul_eq_mul]
  change w i*w j*Real.exp (2*k^80*H i j) =
    c i*c j*Real.exp (-(H i i+H j j-2*H i j)*k^80)
  rw [show -(H i i+H j j-2*H i j)*k^80 =
    -(H i i)*k^80 + -(H j j)*k^80 + 2*k^80*H i j by ring,Real.exp_add,Real.exp_add]
  unfold w
  ring

end BabaiDiameter.LogLog.Quantum
