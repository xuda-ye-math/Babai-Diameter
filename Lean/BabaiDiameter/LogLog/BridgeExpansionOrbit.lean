import BabaiDiameter.LogLog.BridgeExpansionBounds

/-! Transfer the random Taylor estimate to actual orbit increments. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w : E d} {L : List (Step G d)}

theorem applyPath_zero (L : List (Step G d)) : applyPath L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [applyPath_cons,a.map_zero,ih]

namespace Path
variable (p : Path N U v w L) (budget : pathCost L ≤ N.allowance)
include p budget

theorem image_bound {r : ℝ} {x : E d} (h : ‖x‖ ≤ r) :
    ‖applyPath L x‖ ≤ N.R^(0.001:ℝ)*r := by
  have a := p.lipschitz_le budget x 0
  rw [applyPath_zero,sub_zero,sub_zero] at a
  exact a.trans (mul_le_mul_of_nonneg_left h (rpow_nonneg N.Rp.le _))

theorem increment_error {r : ℝ} (hi : r ≤ N.R^(0.4:ℝ)) (g : G) (bd : ‖U g v-v‖ ≤ r) :
    ‖(U g w-w)-applyPath L (U g v-v)‖ ≤ r/N.R^95 := by
  have h := bd.trans (hi.trans (rpow_le_rpow_of_exponent_le N.R1 (by norm_num : (0.4:ℝ) ≤ 1.1)))
  exact (p.track_le budget g h).trans ((mul_le_mul N.expansion_anchor bd (norm_nonneg _)
    (one_div_pos.mpr (pow_pos N.Rp _)).le).trans_eq (by rw [one_div,mul_comm,div_eq_mul_inv]))

theorem expansion_error {r : ℝ} (rp : 0 < r) (hi : r ≤ N.R^(0.4:ℝ))
    {ι : Type} [Fintype ι] (μ : Law ι) (g : ι → G)
    (bd : ∀ i, ‖U (g i) v-v‖ ≤ r) (x : E d) (near : ‖x‖ ≤ r)
    (b : ι → E d) (eq : ∀ i, U (g i) v-v = x+r • b i)
    (proxy : Proxy μ b (N.R^45/N.J)) (small : ∀ i, ‖b i‖ ≤ 100) :
    let C := forward (L.map Step.data)
    μ.ex (fun i => ‖(U (g i) w-w)-applyPath L x-r • C (b i)‖^2) ≤ (r/N.R^94)^2 := by
  intro C
  let F := applyPath L
  let u := fun i => (U (g i) w-w)-F (U (g i) v-v)
  let z := fun i => F (x+r • b i)-F x-r • C (b i)
  let y := fun i => (U (g i) w-w)-F x-r • C (b i)
  have hu : √(μ.ex (fun i => ‖u i‖^2)) ≤ r/N.R^95 := by
    apply sqrt_le_iff.mpr
    exact ⟨div_nonneg rp.le (pow_nonneg N.Rp.le _),μ.ex_le_const (fun i => pow_le_pow_left₀ (norm_nonneg _)
      (p.increment_error budget hi _ (bd i)) 2)⟩
  have hz : √(μ.ex (fun i => ‖z i‖^2)) ≤ r/N.R^95 :=
    sqrt_le_iff.mpr ⟨div_nonneg rp.le (pow_nonneg N.Rp.le _),p.random_le budget rp hi x (by linarith only [near,rp])
      μ b proxy small⟩
  have decomp (i : ι) : y i = u i+z i := by
    unfold y u z
    rw [eq]
    abel
  have e := law_triangle μ u z y (fun i => by rw [decomp]; exact norm_add_le _ _)
  exact (sqrt_le_iff.mp (e.trans ((add_le_add hu hz).trans (N.expansion_double rp)))).2

end Path

end BabaiDiameter.LogLog.Bridge
