import BabaiDiameter.Energy.Minimax
import BabaiDiameter.Foundations.Regular

/-! The feasible centers and their quadratic displacement energies. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Finset Real
variable {G : Type*} [Group G] [Fintype G] {v : G → ℝ} {b c t : ℝ}

def centers (v : G → ℝ) (c : ℝ) : Set (G → ℝ) := {z | l2Norm z ≤ c * l2Norm v}

omit [Group G] in
theorem centers_zero (v : G → ℝ) (hc : 0 ≤ c) : 0 ∈ centers v c := by
  change l2Norm (0 : G → ℝ) ≤ _
  have zero : l2Norm (0 : G → ℝ) = 0 := by simp [l2Norm_def]
  exact zero.trans_le (mul_nonneg hc (l2Norm_nonneg _))

omit [Group G] in
theorem centers_mono {d : ℝ} (h : c ≤ d) : centers v c ⊆ centers v d :=
  fun _ hz => le_trans hz (mul_le_mul_of_nonneg_right h (l2Norm_nonneg _))

omit [Group G] in
theorem centers_compact (v : G → ℝ) (hc : 0 ≤ c) : IsCompact (centers v c) := by
  apply (isCompact_closedBall (0 : G → ℝ) (c*l2Norm v)).of_isClosed_subset
  · unfold centers
    refine isClosed_le ?_ continuous_const
    change Continuous (fun z : G → ℝ => l2Norm z)
    simp_rw [l2Norm_def]
    fun_prop
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hc (l2Norm_nonneg _))).mpr fun i =>
    (norm_apply_le_l2Norm z i).trans hz

omit [Group G] in
theorem centers_convex (v : G → ℝ) (c : ℝ) : Convex ℝ (centers v c) := by
  intro z hz w hw p q hp hq eq
  change l2Norm z ≤ _ at hz
  change l2Norm w ≤ _ at hw
  apply (l2Norm_add_le _ _).trans
  rw [l2Norm_real_smul, l2Norm_real_smul, abs_of_nonneg hp, abs_of_nonneg hq]
  exact (add_le_add (mul_le_mul_of_nonneg_left hz hp) (mul_le_mul_of_nonneg_left hw hq)).trans_eq
    (by rw [← add_mul,eq,one_mul])

noncomputable def quadratic (v : G → ℝ) (x : G) (z : G → ℝ) (g : G) : ℝ :=
  displacement (v + z) (g*x*g⁻¹) ^ 2

theorem quadratic_continuous (v : G → ℝ) (x g : G) :
    Continuous (fun z => quadratic v x z g) := by
  simp only [quadratic, displacement, l2Norm_sq, Pi.add_apply]
  fun_prop

theorem quadratic_convex (v : G → ℝ) (x g : G) (c : ℝ) :
    ConvexOn ℝ (centers v c) (fun z => quadratic v x z g) := by
  refine ⟨centers_convex v c, ?_⟩
  intro z _ w _ a b ha hb eq
  simp only [quadratic, displacement, l2Norm_sq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Real.norm_eq_abs,sq_abs,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  generalize (g*x*g⁻¹)⁻¹ * h = y
  have id : v y + (a * z y + b * w y) - (v h + (a * z h + b * w h)) =
      a * (v y + z y - (v h + z h)) + b * (v y + w y - (v h + w h)) := by
    linear_combination (v h - v y) * eq
  rw [id]
  generalize v y + z y - (v h + z h) = s
  generalize v y + w y - (v h + w h) = u
  have p := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s-u))
  linear_combination p + (a*s^2 + b*u^2) * eq

noncomputable def energy (v : G → ℝ) (μ : Law G) (x : G) (b : ℝ) (z : G → ℝ) :=
  cappedMax μ b (quadratic v x z)

noncomputable def pairEnergy (v : G → ℝ) (μ : Law G) (x y : G) (b c t : ℝ) :=
  minimaxValue (centers v c) μ b t (quadratic v x) (quadratic v y)

noncomputable def singleEnergy (v : G → ℝ) (μ : Law G) (x : G) (b c : ℝ) :=
  pairEnergy v μ x x b c 0

theorem energy_nonneg (v : G → ℝ) (μ : Law G) (x : G) (hb : 0 ≤ b) (z : G → ℝ) :
    0 ≤ energy v μ x b z := cappedMax_nonneg hb (fun _ => sq_nonneg _)

theorem energy_mono (v : G → ℝ) (μ : Law G) (x : G) (hb : 0 ≤ b) {d : ℝ}
    (bd : b ≤ d) (z : G → ℝ) : energy v μ x b z ≤ energy v μ x d z :=
  cappedMax_mono hb bd _

theorem energy_saddle (v : G → ℝ) (μ : Law G) (x y : G) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (∃ z ∈ centers v c, energy v μ x b z + t * energy v μ y b z = pairEnergy v μ x y b c t) ∧
    (∀ z ∈ centers v c, pairEnergy v μ x y b c t ≤ energy v μ x b z + t * energy v μ y b z) ∧
    ∃ ν ρ : Law G, Dominated ν μ (exp b) ∧ Dominated ρ μ (exp b) ∧
      ∀ z ∈ centers v c, pairEnergy v μ x y b c t ≤
        ν.ex (quadratic v x z) + t * ρ.ex (quadratic v y z) :=
  capped_minimax μ hb ht ⟨0,centers_zero _ hc⟩ (centers_convex _ _) (centers_compact _ hc)
    (quadratic_continuous v x) (quadratic_continuous v y)
    (fun g => quadratic_convex v x g c) (fun g => quadratic_convex v y g c)

theorem single_energy_min (v : G → ℝ) (μ : Law G) (x : G) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∃ z ∈ centers v c, energy v μ x b z = singleEnergy v μ x b c) ∧
    ∀ z ∈ centers v c, singleEnergy v μ x b c ≤ energy v μ x b z := by
  obtain ⟨a,m,_⟩ := energy_saddle v μ x x hb hc (le_refl 0)
  simpa only [singleEnergy,zero_mul,add_zero] using And.intro a m

end BabaiDiameter
