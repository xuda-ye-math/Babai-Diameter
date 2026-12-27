import BabaiDiameter.Mixing.Peak

/-! A single likely step cannot lose much when the average is nearly maximal. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

def Heavy (ν : Law H) (m : ℝ) (t : H) : Prop := 1 ≤ m * ν.mass t

structure Moving (ρ : H →* (V ≃ₗ[K] V)) (ν : Law H) (m : ℝ) : Prop where
  pos : 0 < m
  idle : Heavy ν m 1
  moves : ∀ W, W ≠ ⊥ → W ≠ ⊤ → ∃ t, Heavy ν m t ∧ ¬ act ρ t⁻¹ W ≤ W

variable [Finite V] {ρ : H →* (V ≃ₗ[K] V)} {U : Submodule K V} {μ ν : Law H}
  {i : ℕ} {m : ℝ}

theorem near (mp : 0 < m)
    (close : m * (peak ρ U μ i - peak ρ U (convolve ν μ) i) ≤ 1/8)
    {t : H} (ht : Heavy ν m t) :
    peak ρ U μ i - 1/8 ≤ score ρ U μ i (act ρ t⁻¹ (best ρ U (convolve ν μ) i)) := by
  let W := best ρ U (convolve ν μ) i
  let f := fun h : H => peak ρ U μ i - score ρ U μ i (act ρ h⁻¹ W)
  have nn (h) : 0 ≤ f h := sub_nonneg.mpr (score_le _ _ _ _ _)
  have le := mul_le_mul_of_nonneg_left (ν.mass_mul_le_ex nn t) mp.le
  have eq : ν.ex f = peak ρ U μ i - peak ρ U (convolve ν μ) i := by
    change ν.ex (fun h => _ - _) = _ - score _ _ _ _ _
    rw [ν.ex_sub,ν.ex_const,score_step]
  rw [eq,← mul_assoc] at le
  have k := mul_le_mul_of_nonneg_right ht (nn t)
  rw [one_mul] at k
  exact sub_le_comm.mp (k.trans (le.trans close))


end BabaiDiameter.Mixing
