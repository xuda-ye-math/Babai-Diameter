import BabaiDiameter.Mixing.Heavy

/-! Unless the last penalty already works, one mesh point gives a definite decrease. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

open Finset
variable [Finite V] [FiniteDimensional K V]
  {ρ : H →* (V ≃ₗ[K] V)} {U : Submodule K V} {μ ν : Law H} {m : ℝ}
  (move : Moving ρ ν m)
include move

theorem falls (pos : 0 < peak ρ U (convolve ν μ) (finrank K V)) :
    ∃ i ≤ finrank K V, 1/8 ≤ m * (peak ρ U μ i - peak ρ U (convolve ν μ) i) := by
  obtain ⟨i,hi,uniq⟩ := mesh ρ U μ
  refine ⟨i,hi,?_⟩
  by_contra! small
  let W := best ρ U (convolve ν μ) i
  have p : 0 < score ρ U (convolve ν μ) i W :=
    pos.trans_le (peak_mono _ _ _ _ hi)
  have nz : W ≠ ⊥ := fun eq => by rw [eq,score_bot] at p; exact lt_irrefl _ p
  have nt : W ≠ ⊤ := fun eq => by rw [eq] at p; exact p.not_ge (score_top _ _ _ _)
  obtain ⟨t,ht,out⟩ := move.moves W nz nt
  let T := act ρ t⁻¹ W
  have a : peak ρ U μ i - 1/8 ≤ score ρ U μ i W := by
    simpa only [inv_one,act_one] using near move.pos small.le move.idle
  have b : peak ρ U μ i - 1/8 ≤ score ρ U μ i T := near move.pos small.le ht
  have c : peak ρ U μ i - 1/4 ≤ score ρ U μ i (W ⊔ T) := by
    linarith only [a,b,score_super ρ U μ i W T,score_le ρ U μ i (W ⊓ T)]
  have lt : W < W ⊔ T := lt_of_le_not_ge le_sup_left (fun k => out (le_sup_right.trans k))
  exact (finrank_lt_finrank_of_lt lt).not_ge (uniq W _ (by linarith only [a]) c)

noncomputable def energy (ρ : H →* (V ≃ₗ[K] V)) (U : Submodule K V) (μ : Law H) (m : ℝ) :=
  8*m * ∑ i ∈ range (finrank K V+1), peak ρ U μ i

theorem descent (pos : 0 < peak ρ U (convolve ν μ) (finrank K V)) :
    energy ρ U (convolve ν μ) m + 1 ≤ energy ρ U μ m := by
  obtain ⟨i,hi,drop⟩ := falls move pos
  have h := single_le_sum (f:=fun j => peak ρ U μ j - peak ρ U (convolve ν μ) j)
    (fun j _ => sub_nonneg.mpr (peak_step ρ U μ j ν))
    (mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [sum_sub_distrib] at h
  unfold energy
  linarith only [drop,mul_le_mul_of_nonneg_left h move.pos.le]


end BabaiDiameter.Mixing
