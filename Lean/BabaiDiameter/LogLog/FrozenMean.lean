import BabaiDiameter.LogLog.FrozenOrbitDrop

/-! Weighted logarithmic orbit size as a potential for the point selection. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Frozen

variable {L I : Type} [Group L] {p : L →* Equiv.Perm I} {H K : Subgroup L} {i j : I}
open Real Finset
open scoped Classical
variable [Fintype I] {μ : I → ℝ}

def mean (p : L →* Equiv.Perm I) (μ : I → ℝ) (H : Subgroup L) : ℝ :=
  ∑ j, μ j * log (points p H j).ncard

theorem mean_nonneg (pos : ∀ j, 0 ≤ μ j) : 0 ≤ mean p μ H := by
  apply sum_nonneg
  intro j _
  exact mul_nonneg (pos j) (log_nonneg (by
    exact_mod_cast (show 1 ≤ (points p H j).ncard from points_pos _ _ _)))

theorem mean_limit (pos : ∀ j, 0 ≤ μ j) (total : ∑ j, μ j = 1) :
    mean p μ H ≤ log (Fintype.card I) := by
  calc
    _ ≤ ∑ j, μ j * log (Fintype.card I) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (pos j)
      exact log_le_log (Nat.cast_pos.mpr (points_pos _ _ _))
        (Nat.cast_le.mpr (points_limit _ _ _))
    _ = _ := by rw [← sum_mul,total,one_mul]

theorem mean_drop (pos : ∀ j, 0 ≤ μ j) (ab : IsMulCommutative H) (le : K ≤ H)
    (fix : ∀ g ∈ K, p g i = i) (bad : 1/32 < ∑ j ∈ univ.filter (Bad p H i), μ j) :
    mean p μ K + 1/64 ≤ mean p μ H := by
  have step (j : I) : μ j * log (points p K j).ncard +
      (if Bad p H i j then μ j / 2 else 0) ≤ μ j * log (points p H j).ncard := by
    split
    · rename_i yes
      have lower := mul_le_mul_of_nonneg_left (orbit_drop ab yes le fix) (pos j)
      linarith only [lower]
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left
        (log_le_log (Nat.cast_pos.mpr (points_pos _ _ _))
          (Nat.cast_le.mpr (Set.ncard_le_ncard (points_mono le)))) (pos j)
  have all := sum_le_sum (s:=univ) (fun j _ => step j)
  rw [sum_add_distrib,← sum_filter,← sum_div] at all
  unfold mean
  linarith only [all,bad]

theorem moved (bad : 1/32 < ∑ j ∈ univ.filter (Bad p H i), μ j) :
    ¬ ∀ g ∈ H, p g i = i := by
  intro fix
  have none (j : I) : ¬ Bad p H i j := by
    intro no
    exact no fun g hg h hh => ⟨h,hh,(fix h hh).trans (fix g hg).symm,rfl⟩
  have e : univ.filter (Bad p H i) = ∅ := by ext; simp [none]
  rw [e,sum_empty] at bad
  norm_num at bad

end BabaiDiameter.LogLog.Frozen
