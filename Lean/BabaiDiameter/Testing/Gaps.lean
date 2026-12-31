import BabaiDiameter.Testing.Scale
import BabaiDiameter.Conjugacy.Fibers
import BabaiDiameter.Foundations.Balls

/-! Two choices of a radius by averaging logarithmic increments. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real Finset
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}

theorem increment (f : ℕ → ℝ) {N : ℕ} {δ : ℝ} (np : 0 < N)
    (h : f N - f 0 ≤ N*δ) : ∃ i < N, f (i+1) ≤ f i + δ := by
  by_contra! bad
  have e : ∑ _i ∈ range N, δ < ∑ i ∈ range N, (f (i+1)-f i) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr np.ne')
      (fun i hi => by linarith only [bad i (mem_range.mp hi)])
  rw [sum_const,card_range,nsmul_eq_mul,sum_range_sub] at e
  exact (not_lt_of_ge h) e

end BabaiDiameter.Testing
