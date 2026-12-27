import BabaiDiameter.Conclusion.Counts

/-! Both centralizer estimates exclude a critical counterexample. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real Finset
universe u
variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G] {k X K c F : ℝ}
  {S : Finset G} {v : G → ℝ} {d : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}

theorem Critical.no_counts (h : Critical k X S v) (large : 10^132 ≤ k)
    (a : Savings k X K F) (wide : exp K ≤ k)
    (ob : LocalObstruction.{u,0} c K) (m : ModelAt v k X (radiusScale k X^40) M)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X)
    (b : Counts M v k X (log (S.card:ℝ)) c F) : False := by
  have high := (le_log_iff_exp_le h.regime.log_pos).mpr (wide.trans h.big.le)
  have hn := h.optimal.1.positive.le
  have first := b.first.mono (Subset.refl _) (a.first hn (Nat.cast_nonneg _) dim)
  have imp := h.improved large a.kp a.fit high ob m b.gap first
  have degree := h.degree large a.kp a.fit high ob m b.gap first
  have dh := h.dimension_le_letters large dim
  have sz := degree.trans (mul_le_mul_of_nonneg_left dh (by norm_num : (0:ℝ) ≤ 3))
  have last := (b.second imp.le).mono (Subset.refl _) (a.second hn dh sz)
  exact h.eliminate large a.kp a.fit ob m b.gap sz last

end BabaiDiameter
