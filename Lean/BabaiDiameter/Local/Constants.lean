import BabaiDiameter.Commute.Obstruction

/-! The constants in the local obstruction depend only on the fixed separation. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Real Finset Moments

structure Constants (c : ℝ) where
  η : ℝ
  ζ : ℝ
  D : Finset ℂ
  N : ℕ
  K : ℝ
  hp : 0 < η
  hs : η ≤ 1/1000
  small : η ≤ c^2/10^12
  zp : 0 < ζ
  zs : ζ ≤ 1/100
  tiny : ζ ≤ η^3/10^10
  net : PhaseNet η D
  enough : (1-ζ/2)^N < c/20
  basic : 10^10 ≤ K
  width : 10^10 ≤ ζ*K
  degree : 10000 ≤ η^2*K
  radius : 6000*2^N ≤ K
  phases : log (D.card:ℝ) ≤ K

theorem constants {c : ℝ} (cp : 0 < c) : Nonempty (Constants c) := by
  let η := min (1/1000:ℝ) (c^2/10^12)
  let ζ := min (1/100:ℝ) (η^3/10^10)
  have hp : 0 < η := by unfold η; positivity
  have zp : 0 < ζ := by unfold ζ; positivity
  obtain ⟨D,net⟩ := phase_net hp
  obtain ⟨N,enough⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < c/20)
    (by linarith only [zp] : 1-ζ/2 < 1)
  let K := max (10^10:ℝ) (max (10^10/ζ)
    (max (10000/η^2) (max (6000*2^N) (log (D.card:ℝ)))))
  refine ⟨⟨η,ζ,D,N,K,hp,min_le_left _ _,min_le_right _ _,zp,min_le_left _ _,
    min_le_right _ _,net,enough,le_max_left _ _,?_,?_,?_,?_⟩⟩
  · rw [mul_comm,← div_le_iff₀ zp]
    exact le_max_of_le_right (le_max_left _ _)
  · rw [mul_comm,← div_le_iff₀ (by positivity : 0 < η^2)]
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

end BabaiDiameter.Testing
