import BabaiDiameter.Transfer.Trace
import BabaiDiameter.Smoothing.Comparison

/-! Removing the smoothing from the angle estimate along an occupation law. -/
set_option autoImplicit false
namespace BabaiDiameter.UnitaryAction
open Matrix Real
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I] (U : UnitaryAction G I)
  (P : Matrix I I ℂ) (x : G)

theorem angle_nonneg (g : G) : 0 ≤ U.angle P x g := U.speed_nonneg _ _

theorem angle_square (g d : G) :
    U.angle P x g ^ 2 ≤ 2 * U.angle P x (d*g) ^ 2 + 8 * U.speed P d ^ 2 := by
  have le := pow_le_pow_left₀ (U.angle_nonneg _ _ _) (U.angle_step P x g d) 2
  linarith only [le,sq_nonneg (U.angle P x (d*g) - 2 * U.speed P d)]

theorem angle_convolution (ν ρ : Law G) :
    (ρ.ex fun g => U.angle P x g ^ 2) ≤
      2 * (convolve ν ρ).ex (fun g => U.angle P x g ^ 2) + 8 * U.actionEnergy ν P := by
  rw [ex_convolve_right,actionEnergy]
  have le := ρ.ex_mono (fun g => ν.ex_mono (U.angle_square P x g))
  simp only [Law.ex_const,Law.ex_add,Law.ex_const_mul] at le
  exact le

variable [Fintype G]

theorem angle_compare {σ δ : Law G} (symm : SymmetricLaw σ) {a C : ℝ} (ha : 1 < a)
    (dom : Dominated (geometric σ ha) δ C) (ρ : Law G) :
    (ρ.ex fun g => U.angle P x g ^ 2) ≤
      2*C * U.actionEnergy (signedOrbit (convolve δ ρ) x) P +
        8*a * U.actionEnergy σ P := by
  have eq : U.actionEnergy (signedOrbit (convolve δ ρ) x) P =
      (convolve δ ρ).ex (fun g => U.angle P x g ^ 2) := by
    simp only [angle_eq]
    exact signedOrbit_even _ _ (fun y => U.speed P y ^ 2) fun y => by rw [U.speed_inv]
  have v := (dom.convolve_right ρ).ex (f:=fun g => U.angle P x g ^ 2) (fun _ => sq_nonneg _)
  have t := U.geometric_energy ha symm P
  rw [eq]
  linarith only [v,t,U.angle_convolution P x (geometric σ ha) ρ,U.actionEnergy_nonneg σ P]

end BabaiDiameter.UnitaryAction
