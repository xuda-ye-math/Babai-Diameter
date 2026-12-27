import BabaiDiameter.Commuting.Gram

/-! Diagonal phase differences approximate short quotients in operator norm. -/
set_option autoImplicit false
namespace BabaiDiameter.Commuting
open Matrix Diagonal Blocks Finset
open scoped ComplexOrder ComplexConjugate commutatorElement
open Real (log log_le_log log_nonneg log_mul log_pow log_le_sub_one_of_pos)
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Group G]
  {Y s τ : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {ρ U : Matrix I I ℂ} {L : Subgroup G} {A : Finset G} {d : G → I → ℂ} {x y : G}

variable (h : Spectra V s Y L M d) (p : x ∈ L) (m : Within V s Y 120 x)
  (q : y ∈ L) (n : Within V s Y 120 y)
include h p m q n

theorem difference :
    ((diagonal (d x))ᴴ * diagonal (d y) - M (x⁻¹*y)).opNorm ≤ tiny Y 300 := by
  have c := h.toChart
  have a : ((diagonal (d x))ᴴ * diagonal (d y) - (M x)ᴴ * diagonal (d y)).opNorm ≤
      tiny Y 340 := by
    rw [← Matrix.sub_mul,opNorm_mul_unitary _ (diag_unit.mpr (h.phase y)),
      ← conjTranspose_sub,opNorm_conjTranspose,opNorm_sub_comm]
    exact h.close x p m
  have b : ((M x)ᴴ * diagonal (d y) - (M x)ᴴ * M y).opNorm ≤ tiny Y 340 := by
    have u : (M x)ᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem (c.unit m (by decide))
    rw [← Matrix.mul_sub,opNorm_unitary_mul u,opNorm_sub_comm]
    exact h.close y q n
  have t := h.model.diff_approx (c.mono m (by decide)) (c.mono n (by decide))
    (c.mul (V.inv m) n (by decide) (by decide))
  have v := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add b t)
  apply ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add a v)).trans
  exact Diagonal.budget c.one c.two (tiny_le c.one (by decide))
    (Diagonal.budget c.one c.two (tiny_le c.one (by decide)) (tiny_le c.one (by decide)))

theorem off (state : ρ ∈ states I)
    (pay : ∀ u, Within V s Y 200 u → u ≠ 1 → ‖coefficient M ρ u‖ ≤ τ) (ne : x ≠ y) :
    ‖gram ρ d x y‖ ≤ τ + tiny Y 300 := by
  have lo := pay (x⁻¹*y) (h.toChart.mul (V.inv m) n (by decide) (by decide))
    (fun e => ne (inv_mul_eq_one.mp e))
  have hi := (state_trace_lipschitz state _ _).trans (difference h p m q n)
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hi lo).trans_eq (add_comm _ _))

end BabaiDiameter.Commuting
