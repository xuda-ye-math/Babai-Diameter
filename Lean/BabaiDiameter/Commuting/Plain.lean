import BabaiDiameter.Commuting.Grid
import BabaiDiameter.Commuting.Difference

/-! Packing short commuting elements without a coefficient hypothesis. -/
set_option autoImplicit false
namespace BabaiDiameter.Commuting
open Matrix Diagonal Blocks Finset
open scoped ComplexOrder ComplexConjugate commutatorElement
open Real (log log_le_log log_nonneg log_mul log_pow log_le_sub_one_of_pos)
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Group G]
  {Y s τ : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {ρ U : Matrix I I ℂ} {L : Subgroup G} {A : Finset G} {d : G → I → ℂ} {x y : G}

theorem separate (h : Spectra V s Y L M d) (p : x ∈ L) (m : Within V s Y 120 x)
    (q : y ∈ L) (n : Within V s Y 120 y)
    (grid_eq : ∀ i, grid (d x i) (h.phase x i) = grid (d y i) (h.phase y i)) : x = y := by
  have t := h.toChart
  by_contra ne
  have lo := t.sep _ (t.mul (V.inv m) n (by decide) (by decide))
    (fun e => ne (inv_mul_eq_one.mp e)) 1 norm_one
  rw [one_smul] at lo
  have u := diag_unit.mpr (h.phase x)
  have a : ((diagonal (d x))ᴴ * diagonal (d y) - 1).opNorm ≤ 2/10^6 := by
    conv_lhs => rhs; rw [← show (diagonal (d x))ᴴ * diagonal (d x) = 1 from u.1]
    rw [← Matrix.mul_sub,opNorm_unitary_mul (show (diagonal (d x))ᴴ ∈ unitaryGroup I ℂ
      from Unitary.star_mem u),diagonal_sub]
    exact opNorm_diagonal_le (by norm_num) (fun i => grid_close (grid_eq i).symm)
  have b := difference h p m q n
  rw [opNorm_sub_comm] at b
  have c := lo.trans ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add b a))
  have l := (tiny_one t.one (by decide : 0 < 300)).trans
    (one_div_le_one_div_of_le (by norm_num) t.large)
  linarith only [l,c]

end BabaiDiameter.Commuting
