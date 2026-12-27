import BabaiDiameter.Phases.Angle
import BabaiDiameter.Blocks.Central

/-! Rounding an approximately torsion scalar to a root of unity. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}

open Complex

theorem root_near (p : 0 < n) (u : ‖a‖ = 1) (hp : ‖a^n - 1‖ ≤ n*δ) :
    ∃ r : ℂ, r^n = 1 ∧ ‖r-a‖ ≤ 2*δ := by
  have nn : 0 < (n:ℝ) := Nat.cast_pos.mpr p
  have nz : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  have v : ‖a^n‖ = 1 := by rw [norm_pow,u,one_pow]
  let t := (a^n).arg / n
  let z := exp (Complex.I*t)
  have w : ‖z‖ = 1 := norm_exp_I_mul_ofReal _
  have zn : z^n = a^n := by
    dsimp only [z,t]
    rw [← exp_nat_mul,ofReal_div,ofReal_natCast]
    apply Eq.trans _ (polar v)
    congr 1
    field_simp
  have t_le : ‖t‖ ≤ 2*δ := by
    rw [Real.norm_eq_abs,show t = (a^n).arg / n from rfl,abs_div,abs_of_pos nn,div_le_iff₀ nn]
    linarith only [angle_le v,hp]
  have close : ‖z-1‖ ≤ 2*δ := Real.norm_exp_I_mul_ofReal_sub_one_le.trans t_le
  have ne : z ≠ 0 := exp_ne_zero _
  refine ⟨a/z,by rw [div_pow,← zn,div_self (pow_ne_zero _ ne)],?_⟩
  rw [div_sub' ne,norm_div,w,div_one,show a-z*a = a*(1-z) by ring,
    norm_mul,u,one_mul,norm_sub_rev]
  exact close

end BabaiDiameter.Phases
