import BabaiDiameter.Smoothing.Pairing
import BabaiDiameter.Models.Compression

/-! The orthogonal action on matrices by unitary conjugation. -/
set_option autoImplicit false
namespace BabaiDiameter.UnitaryAction
open Matrix Finset Real
open scoped ComplexOrder
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I] (U : UnitaryAction G I)

noncomputable def turn (g : G) (A : Matrix I I ℂ) := U.rep g * A * (U.rep g)ᴴ

theorem iso (g : G) : (U.rep g)ᴴ * U.rep g = 1 := by
  rw [← U.rep_inv, ← map_mul, inv_mul_cancel, map_one]

theorem coiso (g : G) : U.rep g * (U.rep g)ᴴ = 1 :=
  mem_unitaryGroup_iff.mp (U.unitary _)

theorem turn_pos (g : G) {A : Matrix I I ℂ} (h : A.PosSemidef) : (U.turn g A).PosSemidef :=
  h.mul_mul_conjTranspose_same _

theorem turn_trace (g : G) (A : Matrix I I ℂ) : (U.turn g A).trace = A.trace := by
  rw [turn,trace_mul_cycle,U.iso,Matrix.one_mul]

theorem turn_one (A : Matrix I I ℂ) : U.turn 1 A = A := by
  rw [turn,map_one,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

theorem turn_mul (g h : G) (A : Matrix I I ℂ) : U.turn (g*h) A = U.turn g (U.turn h A) := by
  simp only [turn,map_mul,conjTranspose_mul,Matrix.mul_assoc]

theorem turn_product (g : G) (A B : Matrix I I ℂ) :
    U.turn g (A*B) = U.turn g A * U.turn g B := by
  unfold turn
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U.rep g)ᴴ,U.iso,Matrix.one_mul]

theorem turn_sub (g : G) (A B : Matrix I I ℂ) :
    U.turn g (A-B) = U.turn g A - U.turn g B := by
  simp only [turn,Matrix.mul_sub,Matrix.sub_mul]

theorem turn_adjoint (g : G) (A : Matrix I I ℂ) :
    (U.turn g A)ᴴ = U.turn g Aᴴ := by
  simp only [turn,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem turn_frob (g : G) (A : Matrix I I ℂ) :
    (U.turn g A).frobeniusNorm = A.frobeniusNorm := frobeniusNorm_isometry_conj (U.iso _) _

theorem turn_hs (g : G) (A B : Matrix I I ℂ) :
    hs (U.turn g A) (U.turn g B) = hs A B := by
  rw [hs,U.turn_adjoint,← U.turn_product,U.turn_trace,hs]

theorem turn_dual (g : G) (A B : Matrix I I ℂ) :
    hs (U.turn g A) B = hs A (U.turn g⁻¹ B) := by
  rw [← U.turn_hs g⁻¹,← U.turn_mul,inv_mul_cancel,U.turn_one]

noncomputable def speed (A : Matrix I I ℂ) (g : G) := (U.turn g A - A).frobeniusNorm

theorem speed_nonneg (A : Matrix I I ℂ) (g : G) : 0 ≤ U.speed A g :=
  frobeniusNorm_nonneg _

theorem speed_comm (A : Matrix I I ℂ) (g : G) :
    U.speed A g = (U.rep g * A - A * U.rep g).frobeniusNorm := by
  rw [speed,← frobeniusNorm_mul_coisometry _ (U.coiso g),Matrix.sub_mul,turn,
    Matrix.mul_assoc _ (U.rep g)ᴴ (U.rep g),U.iso,Matrix.mul_one]

theorem speed_inv (A : Matrix I I ℂ) (g : G) : U.speed A g⁻¹ = U.speed A g := by
  rw [speed, ← U.turn_frob g, U.turn_sub,← U.turn_mul,mul_inv_cancel,U.turn_one,
    frobeniusNorm_sub_comm,speed]

theorem speed_turn (A : Matrix I I ℂ) (g x : G) :
    U.speed (U.turn g A) x = U.speed A (g⁻¹*x*g) := by
  rw [speed, ← U.turn_frob g⁻¹, U.turn_sub,← U.turn_mul,← U.turn_mul,← U.turn_mul,
    inv_mul_cancel,U.turn_one,speed]

theorem speed_triangle (A B : Matrix I I ℂ) (x : G) :
    U.speed A x ≤ U.speed B x + 2 * (A-B).frobeniusNorm := by
  have step := frobeniusNorm_sub_le_add_sub (U.turn x A) (U.turn x B) A
  rw [← U.turn_sub,U.turn_frob] at step
  have last := frobeniusNorm_sub_le_add_sub (U.turn x B) B A
  rw [frobeniusNorm_sub_comm B A] at last
  unfold speed
  linarith only [step,last]

theorem speed_sq (A : Matrix I I ℂ) (g : G) :
    U.speed A g ^ 2 = 2 * (A.frobeniusNorm^2 - hs (U.turn g A) A) := by
  rw [speed,hs_sub_sq,U.turn_frob]
  ring

end BabaiDiameter.UnitaryAction
