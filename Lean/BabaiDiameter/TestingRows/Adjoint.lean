import BabaiDiameter.TestingRows.Samples

/-! The adjoint of conjugation for the phase pairing is inverse conjugation. -/
set_option autoImplicit false
namespace BabaiDiameter.TestingRows
open Phases Blocks Columns Selection Finset
open scoped commutatorElement
open Real (log log_le_log log_pow log_mul log_nonneg log_le_sub_one_of_pos)
variable {I J G H α : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]
variable {b : Fin (depth Y) → G}

variable (w : Common V s Y D χ T R) (h : Setting V s Y D M e π χ) [D.Normal]
include h

theorem conj_short (p : Within V s Y 50 x) (a : y ∈ D) (n : Within V s Y 65 y) :
    x*y*x⁻¹ ∈ D ∧ Within V s Y 70 (x*y*x⁻¹) :=
  ⟨Subgroup.Normal.conj_mem _ a x,h.chart.conj p n (by decide) (by decide)⟩

include w in
theorem conjugated (p : Within V s Y 50 x) (a : y ∈ D) (n : Within V s Y 65 y) :
    Row V s Y D π T (x*y*x⁻¹) :=
  row w h (conj_short h p a n).1 (conj_short h p a n).2

theorem inverse_conj (p : Within V s Y 50 x) (a : y ∈ D) (n : Within V s Y 65 y) :
    x⁻¹*y*x ∈ D ∧ Within V s Y 70 (x⁻¹*y*x) := by
  simpa only [inv_inv] using conj_short h (V.inv p) a n

theorem adjoint (p : Fixed V s Y π 50 x) (a : y ∈ D) (n : Within V s Y 65 y)
    (c : z ∈ D) (m : Within V s Y 65 z) (j : J) :
    χ j ⁅x*y*x⁻¹,z⁆ = (χ j ⁅x⁻¹*z*x,y⁆)⁻¹ := by
  have r := inverse_conj h p.1 c m
  have u := h.pair r.1 r.2 a n (by decide) (by decide)
  rw [← h.toSystem.swap u]
  have v := u.swap.conjugate h.toSystem.toAction (p.mono h.toSystem.toAction (by decide))
  rw [← mul_assoc x (x⁻¹*z) x,mul_inv_cancel_left,mul_inv_cancel_right] at v
  rw [v]

end BabaiDiameter.TestingRows
