import BabaiDiameter.Blocks.Spectra

/-! A significant matrix entry intertwines two approximate characters. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}

namespace Spectra
variable (h : Spectra V s Y L M d)
include h

theorem intertwine (p : Within V s Y 90 y)
    (a : x ∈ L) (b : Within V s Y 120 x)
    (c : z ∈ L) (t : Within V s Y 120 z) (eq : x*y = y*z) :
    (diagonal (d x)*M y - M y*diagonal (d z)).opNorm ≤ 4*tiny Y 340 := by
  have u := h.toChart.unit p (by decide)
  have r : (diagonal (d x)*M y - M x*M y).opNorm ≤ tiny Y 340 := by
    rw [← Matrix.sub_mul,opNorm_mul_unitary _ u,opNorm_sub_comm]
    exact h.close x a b
  have s : (M y*M z - M y*diagonal (d z)).opNorm ≤ tiny Y 340 := by
    rw [← Matrix.mul_sub,opNorm_unitary_mul u]
    exact h.close z c t
  have q := h.toChart.approx b p (by decide) (by decide)
  rw [eq,opNorm_sub_comm] at q
  have g := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add q
    (h.toChart.approx p t (by decide) (by decide)))
  have l := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add r g)
  apply ((opNorm_sub_le_add_sub _ _ _).trans (add_le_add l s)).trans
  linarith only [tiny_le h.toChart.one (by decide : 340 ≤ 1000)]

theorem match_entry (p : Within V s Y 90 y)
    (a : x ∈ L) (b : Within V s Y 120 x)
    (c : z ∈ L) (t : Within V s Y 120 z) (eq : x*y = y*z)
    (kept : tiny Y 90 < ‖M y i j‖) :
    ‖d x i - d z j‖ ≤ tiny Y 240 := by
  have g := (norm_apply_le_opNorm _ i j).trans (h.intertwine p a b c t eq)
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,mul_comm (M y i j),← sub_mul,norm_mul] at g
  have yp := h.toChart.one
  apply le_of_mul_le_mul_right _ (positive yp 90)
  rw [tiny_mul]
  exact (mul_le_mul_of_nonneg_left kept.le (norm_nonneg _)).trans
    (g.trans (absorb yp (by linarith only [h.large]) (by decide)))

end Spectra

end BabaiDiameter.Blocks
