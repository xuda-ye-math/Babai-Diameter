import BabaiDiameter.Commuting.Difference

/-! Two unresolved tests at nearby entries have an unresolved quotient. -/
set_option autoImplicit false
namespace BabaiDiameter.Selection
open Finset
open Real (log log_pow log_le_log log_nonneg)
variable {α : Type*} [Fintype α] [DecidableEq α] {Y s : ℝ}
open Matrix Diagonal Blocks
variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {M : G → Matrix I I ℂ} {d : G → I → ℂ} {L : Subgroup G}
  {e : I → J} {π : G → Equiv.Perm J} {x y z : G} {i j : I} {k n : ℕ}

theorem entry (h : Spectra V s Y L M d)
    (a : x ∈ L) (p : Within V s Y 120 x) (b : y ∈ L) (q : Within V s Y 120 y)
    (m : Within V s Y 120 (x⁻¹*y)) (i : I) :
    ‖d (x⁻¹*y) i - star (d x i)*d y i‖ ≤ tiny Y 290 := by
  have u := h.close _ (L.mul_mem (L.inv_mem a) b) m
  rw [opNorm_sub_comm] at u
  have v := Commuting.difference h a p b q
  rw [opNorm_sub_comm] at v
  have c := (norm_apply_le_opNorm _ i i).trans ((opNorm_sub_le_add_sub _ _ _).trans
    (add_le_add u v))
  rw [Matrix.sub_apply,diagonal_apply_eq,diagonal_conjTranspose,diagonal_mul_diagonal,
    diagonal_apply_eq] at c
  exact c.trans (Diagonal.budget h.toChart.one h.toChart.two (tiny_le h.toChart.one (by decide))
    (tiny_le h.toChart.one (by decide)))

theorem quotient (h : Spectra V s Y L M d)
    (a : x ∈ L) (p : Within V s Y 120 x) (b : y ∈ L) (q : Within V s Y 120 y)
    (m : Within V s Y 120 (x⁻¹*y))
    (u : ‖d x i - d x j‖ ≤ tiny Y 240) (v : ‖d y i - d y j‖ ≤ tiny Y 240) :
    ‖d (x⁻¹*y) i - d (x⁻¹*y) j‖ ≤ tiny Y 210 := by
  have r := entry h a p b q m i
  have t := entry h a p b q m j
  rw [norm_sub_rev] at t
  have g : ‖star (d x i)*d y i - star (d x j)*d y j‖ ≤ tiny Y 240 + tiny Y 240 := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (star (d x j)*d y i) _).trans
    rw [← sub_mul,← mul_sub,← star_sub,norm_mul,norm_mul,norm_star,norm_star,
      h.phase,h.phase,mul_one,one_mul]
    exact add_le_add u v
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  apply (add_le_add r ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add g t))).trans
  linarith only [tiny_le h.toChart.one (show 240 ≤ 290 by decide),
    Diagonal.absorb h.toChart.one (by linarith only [h.large] : 4 ≤ Y)
      (by decide : 210 < 240)]

end BabaiDiameter.Selection
