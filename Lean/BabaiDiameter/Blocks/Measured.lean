import BabaiDiameter.Blocks.Weight
import BabaiDiameter.Blocks.Laws

/-! Short commutators compared with additive commutators against block scalars. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}
variable {π : G → Equiv.Perm J}

namespace Chart
variable (h : Chart V s Y M)
include h

theorem measurement (hy : Within V s Y 90 y) (hx : Within V s Y 112 x)
    (cl : (M x - A).opNorm ≤ tiny Y 180) :
    (M ⁅y,x⁆ * M (x*y) - M (x*y) - (M y * A - A * M y)).opNorm ≤ tiny Y 150 := by
  have u := h.unit hy (by decide)
  have hyx := h.approx hy hx (by decide) (by decide)
  have hxy := h.approx hx hy (by decide) (by decide)
  have p := h.approx (h.bracket hy hx (l:=114) (by decide) (by decide))
    (h.mul hx hy (l:=114) (by decide) (by decide)) (by decide) (by decide)
  rw [show ⁅y,x⁆ * (x*y) = y*x by rw [commutatorElement_def]; group,opNorm_sub_comm] at p
  have s : (M y*M x - M y*A).opNorm ≤ tiny Y 180 := by
    rw [← Matrix.mul_sub,opNorm_unitary_mul u]
    exact cl
  have t : (M x*M y - A*M y).opNorm ≤ tiny Y 180 := by
    rw [← Matrix.sub_mul,opNorm_mul_unitary _ u]
    exact cl
  have a := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add hyx s)
  have b := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add hxy t)
  have c := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add p a)
  rw [sub_sub_sub_comm]
  apply ((opNorm_sub_le _ _).trans (add_le_add c b)).trans
  linarith only [tiny_le h.one (by decide : 180 ≤ 1000),
    absorb h.one (show (5:ℝ) ≤ Y by linarith only [h.large]) (by decide : 150 < 180)]

end Chart

theorem fixed_entry {w : J → ℂ} (p : Follows e σ A τ)
    (v : ∀ b, ‖w b‖ = 1) (tn : 0 ≤ τ) (j : I) (fix : σ (e j) = e j) (i : I) :
    ‖(A * diagonal (w ∘ e) - diagonal (w ∘ e) * A) i j‖ ≤ 2*τ := by
  rw [Matrix.sub_apply,mul_diagonal,diagonal_mul,mul_comm _ (A i j),← mul_sub]
  by_cases eq : e i = e j
  · simp only [Function.comp_apply,eq,sub_self,mul_zero,norm_zero]; positivity
  rw [norm_mul,mul_comm]
  apply mul_le_mul _ (p i j (by rw [fix]; exact eq)) (norm_nonneg _) (by norm_num)
  simpa only [Function.comp_apply,v,one_add_one_eq_two] using norm_sub_le (w (e j)) (w (e i))

end BabaiDiameter.Blocks
