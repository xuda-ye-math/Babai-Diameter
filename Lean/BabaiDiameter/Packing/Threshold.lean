import BabaiDiameter.Detection.Mass
import BabaiDiameter.Motion.Kappa

/-! The displacement threshold is at least two on every nontrivial part of the chart. -/
set_option autoImplicit false
namespace BabaiDiameter.Packing
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}

open Blocks Matrix Motion
variable {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}

theorem dimension (h : Chart F s Y M) {x : G} (m : Within F s Y 200 x) (ne : x ≠ 1) :
    2 ≤ Fintype.card I := by
  by_contra! bad
  have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨j⟩ := h.model.dimension
  let z := M x j j
  have t := unit_col (h.unit m (by decide)) j
  rw [Finset.sum_eq_single j (fun i _ u => (u (Subsingleton.elim _ _)).elim)
    (by simp)] at t
  have zn : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rwa [one_pow]
  have e : M x = z • (1 : Matrix I I ℂ) := by
    ext i k
    rw [Subsingleton.elim i j,Subsingleton.elim k j,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one]
  have a := h.sep _ (h.mono m (by decide)) ne z zn
  rw [e,sub_self,opNorm_zero] at a
  norm_num at a

theorem threshold (h : Chart F s Y M)
    (a : ∀ x, Within F s Y 200 x → x ≠ 1 → kappa (Fintype.card I) ≤ (M x-1).frobeniusNorm^2) :
    Detection.Lower F s Y M (max 2 (kappa (Fintype.card I))) := by
  refine ⟨le_max_left _ _,fun x m ne => ?_⟩
  have lo : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast (dimension h m ne)
  have t := log_le_log (by norm_num : (0:ℝ) < 2*2)
    (show 2*2 ≤ 2*(Fintype.card I:ℝ) by linarith)
  rw [log_mul (by norm_num) (by norm_num)] at t
  have l : 6/5 ≤ log (2*(Fintype.card I:ℝ)) := by linarith only [t,Real.log_two_gt_d9]
  apply le_trans _ (a x m ne)
  exact max_le ((le_trans (by norm_num : (2:ℝ) ≤ (6/5)^5)
    (pow_le_pow_left₀ (by norm_num) l 5)).trans (le_max_right _ _)) le_rfl

end BabaiDiameter.Packing
