import BabaiDiameter.Blocks.Measured
import Mathlib.Analysis.Complex.Circle

/-! Block scalar matrices and their conjugation by a matrix following a block permutation. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.BlockShift
open Matrix Blocks Diagonal

abbrev Phase := Additive Circle

variable {I J G : Type} [Group G] [Fintype I] [DecidableEq I]
  {s Y δ ε : ℝ} {V : BallSystem G} {A : G → Matrix I I ℂ}
  {e : I → J} {π : G → Equiv.Perm J} {L : Subgroup G}
  {x y : G} {w v : J → Phase}

noncomputable def diag (e : I → J) (w : J → Phase) :=
  diagonal (fun i => ((w (e i)).toMul : ℂ))

omit [Fintype I] in
theorem diag_zero (e : I → J) : diag e 0 = 1 :=
  diagonal_one

theorem diag_add (e : I → J) (w v : J → Phase) : diag e (w + v) = diag e w * diag e v := by
  rw [diag, diag, diag, diagonal_mul_diagonal]
  rfl

omit [Fintype I] in
theorem diag_neg (e : I → J) (w : J → Phase) : diag e (-w) = (diag e w)ᴴ := by
  rw [diag, diag, diagonal_conjTranspose, diagonal_eq_diagonal_iff]
  exact fun i => Circle.coe_inv_eq_conj _

theorem diag_unitary (e : I → J) (w : J → Phase) : diag e w ∈ unitaryGroup I ℂ :=
  diag_unit.mpr fun _ => Circle.norm_coe _

omit [Fintype I] in
theorem diag_column (e : I → J) {i j : I} (zero : w (e j) = 0) : diag e w i j = (1 : Matrix I I ℂ) i j := by
  rw [← diag_zero e, diag, diag]
  by_cases p : i = j
  · subst i
    rw [diagonal_apply_eq, diagonal_apply_eq, zero]
    rfl
  · rw [diagonal_apply_ne _ p, diagonal_apply_ne _ p]

omit [Group G] in
theorem cellwise (near : Cellwise e (A y) δ) :
    ∃ w : J → Phase, (A y - diag e w).opNorm ≤ δ := by
  obtain ⟨f, unit, bound⟩ := near
  let w : J → Phase := fun j => Additive.ofMul (⟨f j, mem_sphere_zero_iff_norm.mpr (unit j)⟩ : Circle)
  exact ⟨w, bound⟩

theorem intertwine {σ : Equiv.Perm J} (h : Chart V s Y A)
    (pattern : Follows e σ (A x) (tiny Y 90)) (w : J → Phase) :
    (diag e w * A x - A x * diag e (w ∘ σ)).opNorm ≤ tiny Y 88 := by
  apply le_trans _ (absorb h.one h.size (by decide : 88 < 89))
  apply square_bound (positive h.one _).le
  intro i j
  rw [Matrix.sub_apply, diag, diag, diagonal_mul, mul_diagonal, mul_comm (A x i j), ← sub_mul,
    Function.comp_apply]
  by_cases eq : e i = σ (e j)
  · rw [eq, sub_self, zero_mul, norm_zero]
    exact (positive h.one _).le
  rw [norm_mul]
  have le : ‖((w (e i)).toMul : ℂ) - (w (σ (e j))).toMul‖ ≤ 2 := by
    simpa only [Circle.norm_coe, one_add_one_eq_two] using
      norm_sub_le ((w (e i)).toMul : ℂ) ((w (σ (e j))).toMul : ℂ)
  exact (mul_le_mul le (pattern i j eq) (norm_nonneg _) (by norm_num)).trans
    (absorb h.one h.two (by decide))

end BabaiDiameter.LogLog.BlockShift
