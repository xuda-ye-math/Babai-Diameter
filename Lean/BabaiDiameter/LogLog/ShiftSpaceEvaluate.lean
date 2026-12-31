import BabaiDiameter.LogLog.ShiftSpaceAction
import BabaiDiameter.LogLog.ShiftSpaceCramer

/-! Spanning rows, separating columns, evaluation and the size of the shift matrices. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShiftSpace.Block
open Matrix Real
variable {M I : Type} [AddCommGroup M] [Finite M] [DecidableEq I]
  {d : Input M I} {n : ℕ} (B : Block d n)

noncomputable def v (x : d.X₀) := B.coords (x, 1)
noncomputable def e (χ : d.P) := B.value (χ, 1)

namespace Stable
variable {B} (h : B.Stable)

theorem row_eval (x : d.X₀) (u : FreeGroup I) (hu : len u ≤ d.radius (n + 1)) :
    B.v x ᵥ* h.T u = B.coords (x, u) := by
  rw [v, h.on_rows u _ (by change len (1 : FreeGroup I) + len u ≤ _; rwa [len_one, zero_add])]
  simp [post]

theorem col_eval (χ : d.P) (u : FreeGroup I) (hu : len u ≤ d.radius (n + 1)) :
    h.T u *ᵥ B.e χ = B.value (χ, u) := by
  rw [e, h.on_cols u _ (by change len (1 : FreeGroup I) + len u ≤ _; rwa [len_one, zero_add])]
  simp [pre]

theorem row_span :
    Submodule.span ℚ {y | ∃ x u, len u ≤ d.radius n ∧ y = B.v x ᵥ* h.T u} = ⊤ := by
  apply full_span (D := (1 : Matrix (Fin n) (Fin n) ℚ)) (by rw [det_one]; exact one_ne_zero)
  intro i
  apply Submodule.subset_span
  have le := (B.rows i).trans ((Nat.le_add_right _ 2).trans (d.room n))
  refine ⟨(B.row i).1, (B.row i).2, B.rows i, ?_⟩
  rw [h.row_eval _ _ le]
  exact (B.coords_row i).symm

theorem col_span :
    Submodule.span ℚ {y | ∃ χ u, len u ≤ d.radius n ∧ y = h.T u *ᵥ B.e χ} = ⊤ := by
  apply full_span (D := B.matᵀ) (by rw [det_transpose]; exact B.det)
  intro j
  apply Submodule.subset_span
  have le := (B.cols j).trans ((Nat.le_add_right _ 2).trans (d.room n))
  refine ⟨(B.col j).1, (B.col j).2, B.cols j, ?_⟩
  rw [h.col_eval _ _ le]
  rfl

theorem pairing (hn : n ≤ 2 * d.Z) (x : d.X₀) (χ : d.P) (u w : FreeGroup I)
    (hu : len u ≤ d.radius (n + 1)) (hw : len w ≤ d.radius (n + 1)) :
    let b := ((B.v x ⬝ᵥ (h.T u * h.T w) *ᵥ B.e χ : ℚ) : ℝ)
    |b| ≤ d.ρ ∧ (b : Torus) = χ.val (d.a (u * w) x.val) := by
  dsimp only
  rw [← mulVec_mulVec, dotProduct_mulVec, h.row_eval _ _ hu, h.col_eval _ _ hw,
    h (x, u) (χ, w) hu hw]
  have le : len u + len w ≤ d.Z ^ 80 := by
    have := d.fits (n := n + 1) (Nat.succ_le_succ hn)
    omega
  exact ⟨d.entry_small _ _ le, by rw [d.eval, lift_coe]⟩

theorem matrix_bound (hn : n ≤ 2 * d.Z) (u : FreeGroup I) (hu : len u ≤ d.Z ^ 77)
    (i j : Fin n) : |(h.T u i j : ℝ)| ≤ exp (20 * (d.Z : ℝ) ^ 2) := by
  have room : d.radius n + len u ≤ d.radius (n + 1) := by rw [d.next]; omega
  have le := (Nat.add_le_add_right (B.rows i) (len u)).trans room
  have shift : h.T u i = B.coords (post (B.row i) u) := by
    have a := h.on_rows u (B.row i) le
    rw [B.coords_row] at a
    have eq := congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => A i) (one_mul (h.T u))
    exact eq.symm.trans a
  have fit := d.fits (n := n + 1) (Nat.succ_le_succ hn)
  have small (x : d.Row) (hx : len x.2 ≤ d.radius (n + 1)) (k : Fin n) :
      |(B.raw x k : ℝ)| ≤ 1 := by
    have := B.cols k
    exact (d.entry_small x _ (by omega)).trans (by linarith [d.tiny])
  rw [shift]
  apply le_trans _ (cramer_cost hn Nat.card_pos d.size)
  apply cramer_bound Nat.card_pos B.det _ _ (B.coords_mul (post (B.row i) u))
    (small _ ((len_mul _ _).trans le)) j
  · intro a b
    exact lift_int _ _
  · intro a b
    exact small (B.row a) ((B.rows a).trans (by omega)) b

end Stable
end BabaiDiameter.LogLog.ShiftSpace.Block
