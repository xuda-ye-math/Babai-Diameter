import BabaiDiameter.LogLog.ShiftSpaceRank

/-! A stable minor before the dimension limit, with separating columns. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShiftSpace
open Matrix
variable {M I : Type} [AddCommGroup M] [Finite M] [DecidableEq I]
  {d : Input M I} {n : ℕ}

namespace Block

theorem larger (B : Block d n) (h : ¬ B.Stable) : Nonempty (Block d (n + 1)) := by
  unfold Stable at h
  push Not at h
  obtain ⟨x, c, hx, hc, ne⟩ := h
  have le : d.radius n ≤ d.radius (n + 1) := (Nat.le_add_right _ 2).trans (d.room n)
  exact ⟨⟨grow B.row x, grow B.col c,
    grow_forall (p := fun y : d.Row => len y.2 ≤ d.radius (n + 1))
      (fun i => (B.rows i).trans le) hx,
    grow_forall (p := fun y : d.Col => len y.2 ≤ d.radius (n + 1))
      (fun j => (B.cols j).trans le) hc, enlarge B.det ne⟩⟩

theorem exists_stable (d : Input M I) : ∃ n ≤ 2 * d.Z, ∃ B : Block d n, B.Stable := by
  by_contra bad
  have growth (n : ℕ) (hn : n ≤ 2 * d.Z + 1) : Nonempty (Block d n) := by
    induction n with
    | zero =>
      exact ⟨⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0,
        by rw [det_isEmpty]; exact one_ne_zero⟩⟩
    | succ n ih =>
      obtain ⟨B⟩ := ih (by omega)
      exact B.larger (fun h => bad ⟨n, by omega, B, h⟩)
  obtain ⟨B⟩ := growth _ le_rfl
  exact (Nat.not_succ_le_self _) (B.dimension le_rfl)

variable (B : Block d n)

theorem coords_row (i : Fin n) : B.coords (B.row i) = (1 : Matrix (Fin n) (Fin n) ℚ) i :=
  congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => A i) (mul_nonsing_inv B.mat B.unit_det)

theorem coords_mul (x : d.Row) : B.coords x ᵥ* B.mat = B.raw x := by
  rw [coords, vecMul_vecMul, nonsing_inv_mul B.mat B.unit_det, vecMul_one]

theorem separate {v w : Fin n → ℚ}
    (eq : ∀ j, v ⬝ᵥ B.value (B.col j) = w ⬝ᵥ B.value (B.col j)) : v = w := by
  have t : v ᵥ* B.mat = w ᵥ* B.mat := funext eq
  have u := congrArg (fun a : Fin n → ℚ => a ᵥ* B.mat⁻¹) t
  simpa only [vecMul_vecMul, mul_nonsing_inv _ B.unit_det, vecMul_one] using u

end Block
end BabaiDiameter.LogLog.ShiftSpace
