import BabaiDiameter.LogLog.ShiftSpaceEvaluate

/-! Rational shifts from a finite block of small character values. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog

/-- The translates of the initial vectors span both sides of a rational matrix model.
The same row basis controls every shift of length at most `Z ^ 77`. -/
theorem shift_space {M I : Type} [AddCommGroup M] [Finite M] [Finite I] [DecidableEq I]
    {Z : ℕ} {ρ : ℝ} (P : Set (M →+ AddCircle (1 : ℝ))) (X₀ : Set M)
    (a : FreeGroup I → M →+ M)
    (act : ∀ x u v, a (u * v) x = a v (a u x)) (one : ∀ x, a 1 x = x)
    (comm : ∀ u v x, a u (a v x) = a v (a u x))
    (size : Real.log (Nat.card M) ≤ (Z : ℝ)) (large : 100 ≤ Z)
    (pos : 0 < ρ) (bound : ρ ≤ (Z : ℝ)⁻¹ ^ 8)
    (gen : AddSubgroup.closure X₀ = ⊤) (sep : ∀ y, (∀ χ ∈ P, χ y = 0) → y = 0)
    (small : ∀ x ∈ X₀, ∀ χ ∈ P, ∀ u : FreeGroup I,
      u.toWord.length ≤ Z ^ 80 → ‖χ (a u x)‖ ≤ ρ) :
    ∃ (n r : ℕ) (T : FreeGroup I →* Matrix (Fin n) (Fin n) ℚ)
      (v : X₀ → Fin n → ℚ) (e : P → Fin n → ℚ),
      n ≤ 2 * Z ∧ 2 * Z ≤ r ∧ 2 * (r + 4 * Z ^ 77) ≤ Z ^ 80 ∧
      (∀ u w, Commute (T u) (T w)) ∧
      (∀ u : FreeGroup I, u.toWord.length ≤ Z ^ 77 → ∀ i j,
        |(T u i j : ℝ)| ≤ Real.exp (20 * (Z : ℝ) ^ 2)) ∧
      (Submodule.span ℚ {y | ∃ x : X₀, ∃ u : FreeGroup I,
        u.toWord.length ≤ r ∧ y = Matrix.vecMul (v x) (T u)} = ⊤) ∧
      (Submodule.span ℚ {y | ∃ χ : P, ∃ u : FreeGroup I,
        u.toWord.length ≤ r ∧ y = (T u).mulVec (e χ)} = ⊤) ∧
      ∀ x : X₀, ∀ χ : P, ∀ u w : FreeGroup I, u.toWord.length ≤ r + 4 * Z ^ 77 →
        w.toWord.length ≤ r + 4 * Z ^ 77 →
        let b := ((dotProduct (v x) ((T u * T w).mulVec (e χ)) : ℚ) : ℝ)
        |b| ≤ ρ ∧ (b : AddCircle (1 : ℝ)) = χ.val (a (u * w) x.val) := by
  let d : ShiftSpace.Input M I :=
    ⟨Z, ρ, P, X₀, a, act, one, comm, size, large, pos, bound, gen, sep, small⟩
  obtain ⟨n, hn, B, h⟩ := ShiftSpace.Block.exists_stable d
  refine ⟨n, d.radius n, h.T, B.v, B.e, hn, Nat.le_add_right _ _, ?_, h.commutes,
    h.matrix_bound hn, h.row_span, h.col_span, ?_⟩
  · have fit := d.fits (n := n + 1) (Nat.succ_le_succ hn)
    rw [d.next] at fit
    exact fit
  · intro x χ u w hu hw
    exact h.pairing hn x χ u w (by rw [d.next]; exact hu) (by rw [d.next]; exact hw)

end BabaiDiameter.LogLog
